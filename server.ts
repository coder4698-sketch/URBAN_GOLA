import express, { type Request, type Response, type NextFunction } from 'express';
import crypto from 'crypto';
import fs from 'fs';
import path from 'path';
import dotenv from 'dotenv';
import { createServer as createViteServer } from 'vite';
import {
  ALL_ORDER_STATUSES,
  computeDeliveryQuote,
  haversineDistanceKm,
  type AdminOverviewStats,
  type AuthUser,
  type Order,
  type OrderItem,
  type OrderStatus,
  type PaymentMethod,
  type PaymentStatus,
  type PublicTrackingOrder,
  type UserRole,
} from './shared/types.js';
import {
  AUTHORIZED_ADMINS,
  UPLOAD_DIR,
  hashSecret,
  store,
  verifySecret,
  type CustomerRecord,
} from './server/store.js';

dotenv.config();

const PORT = Number(process.env.PORT) || 3000;
const SESSION_SECRET = process.env.SESSION_SECRET || crypto.randomBytes(32).toString('hex');
const TOKEN_TTL_MS = 1000 * 60 * 60 * 24 * 7; // 7 days
const OTP_TTL_MS = 1000 * 60 * 5; // 5 minutes
const OTP_MAX_ATTEMPTS = 5;

const smsGatewayConfigured = Boolean(process.env.SMS_API_KEY && process.env.SMS_API_KEY.trim());
const paymentGatewayConfigured = Boolean(
  process.env.RAZORPAY_KEY_ID &&
    process.env.RAZORPAY_KEY_ID.trim() &&
    process.env.RAZORPAY_KEY_SECRET &&
    process.env.RAZORPAY_KEY_SECRET.trim()
);

interface SessionPayload {
  sub: string;
  role: UserRole;
  mobile: string;
  name: string;
  exp: number;
}

interface PendingOtp {
  mobile: string;
  otpHash: string;
  salt: string;
  expiresAt: number;
  attempts: number;
  lastSentAt: number;
}

const pendingOtps = new Map<string, PendingOtp>();

interface AuthedRequest extends Request {
  auth?: SessionPayload;
}

function signToken(payload: Omit<SessionPayload, 'exp'>): string {
  const full: SessionPayload = { ...payload, exp: Date.now() + TOKEN_TTL_MS };
  const body = Buffer.from(JSON.stringify(full)).toString('base64url');
  const sig = crypto.createHmac('sha256', SESSION_SECRET).update(body).digest('base64url');
  return `${body}.${sig}`;
}

function verifyToken(token: string): SessionPayload | null {
  const parts = token.split('.');
  if (parts.length !== 2) return null;
  const [body, sig] = parts;
  const expected = crypto.createHmac('sha256', SESSION_SECRET).update(body).digest('base64url');
  const sigBuf = Buffer.from(sig);
  const expBuf = Buffer.from(expected);
  if (sigBuf.length !== expBuf.length || !crypto.timingSafeEqual(sigBuf, expBuf)) {
    return null;
  }
  try {
    const parsed = JSON.parse(Buffer.from(body, 'base64url').toString('utf-8')) as SessionPayload;
    if (typeof parsed.exp !== 'number' || parsed.exp < Date.now()) return null;
    if (!parsed.sub || (parsed.role !== 'customer' && parsed.role !== 'admin')) return null;
    return parsed;
  } catch {
    return null;
  }
}

function extractAuth(req: AuthedRequest, _res: Response, next: NextFunction): void {
  const header = req.headers.authorization;
  if (typeof header === 'string' && header.startsWith('Bearer ')) {
    const token = header.slice(7).trim();
    const verified = verifyToken(token);
    if (verified) {
      req.auth = verified;
    }
  }
  next();
}

function requireAuth(req: AuthedRequest, res: Response, next: NextFunction): void {
  if (!req.auth) {
    res.status(401).json({ error: 'Please sign in to continue.' });
    return;
  }
  next();
}

function requireAdmin(req: AuthedRequest, res: Response, next: NextFunction): void {
  if (!req.auth || req.auth.role !== 'admin' || !AUTHORIZED_ADMINS[req.auth.mobile]) {
    res.status(403).json({ error: 'Authorized admin access required.' });
    return;
  }
  next();
}

function normalizeMobile(raw: unknown): string {
  if (typeof raw !== 'string') return '';
  const digits = raw.replace(/\D/g, '');
  if (digits.length === 12 && digits.startsWith('91')) {
    return digits.slice(2);
  }
  return digits;
}

function isValidIndianMobile(mobile: string): boolean {
  return /^[6-9]\d{9}$/.test(mobile);
}

function cleanString(value: unknown, maxLen: number): string {
  if (typeof value !== 'string') return '';
  return value.trim().slice(0, maxLen);
}

function isSafeImageUrl(url: string): boolean {
  if (!url) return false;
  if (url.startsWith('/src/assets/images/') || url.startsWith('/api/uploads/')) {
    return true;
  }
  try {
    const parsed = new URL(url);
    return parsed.protocol === 'https:' || parsed.protocol === 'http:';
  } catch {
    return false;
  }
}

function toPublicUser(c: CustomerRecord): AuthUser {
  return {
    id: c.id,
    name: c.name,
    mobile: c.mobile,
    role: 'customer',
    savedAddress: c.savedAddress,
    savedLandmark: c.savedLandmark,
    walletBalance: c.walletBalance,
    createdAt: c.createdAt,
  };
}

function slugify(text: string): string {
  return text
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, '-')
    .replace(/^-+|-+$/g, '')
    .slice(0, 48);
}

function toPublicTracking(order: Order): PublicTrackingOrder {
  const digits = order.mobile.replace(/\D/g, '');
  const maskedMobile =
    digits.length >= 4 ? `••••••${digits.slice(-4)}` : '••••••';
  return {
    id: order.id,
    maskedMobile,
    landmark: order.landmark || 'Gola Bazar',
    itemCount: order.items.reduce((sum, item) => sum + item.quantity, 0),
    items: order.items.map((item) => ({
      name: item.name,
      quantity: item.quantity,
      lineTotal: item.lineTotal,
      imageUrl: item.imageUrl,
    })),
    deliveryCharge: order.deliveryCharge,
    grandTotal: order.grandTotal,
    paymentMethod: order.paymentMethod,
    paymentStatus: order.paymentStatus,
    status: order.status,
    statusHistory: order.statusHistory,
    distanceKm: order.distanceKm,
    billedDistanceKm: order.billedDistanceKm,
    createdAt: order.createdAt,
    updatedAt: order.updatedAt,
  };
}

function calculateStats(): AdminOverviewStats {
  const { products, customers, orders, supportTickets, categories } = store.db;
  const catMap = new Map(categories.map((c) => [c.id, c.name]));

  let pendingOrders = 0;
  let deliveredOrders = 0;
  let cancelledOrders = 0;
  let totalRevenue = 0;
  let codOrders = 0;
  let upiOrders = 0;
  let walletOrders = 0;

  const revByCat = new Map<string, { categoryName: string; revenue: number; units: number }>();
  for (const cat of categories) {
    revByCat.set(cat.name, { categoryName: cat.name, revenue: 0, units: 0 });
  }

  for (const order of orders) {
    if (order.status === 'Delivered') {
      deliveredOrders += 1;
    } else if (order.status === 'Cancelled') {
      cancelledOrders += 1;
    } else {
      pendingOrders += 1;
    }

    if (order.status !== 'Cancelled') {
      totalRevenue += order.grandTotal;
      for (const item of order.items) {
        const key = item.categoryName || catMap.get(item.productId) || 'Other';
        const existing = revByCat.get(key) ?? { categoryName: key, revenue: 0, units: 0 };
        existing.revenue += item.lineTotal;
        existing.units += item.quantity;
        revByCat.set(key, existing);
      }
    }

    if (order.paymentMethod === 'COD') codOrders += 1;
    if (order.paymentMethod === 'UPI') upiOrders += 1;
    if (order.paymentMethod === 'WALLET') walletOrders += 1;
  }

  return {
    totalProducts: products.length,
    lowStockProducts: products.filter((p) => p.stock <= 5).length,
    totalCustomers: customers.length,
    totalOrders: orders.length,
    pendingOrders,
    deliveredOrders,
    cancelledOrders,
    openSupportTickets: supportTickets.filter((t) => t.status === 'Open').length,
    totalRevenue,
    codOrders,
    upiOrders,
    walletOrders,
    revenueByCategory: Array.from(revByCat.values()).sort((a, b) => b.revenue - a.revenue),
  };
}

const app = express();
app.disable('x-powered-by');
app.use(express.json({ limit: '4mb' }));
app.use(extractAuth);

// --- Uploaded product image serving (confined to UPLOAD_DIR) ---
app.get('/api/uploads/:filename', (req: Request, res: Response) => {
  const filename = path.basename(req.params.filename);
  if (!/^[a-zA-Z0-9._-]+\.(png|jpg|jpeg|webp)$/.test(filename)) {
    res.status(400).json({ error: 'Invalid filename.' });
    return;
  }
  const resolved = path.resolve(UPLOAD_DIR, filename);
  if (!resolved.startsWith(UPLOAD_DIR + path.sep)) {
    res.status(403).json({ error: 'Forbidden path.' });
    return;
  }
  if (!fs.existsSync(resolved)) {
    res.status(404).json({ error: 'Image not found.' });
    return;
  }
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('Cache-Control', 'public, max-age=604800');
  res.sendFile(resolved);
});

// --- Public bootstrap ---
app.get('/api/bootstrap', (_req: Request, res: Response) => {
  const { settings, categories, products, banners } = store.db;
  res.json({
    settings,
    categories: [...categories].sort((a, b) => a.sortOrder - b.sortOrder),
    products,
    banners: banners.filter((b) => b.active).sort((a, b) => a.sortOrder - b.sortOrder),
    paymentGatewayConfigured,
    smsGatewayConfigured,
  });
});

// --- Standalone single-file HTML download ---
app.get('/api/download-html', (_req: Request, res: Response) => {
  const htmlFile = path.resolve(process.cwd(), 'urban-gola.html');
  if (!fs.existsSync(htmlFile)) {
    res.status(404).json({ error: 'Standalone HTML file not found.' });
    return;
  }
  res.setHeader('Content-Type', 'text/html; charset=utf-8');
  res.setHeader('Content-Disposition', 'attachment; filename="urban-gola.html"');
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.sendFile(htmlFile);
});

// --- Distance / delivery charge quote ---
app.post('/api/delivery/quote', (req: Request, res: Response) => {
  const { settings } = store.db;
  const { lat, lng, distanceKm, applyRoadFactor } = req.body ?? {};

  let computedDistance = 0;
  let rawStraightLineKm: number | null = null;

  if (typeof lat === 'number' && typeof lng === 'number' && Number.isFinite(lat) && Number.isFinite(lng)) {
    if (lat < -90 || lat > 90 || lng < -180 || lng > 180) {
      res.status(400).json({ error: 'Invalid coordinates provided.' });
      return;
    }
    rawStraightLineKm = Math.round(
      haversineDistanceKm(settings.shopLat, settings.shopLng, lat, lng) * 100
    ) / 100;
    const factor = applyRoadFactor === false ? 1 : settings.roadDistanceFactor;
    computedDistance = Math.round(rawStraightLineKm * factor * 100) / 100;
  } else if (typeof distanceKm === 'number' && Number.isFinite(distanceKm) && distanceKm >= 0 && distanceKm <= 100) {
    computedDistance = distanceKm;
  } else {
    res.status(400).json({ error: 'Provide valid GPS coordinates or a distance in KM.' });
    return;
  }

  const quote = computeDeliveryQuote(
    computedDistance,
    settings.freeDeliveryKm,
    settings.extraKmRate,
    settings.maxDeliveryKm,
    rawStraightLineKm
  );
  res.json(quote);
});

// --- Customer Auth ---
app.post('/api/auth/register', async (req: Request, res: Response) => {
  const name = cleanString(req.body?.name, 80);
  const mobile = normalizeMobile(req.body?.mobile);
  const password = typeof req.body?.password === 'string' ? req.body.password : '';
  const savedAddress = cleanString(req.body?.address, 260);
  const savedLandmark = cleanString(req.body?.landmark, 120);

  if (name.length < 2) {
    res.status(400).json({ error: 'Please enter your full name.' });
    return;
  }
  if (!isValidIndianMobile(mobile)) {
    res.status(400).json({ error: 'Please enter a valid 10-digit Indian mobile number.' });
    return;
  }
  if (password.length < 6 || password.length > 100) {
    res.status(400).json({ error: 'Password must be at least 6 characters long.' });
    return;
  }
  if (AUTHORIZED_ADMINS[mobile]) {
    res.status(409).json({ error: 'This mobile number is reserved for store administrators.' });
    return;
  }
  if (store.db.customers.some((c) => c.mobile === mobile)) {
    res.status(409).json({ error: 'An account with this mobile number already exists. Please log in.' });
    return;
  }

  const { hash, salt } = hashSecret(password);
  const customer: CustomerRecord = {
    id: `cust-${crypto.randomUUID().slice(0, 8)}`,
    name,
    mobile,
    passwordHash: hash,
    passwordSalt: salt,
    savedAddress,
    savedLandmark,
    walletBalance: 0,
    createdAt: new Date().toISOString(),
  };

  store.db.customers.push(customer);
  await store.save();

  const token = signToken({
    sub: customer.id,
    role: 'customer',
    mobile: customer.mobile,
    name: customer.name,
  });

  res.status(201).json({ token, user: toPublicUser(customer) });
});

app.post('/api/auth/login', (req: Request, res: Response) => {
  const mobile = normalizeMobile(req.body?.mobile);
  const password = typeof req.body?.password === 'string' ? req.body.password : '';

  if (!isValidIndianMobile(mobile) || !password) {
    res.status(400).json({ error: 'Enter your 10-digit mobile number and password.' });
    return;
  }

  const customer = store.db.customers.find((c) => c.mobile === mobile);
  if (!customer || !verifySecret(password, customer.passwordHash, customer.passwordSalt)) {
    res.status(401).json({ error: 'Invalid mobile number or password.' });
    return;
  }

  const token = signToken({
    sub: customer.id,
    role: 'customer',
    mobile: customer.mobile,
    name: customer.name,
  });

  res.json({ token, user: toPublicUser(customer) });
});

app.get('/api/auth/me', requireAuth, (req: AuthedRequest, res: Response) => {
  const auth = req.auth!;
  if (auth.role === 'admin') {
    const info = AUTHORIZED_ADMINS[auth.mobile];
    if (!info) {
      res.status(403).json({ error: 'Admin access revoked.' });
      return;
    }
    const adminUser: AuthUser = {
      id: info.id,
      name: info.name,
      mobile: auth.mobile,
      role: 'admin',
      walletBalance: 0,
      createdAt: new Date().toISOString(),
    };
    res.json({ user: adminUser });
    return;
  }

  const customer = store.db.customers.find((c) => c.id === auth.sub);
  if (!customer) {
    res.status(404).json({ error: 'Account not found.' });
    return;
  }
  res.json({ user: toPublicUser(customer) });
});

app.patch('/api/customer/profile', requireAuth, async (req: AuthedRequest, res: Response) => {
  if (req.auth!.role !== 'customer') {
    res.status(403).json({ error: 'Customer account required.' });
    return;
  }
  const customer = store.db.customers.find((c) => c.id === req.auth!.sub);
  if (!customer) {
    res.status(404).json({ error: 'Account not found.' });
    return;
  }

  const name = cleanString(req.body?.name, 80);
  const savedAddress = cleanString(req.body?.savedAddress, 260);
  const savedLandmark = cleanString(req.body?.savedLandmark, 120);

  if (name.length >= 2) customer.name = name;
  customer.savedAddress = savedAddress;
  customer.savedLandmark = savedLandmark;

  await store.save();
  res.json({ user: toPublicUser(customer) });
});

app.post('/api/customer/wallet/topup', requireAuth, async (req: AuthedRequest, res: Response) => {
  if (req.auth!.role !== 'customer') {
    res.status(403).json({ error: 'Customer account required.' });
    return;
  }
  const amount = Number(req.body?.amount);
  if (!Number.isFinite(amount) || amount < 50 || amount > 10000) {
    res.status(400).json({ error: 'Top-up amount must be between ₹50 and ₹10,000.' });
    return;
  }
  if (paymentGatewayConfigured) {
    res.status(501).json({
      error: 'Live payment gateway verification is required for wallet top-ups.',
    });
    return;
  }
  const customer = store.db.customers.find((c) => c.id === req.auth!.sub);
  if (!customer) {
    res.status(404).json({ error: 'Account not found.' });
    return;
  }
  customer.walletBalance += Math.round(amount);
  await store.save();
  res.json({ user: toPublicUser(customer), mode: 'preview' });
});

app.get('/api/customer/orders', requireAuth, (req: AuthedRequest, res: Response) => {
  if (req.auth!.role !== 'customer') {
    res.status(403).json({ error: 'Customer account required.' });
    return;
  }
  const orders = store.db.orders
    .filter((o) => o.customerId === req.auth!.sub || o.mobile === req.auth!.mobile)
    .sort((a, b) => (a.createdAt < b.createdAt ? 1 : -1));
  res.json({ orders });
});

// --- Admin OTP Auth (Restricted exclusively to Ayush & Anuj mobile numbers) ---
app.post('/api/admin/auth/request-otp', (req: Request, res: Response) => {
  const mobile = normalizeMobile(req.body?.mobile);
  const adminInfo = AUTHORIZED_ADMINS[mobile];
  if (!adminInfo) {
    res.status(403).json({
      error: 'Access denied. Only the two authorized URBAN GOLA admin mobile numbers can sign in.',
    });
    return;
  }

  const existing = pendingOtps.get(mobile);
  if (existing && Date.now() - existing.lastSentAt < 10_000) {
    res.status(429).json({ error: 'Please wait a few seconds before requesting another OTP.' });
    return;
  }

  const code = String(crypto.randomInt(100000, 999999));
  const { hash, salt } = hashSecret(code);

  pendingOtps.set(mobile, {
    mobile,
    otpHash: hash,
    salt,
    expiresAt: Date.now() + OTP_TTL_MS,
    attempts: 0,
    lastSentAt: Date.now(),
  });

  res.json({
    sent: true,
    adminName: adminInfo.name,
    adminTitle: adminInfo.title,
    expiresInSeconds: Math.floor(OTP_TTL_MS / 1000),
    deliveryMode: smsGatewayConfigured ? 'sms' : 'preview',
    // Preview code is omitted automatically once SMS_API_KEY is configured.
    ...(smsGatewayConfigured ? {} : { previewOtp: code }),
  });
});

app.post('/api/admin/auth/verify-otp', (req: Request, res: Response) => {
  const mobile = normalizeMobile(req.body?.mobile);
  const otp = cleanString(req.body?.otp, 6);
  const adminInfo = AUTHORIZED_ADMINS[mobile];

  if (!adminInfo) {
    res.status(403).json({ error: 'Unauthorized admin mobile number.' });
    return;
  }
  const entry = pendingOtps.get(mobile);
  if (!entry || entry.expiresAt < Date.now()) {
    pendingOtps.delete(mobile);
    res.status(401).json({ error: 'OTP expired or not requested. Request a new code.' });
    return;
  }
  if (entry.attempts >= OTP_MAX_ATTEMPTS) {
    pendingOtps.delete(mobile);
    res.status(429).json({ error: 'Too many invalid attempts. Please request a new OTP.' });
    return;
  }

  entry.attempts += 1;
  if (!/^\d{6}$/.test(otp) || !verifySecret(otp, entry.otpHash, entry.salt)) {
    res.status(401).json({ error: 'Incorrect OTP code. Please try again.' });
    return;
  }

  pendingOtps.delete(mobile);
  const token = signToken({
    sub: adminInfo.id,
    role: 'admin',
    mobile,
    name: adminInfo.name,
  });

  const user: AuthUser = {
    id: adminInfo.id,
    name: adminInfo.name,
    mobile,
    role: 'admin',
    walletBalance: 0,
    createdAt: new Date().toISOString(),
  };

  res.json({ token, user });
});

// --- Orders (Customer checkout + Public order tracking) ---
app.post('/api/orders', async (req: AuthedRequest, res: Response) => {
  const { settings, products, categories } = store.db;
  const body = req.body ?? {};

  const customerName = cleanString(body.customerName, 80);
  const mobile = normalizeMobile(body.mobile);
  const address = cleanString(body.address, 300);
  const landmark = cleanString(body.landmark, 120);
  const instructions = cleanString(body.instructions, 260);
  const paymentMethod = body.paymentMethod as PaymentMethod;
  const paymentReference = cleanString(body.paymentReference, 80);
  const liveLocationShared = Boolean(body.liveLocationShared);
  const lat =
    liveLocationShared && typeof body.lat === 'number' && Number.isFinite(body.lat)
      ? body.lat
      : null;
  const lng =
    liveLocationShared && typeof body.lng === 'number' && Number.isFinite(body.lng)
      ? body.lng
      : null;

  if (customerName.length < 2) {
    res.status(400).json({ error: 'Please enter the customer full name.' });
    return;
  }
  if (!isValidIndianMobile(mobile)) {
    res.status(400).json({ error: 'Please enter a valid 10-digit Indian mobile number.' });
    return;
  }
  if (address.length < 6) {
    res.status(400).json({ error: 'Please enter a complete delivery address.' });
    return;
  }
  if (!['COD', 'UPI', 'WALLET'].includes(paymentMethod)) {
    res.status(400).json({ error: 'Select a valid payment method (COD, UPI, or Wallet).' });
    return;
  }
  if (!Array.isArray(body.items) || body.items.length === 0) {
    res.status(400).json({ error: 'Your shopping cart is empty.' });
    return;
  }

  const catMap = new Map(categories.map((c) => [c.id, c.name]));
  const orderItems: OrderItem[] = [];
  let subtotal = 0;
  let itemsTotal = 0;

  for (const rawItem of body.items) {
    const productId = cleanString(rawItem?.productId, 64);
    const qty = Number(rawItem?.quantity);
    if (!productId || !Number.isInteger(qty) || qty < 1 || qty > 50) {
      res.status(400).json({ error: 'Invalid cart item or quantity.' });
      return;
    }
    const product = products.find((p) => p.id === productId);
    if (!product) {
      res.status(400).json({ error: 'One or more products in your cart are no longer available.' });
      return;
    }
    if (product.stock < qty) {
      res.status(409).json({ error: `Only ${product.stock} left in stock for ${product.name}.` });
      return;
    }
    const sellingPrice =
      product.discountPrice !== null && product.discountPrice < product.price
        ? product.discountPrice
        : product.price;
    const lineTotal = sellingPrice * qty;
    subtotal += product.price * qty;
    itemsTotal += lineTotal;
    orderItems.push({
      productId: product.id,
      name: product.name,
      categoryName: catMap.get(product.categoryId) ?? 'General',
      imageUrl: product.imageUrl,
      quantity: qty,
      unitPrice: product.price,
      sellingPrice,
      lineTotal,
    });
  }

  // Authoritative distance & delivery charge calculation on server
  let distanceKm = 0;
  if (lat !== null && lng !== null) {
    const straight = haversineDistanceKm(settings.shopLat, settings.shopLng, lat, lng);
    distanceKm = Math.round(straight * settings.roadDistanceFactor * 100) / 100;
  } else if (
    typeof body.distanceKm === 'number' &&
    Number.isFinite(body.distanceKm) &&
    body.distanceKm >= 0 &&
    body.distanceKm <= 100
  ) {
    distanceKm = Math.round(body.distanceKm * 100) / 100;
  } else {
    res.status(400).json({ error: 'Please select your delivery distance or use your current location.' });
    return;
  }

  const quote = computeDeliveryQuote(
    distanceKm,
    settings.freeDeliveryKm,
    settings.extraKmRate,
    settings.maxDeliveryKm
  );
  if (!quote.withinMaxRange) {
    res.status(400).json({
      error: `Selected distance (${quote.distanceKm.toFixed(1)} KM) is outside our ${settings.maxDeliveryKm} KM Gola Bazar delivery radius.`,
    });
    return;
  }

  const discount = Math.max(0, subtotal - itemsTotal);
  const grandTotal = itemsTotal + quote.deliveryCharge;

  let paymentStatus: PaymentStatus = 'Pending';
  let customerRecord: CustomerRecord | undefined;
  if (req.auth && req.auth.role === 'customer') {
    customerRecord = store.db.customers.find((c) => c.id === req.auth!.sub);
  }

  if (paymentMethod === 'WALLET') {
    if (!customerRecord) {
      res.status(401).json({ error: 'Please sign in to pay using your Urban Gola Wallet.' });
      return;
    }
    if (customerRecord.walletBalance < grandTotal) {
      res.status(400).json({
        error: `Insufficient wallet balance (₹${customerRecord.walletBalance}). Please add funds or choose UPI / Cash on Delivery.`,
      });
      return;
    }
    customerRecord.walletBalance -= grandTotal;
    paymentStatus = 'Paid';
  } else if (paymentMethod === 'UPI') {
    if (paymentReference.length < 4) {
      res.status(400).json({ error: 'Please enter your UPI Transaction ID / Reference Number to verify payment.' });
      return;
    }
    paymentStatus = 'Awaiting Verification';
  }

  // Atomically decrement product stock
  for (const item of orderItems) {
    const product = products.find((p) => p.id === item.productId);
    if (product) {
      product.stock = Math.max(0, product.stock - item.quantity);
      product.updatedAt = new Date().toISOString();
    }
  }

  if (customerRecord) {
    customerRecord.savedAddress = address;
    customerRecord.savedLandmark = landmark;
  }

  const now = new Date().toISOString();
  const orderId = `UG-${new Date().getFullYear()}-${store.db.nextOrderSeq}`;
  store.db.nextOrderSeq += 1;

  const order: Order = {
    id: orderId,
    customerId: customerRecord?.id ?? null,
    customerName,
    mobile,
    address,
    landmark,
    instructions,
    distanceKm: quote.distanceKm,
    billedDistanceKm: quote.billedDistanceKm,
    extraKm: quote.extraKm,
    freeDeliveryKmApplied: quote.freeDeliveryKm,
    extraKmRateApplied: quote.extraKmRate,
    liveLocationShared,
    lat,
    lng,
    items: orderItems,
    subtotal,
    discount,
    itemsTotal,
    deliveryCharge: quote.deliveryCharge,
    grandTotal,
    paymentMethod,
    paymentStatus,
    paymentReference: paymentReference || (paymentMethod === 'WALLET' ? `WLT-${orderId}` : ''),
    status: 'Order Placed',
    statusHistory: [
      {
        status: 'Order Placed',
        timestamp: now,
        note: 'Order received by URBAN GOLA Gola Bazar.',
        updatedBy: 'System',
      },
    ],
    createdAt: now,
    updatedAt: now,
  };

  store.db.orders.unshift(order);
  await store.save();

  res.status(201).json({
    order,
    walletBalance: customerRecord?.walletBalance,
  });
});

app.get('/api/orders/track/:orderId', (req: AuthedRequest, res: Response) => {
  const orderId = cleanString(req.params.orderId, 32).toUpperCase();
  const order = store.db.orders.find((o) => o.id.toUpperCase() === orderId);
  if (!order) {
    res.status(404).json({ error: 'Order ID not found. Please check and try again.' });
    return;
  }
  const isOwner =
    req.auth &&
    (req.auth.role === 'admin' ||
      (order.customerId && order.customerId === req.auth.sub) ||
      order.mobile === req.auth.mobile);
  if (isOwner) {
    res.json({ order, fullAccess: true });
    return;
  }
  res.json({ order: toPublicTracking(order), fullAccess: false });
});

app.post('/api/orders/:orderId/cancel', requireAuth, async (req: AuthedRequest, res: Response) => {
  const order = store.db.orders.find((o) => o.id === req.params.orderId);
  if (!order) {
    res.status(404).json({ error: 'Order not found.' });
    return;
  }
  const isOwner = order.customerId === req.auth!.sub || order.mobile === req.auth!.mobile;
  if (!isOwner && req.auth!.role !== 'admin') {
    res.status(403).json({ error: 'Not authorized to cancel this order.' });
    return;
  }
  if (order.status !== 'Order Placed') {
    res.status(400).json({ error: 'Only newly placed orders can be cancelled by the customer.' });
    return;
  }
  order.status = 'Cancelled';
  const now = new Date().toISOString();
  order.updatedAt = now;
  order.statusHistory.push({
    status: 'Cancelled',
    timestamp: now,
    note: 'Cancelled by customer.',
    updatedBy: req.auth!.name,
  });
  for (const item of order.items) {
    const product = store.db.products.find((p) => p.id === item.productId);
    if (product) product.stock += item.quantity;
  }
  if (order.paymentMethod === 'WALLET' && order.paymentStatus === 'Paid' && order.customerId) {
    const cust = store.db.customers.find((c) => c.id === order.customerId);
    if (cust) cust.walletBalance += order.grandTotal;
    order.paymentStatus = 'Refunded';
  }
  await store.save();
  res.json({ order });
});

// --- Customer Support Tickets ---
app.post('/api/support', async (req: Request, res: Response) => {
  const name = cleanString(req.body?.name, 80);
  const mobile = normalizeMobile(req.body?.mobile);
  const topic = cleanString(req.body?.topic, 60) || 'General Inquiry';
  const orderId = cleanString(req.body?.orderId, 32).toUpperCase();
  const message = cleanString(req.body?.message, 800);

  if (name.length < 2) {
    res.status(400).json({ error: 'Please enter your name.' });
    return;
  }
  if (!isValidIndianMobile(mobile)) {
    res.status(400).json({ error: 'Please enter a valid 10-digit mobile number so we can call you back.' });
    return;
  }
  if (message.length < 8) {
    res.status(400).json({ error: 'Please share a brief message describing how we can help.' });
    return;
  }

  const now = new Date().toISOString();
  const ticket = {
    id: `SUP-${store.db.nextTicketSeq}`,
    name,
    mobile,
    topic,
    orderId,
    message,
    status: 'Open' as const,
    adminReply: '',
    createdAt: now,
    updatedAt: now,
  };
  store.db.nextTicketSeq += 1;
  store.db.supportTickets.unshift(ticket);
  await store.save();

  res.status(201).json({ ticket });
});

// --- ADMIN ROUTES (Server-side authorized for Ayush & Anuj ONLY) ---
app.get('/api/admin/dashboard', requireAdmin, (_req: Request, res: Response) => {
  const { settings, categories, products, banners, customers, orders, supportTickets } = store.db;
  res.json({
    stats: calculateStats(),
    settings,
    categories: [...categories].sort((a, b) => a.sortOrder - b.sortOrder),
    products,
    banners: [...banners].sort((a, b) => a.sortOrder - b.sortOrder),
    orders,
    supportTickets,
    customers: customers.map((c) => {
      const custOrders = orders.filter((o) => o.customerId === c.id || o.mobile === c.mobile);
      return {
        ...toPublicUser(c),
        orderCount: custOrders.length,
        totalSpent: custOrders
          .filter((o) => o.status !== 'Cancelled')
          .reduce((sum, o) => sum + o.grandTotal, 0),
      };
    }),
  });
});

// Admin image upload (validated base64 PNG/JPEG/WEBP, max 2MB)
app.post('/api/admin/upload', requireAdmin, async (req: Request, res: Response) => {
  const dataUrl = typeof req.body?.dataUrl === 'string' ? req.body.dataUrl : '';
  const match = /^data:image\/(png|jpeg|jpg|webp);base64,([A-Za-z0-9+/=]+)$/.exec(dataUrl);
  if (!match) {
    res.status(400).json({ error: 'Upload a valid PNG, JPG, or WEBP image.' });
    return;
  }
  const ext = match[1] === 'jpeg' ? 'jpg' : match[1];
  const buffer = Buffer.from(match[2], 'base64');
  if (buffer.length === 0 || buffer.length > 2 * 1024 * 1024) {
    res.status(400).json({ error: 'Image size must be under 2 MB.' });
    return;
  }
  // Magic byte sanity check
  const isPng = buffer[0] === 0x89 && buffer[1] === 0x50 && buffer[2] === 0x4e && buffer[3] === 0x47;
  const isJpg = buffer[0] === 0xff && buffer[1] === 0xd8 && buffer[2] === 0xff;
  const isWebp =
    buffer.subarray(0, 4).toString('ascii') === 'RIFF' &&
    buffer.subarray(8, 12).toString('ascii') === 'WEBP';
  if (!isPng && !isJpg && !isWebp) {
    res.status(400).json({ error: 'Uploaded file does not match a valid image signature.' });
    return;
  }

  const filename = `prod-${crypto.randomUUID()}.${ext}`;
  const target = path.resolve(UPLOAD_DIR, filename);
  if (!target.startsWith(UPLOAD_DIR + path.sep)) {
    res.status(403).json({ error: 'Forbidden path.' });
    return;
  }
  await fs.promises.writeFile(target, buffer);
  res.status(201).json({ imageUrl: `/api/uploads/${filename}` });
});

// Admin Category CRUD
app.post('/api/admin/categories', requireAdmin, async (req: Request, res: Response) => {
  const name = cleanString(req.body?.name, 50);
  const description = cleanString(req.body?.description, 180);
  const imageUrl = cleanString(req.body?.imageUrl, 300);

  if (name.length < 2) {
    res.status(400).json({ error: 'Category name is required.' });
    return;
  }
  const slug = slugify(name);
  if (store.db.categories.some((c) => c.slug === slug)) {
    res.status(409).json({ error: 'A category with this name already exists.' });
    return;
  }

  const category = {
    id: `cat-${crypto.randomUUID().slice(0, 8)}`,
    slug,
    name,
    description: description || `Curated ${name.toLowerCase()} essentials at URBAN GOLA.`,
    imageUrl: isSafeImageUrl(imageUrl) ? imageUrl : '/src/assets/images/cat_stationery_1798190414787.jpg',
    sortOrder: store.db.categories.length + 1,
  };
  store.db.categories.push(category);
  await store.save();
  res.status(201).json({ category });
});

app.patch('/api/admin/categories/:id', requireAdmin, async (req: Request, res: Response) => {
  const cat = store.db.categories.find((c) => c.id === req.params.id);
  if (!cat) {
    res.status(404).json({ error: 'Category not found.' });
    return;
  }
  const name = cleanString(req.body?.name, 50);
  const description = cleanString(req.body?.description, 180);
  const imageUrl = cleanString(req.body?.imageUrl, 300);
  if (name.length >= 2) {
    cat.name = name;
    cat.slug = slugify(name);
  }
  if (description) cat.description = description;
  if (imageUrl && isSafeImageUrl(imageUrl)) cat.imageUrl = imageUrl;
  await store.save();
  res.json({ category: cat });
});

app.delete('/api/admin/categories/:id', requireAdmin, async (req: Request, res: Response) => {
  const id = req.params.id;
  if (store.db.products.some((p) => p.categoryId === id)) {
    res.status(400).json({ error: 'Move or delete products inside this category before removing it.' });
    return;
  }
  const idx = store.db.categories.findIndex((c) => c.id === id);
  if (idx === -1) {
    res.status(404).json({ error: 'Category not found.' });
    return;
  }
  store.db.categories.splice(idx, 1);
  await store.save();
  res.json({ deleted: true });
});

// Admin Product CRUD
app.post('/api/admin/products', requireAdmin, async (req: Request, res: Response) => {
  const name = cleanString(req.body?.name, 100);
  const description = cleanString(req.body?.description, 500);
  const categoryId = cleanString(req.body?.categoryId, 64);
  const price = Number(req.body?.price);
  const rawDiscount = req.body?.discountPrice;
  const discountPrice =
    rawDiscount === null || rawDiscount === '' || rawDiscount === undefined
      ? null
      : Number(rawDiscount);
  const stock = Number(req.body?.stock);
  const unitLabel = cleanString(req.body?.unitLabel, 40) || '1 Unit';
  const imageUrl = cleanString(req.body?.imageUrl, 300);

  if (name.length < 2) {
    res.status(400).json({ error: 'Product name is required.' });
    return;
  }
  const category = store.db.categories.find((c) => c.id === categoryId);
  if (!category) {
    res.status(400).json({ error: 'Select a valid product category.' });
    return;
  }
  if (!Number.isFinite(price) || price <= 0 || price > 1_000_000) {
    res.status(400).json({ error: 'Enter a valid MRP price in ₹.' });
    return;
  }
  if (discountPrice !== null && (!Number.isFinite(discountPrice) || discountPrice <= 0 || discountPrice > price)) {
    res.status(400).json({ error: 'Discount price must be greater than 0 and less than or equal to MRP.' });
    return;
  }
  if (!Number.isInteger(stock) || stock < 0 || stock > 100_000) {
    res.status(400).json({ error: 'Stock must be a whole number of 0 or more.' });
    return;
  }

  const now = new Date().toISOString();
  const product = {
    id: `prod-${crypto.randomUUID().slice(0, 8)}`,
    categoryId,
    name,
    description: description || `${name} available at URBAN GOLA, Gola Bazar.`,
    price: Math.round(price),
    discountPrice: discountPrice !== null && discountPrice < price ? Math.round(discountPrice) : null,
    stock,
    imageUrl: isSafeImageUrl(imageUrl) ? imageUrl : category.imageUrl,
    unitLabel,
    featured: Boolean(req.body?.featured),
    bestseller: Boolean(req.body?.bestseller),
    createdAt: now,
    updatedAt: now,
  };
  store.db.products.unshift(product);
  await store.save();
  res.status(201).json({ product });
});

app.patch('/api/admin/products/:id', requireAdmin, async (req: Request, res: Response) => {
  const product = store.db.products.find((p) => p.id === req.params.id);
  if (!product) {
    res.status(404).json({ error: 'Product not found.' });
    return;
  }
  const b = req.body ?? {};
  if (typeof b.name === 'string' && b.name.trim().length >= 2) product.name = cleanString(b.name, 100);
  if (typeof b.description === 'string') product.description = cleanString(b.description, 500);
  if (typeof b.categoryId === 'string' && store.db.categories.some((c) => c.id === b.categoryId)) {
    product.categoryId = b.categoryId;
  }
  if (b.price !== undefined) {
    const price = Number(b.price);
    if (!Number.isFinite(price) || price <= 0) {
      res.status(400).json({ error: 'Invalid MRP price.' });
      return;
    }
    product.price = Math.round(price);
  }
  if (b.discountPrice !== undefined) {
    if (b.discountPrice === null || b.discountPrice === '') {
      product.discountPrice = null;
    } else {
      const dp = Number(b.discountPrice);
      if (!Number.isFinite(dp) || dp <= 0 || dp > product.price) {
        res.status(400).json({ error: 'Discount price must be between ₹1 and the MRP price.' });
        return;
      }
      product.discountPrice = dp < product.price ? Math.round(dp) : null;
    }
  }
  if (b.stock !== undefined) {
    const stock = Number(b.stock);
    if (!Number.isInteger(stock) || stock < 0) {
      res.status(400).json({ error: 'Invalid stock value.' });
      return;
    }
    product.stock = stock;
  }
  if (typeof b.unitLabel === 'string') product.unitLabel = cleanString(b.unitLabel, 40) || '1 Unit';
  if (typeof b.imageUrl === 'string' && isSafeImageUrl(b.imageUrl.trim())) {
    product.imageUrl = b.imageUrl.trim();
  }
  if (typeof b.featured === 'boolean') product.featured = b.featured;
  if (typeof b.bestseller === 'boolean') product.bestseller = b.bestseller;
  product.updatedAt = new Date().toISOString();

  await store.save();
  res.json({ product });
});

app.delete('/api/admin/products/:id', requireAdmin, async (req: Request, res: Response) => {
  const idx = store.db.products.findIndex((p) => p.id === req.params.id);
  if (idx === -1) {
    res.status(404).json({ error: 'Product not found.' });
    return;
  }
  store.db.products.splice(idx, 1);
  await store.save();
  res.json({ deleted: true });
});

// Admin Order status & payment updates
app.patch('/api/admin/orders/:id', requireAdmin, async (req: AuthedRequest, res: Response) => {
  const order = store.db.orders.find((o) => o.id === req.params.id);
  if (!order) {
    res.status(404).json({ error: 'Order not found.' });
    return;
  }
  const newStatus = req.body?.status as OrderStatus | undefined;
  const newPaymentStatus = req.body?.paymentStatus as PaymentStatus | undefined;
  const note = cleanString(req.body?.note, 200);
  const now = new Date().toISOString();

  if (newStatus) {
    if (!ALL_ORDER_STATUSES.includes(newStatus)) {
      res.status(400).json({ error: 'Invalid order status.' });
      return;
    }
    const prev = order.status;
    if (prev !== newStatus) {
      // Restore stock when transitioning into Cancelled
      if (newStatus === 'Cancelled' && prev !== 'Cancelled') {
        for (const item of order.items) {
          const prod = store.db.products.find((p) => p.id === item.productId);
          if (prod) prod.stock += item.quantity;
        }
        if (order.paymentMethod === 'WALLET' && order.paymentStatus === 'Paid' && order.customerId) {
          const cust = store.db.customers.find((c) => c.id === order.customerId);
          if (cust) cust.walletBalance += order.grandTotal;
          order.paymentStatus = 'Refunded';
        }
      }
      order.status = newStatus;
      order.statusHistory.push({
        status: newStatus,
        timestamp: now,
        note: note || `Status updated to ${newStatus}.`,
        updatedBy: req.auth!.name,
      });
    }
  }

  if (newPaymentStatus && ['Pending', 'Awaiting Verification', 'Paid', 'Refunded'].includes(newPaymentStatus)) {
    order.paymentStatus = newPaymentStatus;
  }

  if (newStatus === 'Delivered' && order.paymentMethod === 'COD') {
    order.paymentStatus = 'Paid';
  }

  order.updatedAt = now;
  await store.save();
  res.json({ order, stats: calculateStats() });
});

// Admin Store Settings & Delivery Charge Management
app.patch('/api/admin/settings', requireAdmin, async (req: Request, res: Response) => {
  const s = store.db.settings;
  const b = req.body ?? {};
  if (typeof b.freeDeliveryKm === 'number' && b.freeDeliveryKm >= 0 && b.freeDeliveryKm <= 20) {
    s.freeDeliveryKm = Math.round(b.freeDeliveryKm * 10) / 10;
  }
  if (typeof b.extraKmRate === 'number' && b.extraKmRate >= 0 && b.extraKmRate <= 100) {
    s.extraKmRate = Math.round(b.extraKmRate);
  }
  if (typeof b.maxDeliveryKm === 'number' && b.maxDeliveryKm >= 2 && b.maxDeliveryKm <= 100) {
    s.maxDeliveryKm = Math.round(b.maxDeliveryKm);
  }
  if (typeof b.shopAddress === 'string' && b.shopAddress.trim()) {
    s.shopAddress = cleanString(b.shopAddress, 240);
  }
  if (typeof b.storeHours === 'string' && b.storeHours.trim()) {
    s.storeHours = cleanString(b.storeHours, 100);
  }
  if (typeof b.upiId === 'string' && b.upiId.trim()) {
    s.upiId = cleanString(b.upiId, 80);
  }
  if (typeof b.shopLat === 'number' && Number.isFinite(b.shopLat) && b.shopLat >= -90 && b.shopLat <= 90) {
    s.shopLat = b.shopLat;
  }
  if (typeof b.shopLng === 'number' && Number.isFinite(b.shopLng) && b.shopLng >= -180 && b.shopLng <= 180) {
    s.shopLng = b.shopLng;
  }
  await store.save();
  res.json({ settings: s });
});

// Admin Banner Management
app.post('/api/admin/banners', requireAdmin, async (req: Request, res: Response) => {
  const title = cleanString(req.body?.title, 120);
  const subtitle = cleanString(req.body?.subtitle, 240);
  const ctaLabel = cleanString(req.body?.ctaLabel, 40) || 'Shop Now';
  const targetCategorySlug = cleanString(req.body?.targetCategorySlug, 60) || 'all';
  const imageUrl = cleanString(req.body?.imageUrl, 300);
  const theme = ['crimson', 'light', 'charcoal'].includes(req.body?.theme) ? req.body.theme : 'crimson';

  if (title.length < 3) {
    res.status(400).json({ error: 'Banner title is required.' });
    return;
  }

  const banner = {
    id: `bnr-${crypto.randomUUID().slice(0, 8)}`,
    title,
    subtitle,
    ctaLabel,
    targetCategorySlug,
    imageUrl: isSafeImageUrl(imageUrl) ? imageUrl : '/src/assets/images/cat_jewellery_1798190413398.jpg',
    theme,
    active: req.body?.active !== false,
    sortOrder: store.db.banners.length + 1,
  };
  store.db.banners.push(banner);
  await store.save();
  res.status(201).json({ banner });
});

app.patch('/api/admin/banners/:id', requireAdmin, async (req: Request, res: Response) => {
  const banner = store.db.banners.find((b) => b.id === req.params.id);
  if (!banner) {
    res.status(404).json({ error: 'Banner not found.' });
    return;
  }
  const b = req.body ?? {};
  if (typeof b.title === 'string' && b.title.trim()) banner.title = cleanString(b.title, 120);
  if (typeof b.subtitle === 'string') banner.subtitle = cleanString(b.subtitle, 240);
  if (typeof b.ctaLabel === 'string' && b.ctaLabel.trim()) banner.ctaLabel = cleanString(b.ctaLabel, 40);
  if (typeof b.targetCategorySlug === 'string') banner.targetCategorySlug = cleanString(b.targetCategorySlug, 60);
  if (typeof b.imageUrl === 'string' && isSafeImageUrl(b.imageUrl.trim())) banner.imageUrl = b.imageUrl.trim();
  if (['crimson', 'light', 'charcoal'].includes(b.theme)) banner.theme = b.theme;
  if (typeof b.active === 'boolean') banner.active = b.active;
  await store.save();
  res.json({ banner });
});

app.delete('/api/admin/banners/:id', requireAdmin, async (req: Request, res: Response) => {
  const idx = store.db.banners.findIndex((b) => b.id === req.params.id);
  if (idx === -1) {
    res.status(404).json({ error: 'Banner not found.' });
    return;
  }
  store.db.banners.splice(idx, 1);
  await store.save();
  res.json({ deleted: true });
});

// Admin Support Ticket replies
app.patch('/api/admin/support/:id', requireAdmin, async (req: Request, res: Response) => {
  const ticket = store.db.supportTickets.find((t) => t.id === req.params.id);
  if (!ticket) {
    res.status(404).json({ error: 'Support ticket not found.' });
    return;
  }
  if (req.body?.status === 'Open' || req.body?.status === 'Resolved') {
    ticket.status = req.body.status;
  }
  if (typeof req.body?.adminReply === 'string') {
    ticket.adminReply = cleanString(req.body.adminReply, 600);
  }
  ticket.updatedAt = new Date().toISOString();
  await store.save();
  res.json({ ticket });
});

// Admin customer wallet adjustment
app.patch('/api/admin/customers/:id/wallet', requireAdmin, async (req: Request, res: Response) => {
  const cust = store.db.customers.find((c) => c.id === req.params.id);
  if (!cust) {
    res.status(404).json({ error: 'Customer not found.' });
    return;
  }
  const delta = Number(req.body?.delta);
  if (!Number.isFinite(delta) || Math.abs(delta) > 50000) {
    res.status(400).json({ error: 'Invalid wallet adjustment amount.' });
    return;
  }
  cust.walletBalance = Math.max(0, Math.round(cust.walletBalance + delta));
  await store.save();
  res.json({ customer: toPublicUser(cust) });
});

// --- Unknown API routes return clean JSON 404 ---
app.all('/api/*', (_req: Request, res: Response) => {
  res.status(404).json({ error: 'API route not found.' });
});

async function start(): Promise<void> {
  if (process.env.NODE_ENV === 'production') {
    const distDir = path.resolve(process.cwd(), 'dist');
    app.use(express.static(distDir));
    app.get('*', (_req: Request, res: Response) => {
      res.sendFile(path.resolve(distDir, 'index.html'));
    });
  } else {
    const vite = await createViteServer({
      server: { middlewareMode: true },
      appType: 'spa',
    });
    app.use(vite.middlewares);
  }

  app.listen(PORT, '0.0.0.0', () => {
    console.log(`URBAN GOLA server listening on http://localhost:${PORT}`);
  });
}

start().catch((err) => {
  console.error('Failed to start URBAN GOLA server:', err);
  process.exit(1);
});
