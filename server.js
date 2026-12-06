'use strict';
/*
  Gorilla Move multiplayer server. No dependencies: run it with `node server.js`.
  It serves index.html and a WebSocket endpoint at /ws.

  Players join a room by code. Each client simulates its own movement and sends
  its head and hand positions about 20 times a second. The server relays those
  to the rest of the room and decides who is "it" and when a tag happens.
*/
const http = require('http');
const crypto = require('crypto');
const fs = require('fs');
const os = require('os');
const path = require('path');

const PORT = Number(process.env.PORT) || 8080;
const MAX_PLAYERS = 10;          // per room
const MAX_ROOMS = 200;
const MAX_PER_IP = 12;
const TAG_DIST = 0.4;            // metres from the tagger's hand to another player's head or chest
const START_GRACE_MS = 4000;     // pause after "it" is first picked
const TAG_GRACE_MS = 800;        // pause after a tag before the next one can happen
const NO_TAGBACK_MS = 3000;      // the player who was just "it" cannot be tagged straight back
const POSE_MIN_GAP_MS = 35;      // ignore pose updates faster than ~28 per second
const STALE_MS = 1000;           // poses older than this do not count for tagging
const MAX_MSG = 4096;

/* ---------- minimal WebSocket (RFC 6455) ---------- */
const GUID = '258EAFA5-E914-47DA-95CA-C5AB0DC85B11';
class Conn {
  constructor(socket) {
    this.s = socket; this.buf = Buffer.alloc(0); this.frag = null; this.fragLen = 0;
    this.dead = false; this.alive = true; this.onmessage = null; this.onclose = null;
    socket.setNoDelay(true);
    socket.on('data', d => this.data(d));
    socket.on('close', () => this.terminate());
    socket.on('error', () => this.terminate());
  }
  data(d) {
    if (this.dead) return;
    this.buf = Buffer.concat([this.buf, d]);
    if (this.buf.length > MAX_MSG * 4) return this.terminate();
    for (;;) {
      const f = this.parse();
      if (!f || this.dead) break;
      this.frame(f);
      if (this.dead) break;
    }
  }
  parse() {
    const b = this.buf;
    if (b.length < 2) return null;
    const fin = !!(b[0] & 0x80), op = b[0] & 0x0f, masked = !!(b[1] & 0x80);
    let len = b[1] & 0x7f, off = 2;
    if (len === 126) { if (b.length < 4) return null; len = b.readUInt16BE(2); off = 4; }
    else if (len === 127) {
      if (b.length < 10) return null;
      if (b.readUInt32BE(2) !== 0) { this.terminate(); return null; }
      len = b.readUInt32BE(6); off = 10;
    }
    if (len > MAX_MSG || !masked) { this.terminate(); return null; }   // clients must mask their frames
    if (b.length < off + 4 + len) return null;
    const mask = b.subarray(off, off + 4), payload = Buffer.allocUnsafe(len);
    for (let i = 0; i < len; i++) payload[i] = b[off + 4 + i] ^ mask[i & 3];
    this.buf = b.subarray(off + 4 + len);
    return { fin, op, payload };
  }
  frame(f) {
    this.alive = true;
    if (f.op === 0x8) { this.send(Buffer.alloc(0), 0x8); this.terminate(); return; }   // close
    if (f.op === 0x9) { this.send(f.payload, 0xA); return; }                              // ping -> pong
    if (f.op === 0xA) return;                                                             // pong
    if (f.op === 0x1) { this.frag = [f.payload]; this.fragLen = f.payload.length; }       // text
    else if (f.op === 0x0 && this.frag) { this.frag.push(f.payload); this.fragLen += f.payload.length; }
    else return;                                                                          // binary: ignore
    if (this.fragLen > MAX_MSG) { this.terminate(); return; }
    if (f.fin) {
      const text = Buffer.concat(this.frag).toString('utf8');
      this.frag = null; this.fragLen = 0;
      if (this.onmessage) this.onmessage(text);
    }
  }
  send(data, op = 0x1) {
    if (this.dead) return;
    const p = Buffer.isBuffer(data) ? data : Buffer.from(data), n = p.length;
    let h;
    if (n < 126) h = Buffer.from([0x80 | op, n]);
    else if (n < 65536) { h = Buffer.alloc(4); h[0] = 0x80 | op; h[1] = 126; h.writeUInt16BE(n, 2); }
    else { h = Buffer.alloc(10); h[0] = 0x80 | op; h[1] = 127; h.writeUInt32BE(0, 2); h.writeUInt32BE(n, 6); }
    try { this.s.write(Buffer.concat([h, p])); } catch (e) { this.terminate(); }
  }
  congested() { return this.s.writableLength > 64 * 1024; }
  terminate() {
    if (this.dead) return;
    this.dead = true;
    try { this.s.destroy(); } catch (e) { /* already gone */ }
    if (this.onclose) this.onclose();
  }
}

/* ---------- rooms ---------- */
const rooms = new Map();
const perIp = new Map();
let nextId = 1;

const cleanRoom = s => String(s || 'LOBBY').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 8) || 'LOBBY';
const cleanName = s => String(s || '').replace(/[^\w \-]/g, '').trim().slice(0, 16) || 'Gorilla';
const num3 = a => Array.isArray(a) && a.length === 3 && a.every(v => typeof v === 'number' && isFinite(v) && Math.abs(v) < 1e5);
const num4 = a => Array.isArray(a) && a.length === 4 && a.every(v => typeof v === 'number' && isFinite(v) && Math.abs(v) <= 2);
const dist2 = (a, b) => (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2;

function broadcast(room, obj, exceptId, droppable) {
  const text = JSON.stringify(obj);
  for (const p of room.players.values()) {
    if (p.id === exceptId) continue;
    if (droppable && p.conn.congested()) continue;
    p.conn.send(text);
  }
}
function pickIt(room, now) {
  const list = [...room.players.values()];
  room.it = list.length >= 2 ? list[Math.floor(Math.random() * list.length)].id : null;
  room.grace = now + START_GRACE_MS;
  broadcast(room, { t: 'it', id: room.it, by: null });
}
function join(p, m, conn) {
  const code = cleanRoom(m.room);
  let room = rooms.get(code);
  if (!room) {
    if (rooms.size >= MAX_ROOMS) { conn.send(JSON.stringify({ t: 'full', why: 'busy' })); conn.terminate(); return; }
    room = { code, players: new Map(), it: null, grace: 0 };
    rooms.set(code, room);
  }
  if (room.players.size >= MAX_PLAYERS) { conn.send(JSON.stringify({ t: 'full', why: 'room' })); conn.terminate(); return; }
  const used = new Set([...room.players.values()].map(q => q.color));
  let color = 0; while (used.has(color)) color++;
  p.room = room; p.name = cleanName(m.name); p.color = color;
  room.players.set(p.id, p);
  const players = [...room.players.values()].map(q => ({ id: q.id, name: q.name, color: q.color }));
  conn.send(JSON.stringify({ t: 'welcome', id: p.id, room: code, slot: color, players, it: room.it }));
  broadcast(room, { t: 'join', id: p.id, name: p.name, color: p.color }, p.id);
  if (room.it === null && room.players.size >= 2) pickIt(room, Date.now());
}
function leave(p) {
  const room = p.room;
  if (!room) return;
  p.room = null;
  room.players.delete(p.id);
  if (room.players.size === 0) { rooms.delete(room.code); return; }
  broadcast(room, { t: 'leave', id: p.id });
  if (room.it === p.id) pickIt(room, Date.now());
  else if (room.players.size < 2 && room.it !== null) { room.it = null; broadcast(room, { t: 'it', id: null, by: null }); }
}
function pose(p, m) {
  const now = Date.now();
  if (now - p.lastPose < POSE_MIN_GAP_MS) return;
  if (!num3(m.h) || !num4(m.q)) return;
  if (m.l != null && !num3(m.l)) return;
  if (m.r != null && !num3(m.r)) return;
  p.lastPose = now;
  p.pose = { h: m.h, q: m.q, l: m.l || null, r: m.r || null, at: now };
  broadcast(p.room, { t: 'p', id: p.id, h: m.h, q: m.q, l: m.l || null, r: m.r || null }, p.id, true);
}
function tag(room, from, to, now) {
  room.it = to.id; room.grace = now + TAG_GRACE_MS; from.immune = now + NO_TAGBACK_MS;
  broadcast(room, { t: 'it', id: to.id, by: from.id });
}

setInterval(() => {
  const now = Date.now();
  for (const room of rooms.values()) {
    if (!room.it || room.players.size < 2 || now < room.grace) continue;
    const it = room.players.get(room.it);
    if (!it || !it.pose || now - it.pose.at > STALE_MS) continue;
    const hands = [it.pose.l, it.pose.r].filter(Boolean);
    if (!hands.length) continue;
    for (const o of room.players.values()) {
      if (o === it || !o.pose || now - o.pose.at > STALE_MS || now < o.immune) continue;
      const pts = [o.pose.h, [o.pose.h[0], o.pose.h[1] - 0.3, o.pose.h[2]]];
      let hit = false;
      for (const hp of hands) for (const q of pts) if (dist2(hp, q) < TAG_DIST * TAG_DIST) hit = true;
      if (hit) { tag(room, it, o, now); break; }
    }
  }
}, 50);

/* ---------- http + upgrade ---------- */
const INDEX = path.join(__dirname, 'index.html');
const server = http.createServer((req, res) => {
  const url = req.url.split('?')[0];
  if (url === '/' || url === '/index.html') {
    fs.readFile(INDEX, (err, data) => {
      if (err) { res.writeHead(500); res.end('index.html is missing next to server.js'); return; }
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      res.end(data);
    });
  } else if (url === '/healthz') {
    let n = 0; for (const r of rooms.values()) n += r.players.size;
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(JSON.stringify({ ok: true, rooms: rooms.size, players: n }));
  } else { res.writeHead(404); res.end('Not found'); }
});

server.on('upgrade', (req, socket) => {
  const ip = req.headers['x-forwarded-for'] ? String(req.headers['x-forwarded-for']).split(',')[0].trim() : req.socket.remoteAddress;
  const key = req.headers['sec-websocket-key'];
  if (req.url.split('?')[0] !== '/ws' || !key || String(req.headers.upgrade).toLowerCase() !== 'websocket' || (perIp.get(ip) || 0) >= MAX_PER_IP) {
    socket.destroy(); return;
  }
  const accept = crypto.createHash('sha1').update(key + GUID).digest('base64');
  socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + accept + '\r\n\r\n');
  perIp.set(ip, (perIp.get(ip) || 0) + 1);

  const conn = new Conn(socket);
  const p = { id: nextId++, conn, room: null, name: '', color: 0, pose: null, lastPose: 0, immune: 0 };
  conn.onmessage = raw => {
    let m;
    try { m = JSON.parse(raw); } catch (e) { return; }
    if (!m || typeof m.t !== 'string') return;
    if (m.t === 'join' && !p.room) join(p, m, conn);
    else if (m.t === 'pose' && p.room) pose(p, m);
  };
  conn.onclose = () => {
    leave(p);
    const n = (perIp.get(ip) || 1) - 1;
    if (n <= 0) perIp.delete(ip); else perIp.set(ip, n);
  };
  conn.joinTimer = setTimeout(() => { if (!p.room) conn.terminate(); }, 10000);   // must join within 10 s
});

/* drop connections that stop answering */
setInterval(() => {
  for (const room of rooms.values()) for (const p of room.players.values()) {
    if (!p.conn.alive) { p.conn.terminate(); continue; }
    p.conn.alive = false;
    p.conn.send(Buffer.alloc(0), 0x9);
  }
}, 15000);

if (require.main === module) {
  server.listen(PORT, '0.0.0.0', () => {
    console.log('Gorilla Move multiplayer is running.');
    console.log('  This computer:  http://localhost:' + PORT);
    for (const list of Object.values(os.networkInterfaces()))
      for (const i of list || []) if (i.family === 'IPv4' && !i.internal) console.log('  Same network:   http://' + i.address + ':' + PORT);
    console.log('Headset browsers need https for VR. See README.md.');
  });
}
module.exports = { server, rooms };
