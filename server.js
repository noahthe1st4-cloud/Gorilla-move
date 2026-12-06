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

/* monsters: the server owns them so every player sees the same ones */
const MON_BASE = 5;              // monsters for one player in VR
const MON_PER_PLAYER = 2;        // extra monsters for each further player
const MON_CAP = 20;
const MON_HP = 2;                // punches to kill one
const MON_CY = 0.9;              // height of the monster's centre
const MON_R = 0.65;              // hit radius of a monster
const HAND_R = 0.09;
const CATCH_DIST = 0.7;          // a monster this close to your head or chest catches you
const CATCH_IMMUNE_MS = 9000;
const PUNCH_SPEED = 2.2;         // m/s a hand must be moving to hurt a monster
const PUNCH_FRESH_MS = 250;
const HIT_GAP_MS = 300;
const SPAWN_GAP_MS = 1500;
const ACTIVE_MS = 3000;          // a player counts as in VR if a pose arrived this recently
const SIGHT = 12;                // a monster sees a player this far away, if nothing is in the way
const HEAR = 3.5;                // and notices anyone this close even through a wall
const LOSE_MS = 5000;            // how long a monster keeps chasing after it loses sight
const ALERT_R = 8;               // a monster that spots you wakes up the ones this close to it
const SPAWN_MIN_DIST = 14;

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

/* ---------- the facility (1 cell = 1 metre) ---------- */
/* # wall   . floor   S spawn pad   c low crate (1.1 m)   C tall crate (2.2 m) */
const MAP_ROWS = ["################################################################################################", "##############.................#################################################################", "##........####..#..#..#..#..#..#######.........######.C..C..C..C..C..C.####...................##", "##.S.S.S..####..#..#..#..#..#................c.######.C..C..C..C..C..C.####.C...............C.##", "##........####..#..#..#..#..#..........c.......######..................####...................##", "##.SS.SS.......................#########.###.########..c.ccc.ccc.ccc...####...................##", "##...............###..################....#....######..................####..cccc.cccc.cccc...##", "##.S.S.S..#####..###..################....#....######..................####...................##", "##........####.....................#####.###.##...............................................##", "##........####........c............###....#............c.ccc.ccc.ccc...............####.......##", "#####..#######..cc..............c..###....#....######..................####........####.......##", "#####..#######.....................#####.###.########..................####..cccc.cccc.cccc...##", "#####..#######....##.c.....c..##...###....#....######..................####...................##", "#####..#######....##..........##...###....#....######..c.ccc.ccc.ccc...####...................##", "#####..#######........................##.###.########.................C####........####.......##", "#####..#######.........CC......................######.................C####........####.......##", "#####..#######......C..CC..........###.........######..................####...................##", "#####..#######.........CC...C......######..################################..cccc.cccc.cccc...##", "#####..#######.........CC..........######..################################...................##", "#####..#######.....................######..################################...................##", "###..................c....c........######..################################...C...........C...##", "###.....................C..........######..################################...................##", "###...#.c...##....##..........##...##..........######....................##...................##", "###...#..#..##....##..........##...##........c.######....................###############..######", "###.C.#..#..##..c........c......cc.##..........######.................#..###############..######", "###.C....#..##.....................##...#...#..######...CCC.....CCC......###############..######", "###...#..#..##.....................##..........######...CCC.....CCC......###############..######", "###...#.....##########..#############..........######...CCC.....CCC......###############..######", "###...#..#C.##########..#############.....#..............................###############..######", "###...#..#C.##########..#############....................................###############..######", "###......#..###...................###..........######..ccccccccccccccc...###############..######", "###...#..#..###...................###...#...#..######....................###############..######", "###...#.....###...CC......CC......###..........######....................###############..######", "###.c.............CC......CC...................######...CCC.....CCC......###############..######", "###.c.....................................c....######...CCC.....CCC......###############..######", "###.....c...###.......cccccc..CC..###.CC.......######...CCC.....CCC......###############..######", "###.........###.....CC........CC..###.CC.....c.######.....................................######", "#####..########.....CC............###...........#####.....................................######", "#####..###############..##############################................#..###############..######", "#####..###############..#############################....................###############..######", "#####..###############..#############################....................###############..######", "#####..###############..####################################..##########################..######", "#####..###############..####################################..##########################..######", "#####..###############..####################################..##########################..######", "###..........#.................................#############..##########################..######", "###..........#.................................#############..##########################..######", "###..CC..CC..#.................................#############..##########################..######", "###..CC..CC..#..#..#####..#####..#####..#####.....##########..##########################..######", "###..CCc.CC..#...............................................................................###", "###....c.....#......C.................C........###...........................................###", "###....c.......................................###..c.......c.......c.......c.......c........###", "###....c........#..#####..#####..#####..#####..###........................................##.###", "###....c.....#..................................##....CC....CC....CC....CC....CC....CC.......###", "###..........#..................C...............##....CC....CC....CC....CC....CC....CC.......###", "###..CC..CC..#.................................###...........................................###", "###..CC..CC..#..#..#####..#####..#####..#####..###........................................##.###", "###..CC..CC..#.................................###...........................................###", "###..........#............C...............C....###...........................................###", "###..........#.................................###....CC....CC....CC....CC....CC....CC.......###", "###..........#..#..#####..#####..#####..#####..###....CC....CC....CC....CC....CC....CC....##.###", "###..........#.................................###...........................................###", "##############################..##################..........c...........c...........c........###", "##############################..##################...........................................###", "##############################..##################........................................##.###", "##############.................................###....CC....CC....CC....CC....CC....CC.......###", "##############..........c...........c..........###....CC....CC....CC....CC....CC....CC.......###", "##############...##........................##..###...........................................###", "##############...##.......########.........##..###................c...........c...........##.###", "##############......c.....########......c......###...........................................###", "##############............########.............###...........................................###", "##############........##..########...##...............CC....CC....CC....CC....CC....CC.......###", "##############........##..########...##...............CC....CC....CC....CC....CC....CC....##.###", "##############......c.....########......c......###...........................................###", "##############............########.............###...........................................###", "##############...##........................##..###...........................................###", "##############...##........................##..###.....c.......c.......c.......c.......c..##.###", "##############.................................###...........................................###", "################################################################################################", "################################################################################################", "################################################################################################"];
const MW = MAP_ROWS[0].length, MH = MAP_ROWS.length;
const cellCh = (cx, cz) => (cx < 0 || cz < 0 || cx >= MW || cz >= MH) ? '#' : MAP_ROWS[cz][cx];
const walkable = (cx, cz) => { const c = cellCh(cx, cz); return c === '.' || c === 'S'; };
const SPAWNS = [], WALK = [];
for (let z = 0; z < MH; z++) for (let x = 0; x < MW; x++) {
  if (cellCh(x, z) === 'S') SPAWNS.push([x + 0.5, z + 0.5]);
  if (walkable(x, z)) WALK.push([x, z]);
}
const cidx = (x, z) => z * MW + x;
const NB = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]];
const stepOk = (x, z, dx, dz) => walkable(x + dx, z + dz) && (!dx || !dz || (walkable(x + dx, z) && walkable(x, z + dz)));
/* distance (in steps) from every cell to (sx, sz). The start may be a blocked cell, for example a crate someone is standing on. */
function bfs(sx, sz) {
  const dist = new Int16Array(MW * MH).fill(-1);
  if (sx < 0 || sz < 0 || sx >= MW || sz >= MH) return dist;
  const q = [[sx, sz]]; dist[cidx(sx, sz)] = 0;
  for (let i = 0; i < q.length; i++) {
    const [x, z] = q[i], d = dist[cidx(x, z)];
    for (const [dx, dz] of NB) {
      const nx = x + dx, nz = z + dz;
      if (!walkable(nx, nz) || dist[cidx(nx, nz)] >= 0) continue;
      if (dx && dz && !(walkable(x + dx, z) && walkable(x, z + dz))) continue;
      dist[cidx(nx, nz)] = d + 1; q.push([nx, nz]);
    }
  }
  return dist;
}
/* walls and tall crates block sight; low crates do not */
function los(ax, az, bx, bz) {
  const d = Math.hypot(bx - ax, bz - az), n = Math.max(1, Math.ceil(d / 0.25));
  for (let i = 1; i < n; i++) {
    const c = cellCh(Math.floor(ax + (bx - ax) * i / n), Math.floor(az + (bz - az) * i / n));
    if (c === '#' || c === 'C') return false;
  }
  return true;
}
const clearAt = (x, z) => walkable(Math.floor(x - 0.3), Math.floor(z - 0.3)) && walkable(Math.floor(x + 0.3), Math.floor(z - 0.3)) &&
  walkable(Math.floor(x - 0.3), Math.floor(z + 0.3)) && walkable(Math.floor(x + 0.3), Math.floor(z + 0.3));
function tryMove(m, nx, nz) { if (clearAt(nx, m.z)) m.x = nx; if (clearAt(m.x, nz)) m.z = nz; }
/* the next cell centre to walk to so that dist goes down, or null */
function nextStep(m, dist) {
  const cx = Math.floor(m.x), cz = Math.floor(m.z);
  if (cx < 0 || cz < 0 || cx >= MW || cz >= MH) return null;
  const cur = dist[cidx(cx, cz)];
  if (cur <= 0) return null;
  let best = cur, bx = -1, bz = -1;
  for (const [dx, dz] of NB) {
    if (!stepOk(cx, cz, dx, dz)) continue;
    const dd = dist[cidx(cx + dx, cz + dz)];
    if (dd >= 0 && dd < best) { best = dd; bx = cx + dx; bz = cz + dz; }
  }
  return bx < 0 ? null : [bx + 0.5, bz + 0.5];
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
    room = { code, players: new Map(), it: null, grace: 0, monsters: [], nextMon: 1, lastSpawn: 0, lastStep: Date.now() };
    rooms.set(code, room);
  }
  if (room.players.size >= MAX_PLAYERS) { conn.send(JSON.stringify({ t: 'full', why: 'room' })); conn.terminate(); return; }
  const used = new Set([...room.players.values()].map(q => q.color));
  let color = 0; while (used.has(color)) color++;
  p.room = room; p.name = cleanName(m.name); p.color = color;
  room.players.set(p.id, p);
  const players = [...room.players.values()].map(q => ({ id: q.id, name: q.name, color: q.color }));
  conn.send(JSON.stringify({ t: 'welcome', id: p.id, room: code, slot: color, players, it: room.it, map: MAP_ROWS, spawn: SPAWNS[color % SPAWNS.length] }));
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
function handSpeed(p, m, now) {
  const prev = p.pose;
  for (const k of ['l', 'r']) {
    p.hv[k] = 0; p.hd[k] = null;
    if (!prev || !prev[k] || !m[k]) continue;
    const dt = (now - prev.at) / 1000;
    if (dt < 0.03 || dt > 0.3) continue;
    const dx = m[k][0] - prev[k][0], dy = m[k][1] - prev[k][1], dz = m[k][2] - prev[k][2];
    const d = Math.hypot(dx, dy, dz), v = d / dt;
    if (v > 25) continue;                      // a teleport or reset, not a punch
    p.hv[k] = v;
    if (d > 1e-6) p.hd[k] = [dx / d, dy / d, dz / d];
  }
}
function pose(p, m) {
  const now = Date.now();
  if (now - p.lastPose < POSE_MIN_GAP_MS) return;
  if (!num3(m.h) || !num4(m.q)) return;
  if (m.l != null && !num3(m.l)) return;
  if (m.r != null && !num3(m.r)) return;
  handSpeed(p, m, now);
  p.lastPose = now;
  const fl = m.f && num3(m.d) ? 1 : 0;
  p.pose = { h: m.h, q: m.q, l: m.l || null, r: m.r || null, at: now };
  broadcast(p.room, { t: 'p', id: p.id, h: m.h, q: m.q, l: m.l || null, r: m.r || null, f: fl, d: fl ? m.d : null }, p.id, true);
}
function tag(room, from, to, now) {
  room.it = to.id; room.grace = now + TAG_GRACE_MS; from.immune = now + NO_TAGBACK_MS;
  broadcast(room, { t: 'it', id: to.id, by: from.id });
}


function flowFor(p, now) {
  const cx = Math.floor(p.pose.h[0]), cz = Math.floor(p.pose.h[2]);
  if (!p.flow || p.flow.cx !== cx || p.flow.cz !== cz || now - p.flow.at > 500) p.flow = { cx, cz, at: now, dist: bfs(cx, cz) };
  return p.flow.dist;
}
function chase(room, m, p, now) {
  m.state = 'chase'; m.target = p.id; m.lastSeen = now; m.lastX = p.pose.h[0]; m.lastZ = p.pose.h[2];
}
function alertNear(room, m, p, now) {
  for (const o of room.monsters) {
    if (o === m || o.state === 'chase') continue;
    if (Math.hypot(o.x - m.x, o.z - m.z) <= ALERT_R) chase(room, o, p, now);
  }
}
function setGoal(m, gx, gz) { m.goal = [gx, gz]; m.gdist = bfs(gx, gz); }
function pickWander(m, now) {
  for (let i = 0; i < 30; i++) {
    const c = WALK[Math.floor(Math.random() * WALK.length)];
    const d = Math.hypot(c[0] + 0.5 - m.x, c[1] + 0.5 - m.z);
    if (d >= 4 && d <= 14) { setGoal(m, c[0], c[1]); return; }
  }
  m.goal = null; m.pauseUntil = now + 1000;
}

function stepMonsters(room, now) {
  const dt = Math.min(0.1, Math.max(0, (now - room.lastStep) / 1000));
  room.lastStep = now;
  const act = [];
  for (const p of room.players.values()) if (p.pose && now - p.pose.at < ACTIVE_MS) act.push(p);
  const mons = room.monsters;
  if (!act.length) {
    if (mons.length) { mons.length = 0; broadcast(room, { t: 'm', m: [] }); }
    return;
  }
  const want = Math.min(MON_CAP, MON_BASE + MON_PER_PLAYER * (act.length - 1));
  if (mons.length < want && now - room.lastSpawn >= SPAWN_GAP_MS) {
    room.lastSpawn = now;
    for (let tries = 0; tries < 40; tries++) {                 // somewhere far away and out of sight
      const c = WALK[Math.floor(Math.random() * WALK.length)], x = c[0] + 0.5, z = c[1] + 0.5;
      if (act.some(p => Math.hypot(p.pose.h[0] - x, p.pose.h[2] - z) < SPAWN_MIN_DIST || los(x, z, p.pose.h[0], p.pose.h[2]))) continue;
      mons.push({ id: room.nextMon++, x, z, ry: Math.random() * 6.28, hp: MON_HP, spd: 1.9 + Math.random() * 1.3, wspd: 0.8 + Math.random() * 0.4,
        stun: 0, kx: 0, kz: 0, lastHit: 0, state: 'wander', target: 0, lastSeen: 0, lastX: 0, lastZ: 0, goal: null, gdist: null, pauseUntil: now + Math.random() * 2000, searchUntil: 0 });
      break;
    }
  }
  if (mons.length > want) mons.splice(want);

  for (const m of mons) {
    // what does it notice?
    let seen = null, sd = Infinity;
    for (const p of act) {
      const d = Math.hypot(p.pose.h[0] - m.x, p.pose.h[2] - m.z);
      if (d > SIGHT || d >= sd) continue;
      if (d < HEAR || los(m.x, m.z, p.pose.h[0], p.pose.h[2])) { seen = p; sd = d; }
    }
    if (seen) {
      const was = m.state;
      chase(room, m, seen, now);
      if (was !== 'chase') alertNear(room, m, seen, now);
    } else if (m.state === 'chase' && now - m.lastSeen > LOSE_MS) {
      m.state = 'search'; m.searchUntil = now + 6000; setGoal(m, Math.floor(m.lastX), Math.floor(m.lastZ));
    }

    // where does it go?
    let dx = 0, dz = 0, sp = 0;
    if (m.state === 'chase') {
      const tp = room.players.get(m.target);
      if (!tp || !tp.pose || now - tp.pose.at > ACTIVE_MS) { m.state = 'search'; m.searchUntil = now + 6000; setGoal(m, Math.floor(m.lastX), Math.floor(m.lastZ)); }
      else {
        const tx = tp.pose.h[0], tz = tp.pose.h[2], d = Math.hypot(tx - m.x, tz - m.z);
        let ax = tx, az = tz;
        if (!(d < 5 && los(m.x, m.z, tx, tz))) { const nx = nextStep(m, flowFor(tp, now)); if (nx) { ax = nx[0]; az = nx[1]; } }
        const l = Math.hypot(ax - m.x, az - m.z);
        if (l > 0.05 && d > 0.4) { dx = (ax - m.x) / l; dz = (az - m.z) / l; sp = m.spd; }
        if (d > 0.05) m.ry = Math.atan2(tx - m.x, tz - m.z);
      }
    }
    if (m.state !== 'chase') {
      if (m.state === 'search' && now > m.searchUntil) m.state = 'wander';
      if (now >= m.pauseUntil) {
        if (!m.goal || !m.gdist) pickWander(m, now);
        else {
          const nx = nextStep(m, m.gdist);
          if (!nx) { m.goal = null; m.gdist = null; m.pauseUntil = now + 1000 + Math.random() * 2500; if (m.state === 'search') m.state = 'wander'; }
          else {
            const l = Math.hypot(nx[0] - m.x, nx[1] - m.z);
            if (l > 0.02) { dx = (nx[0] - m.x) / l; dz = (nx[1] - m.z) / l; m.ry = Math.atan2(dx, dz); }
            sp = m.state === 'search' ? m.spd * 0.8 : m.wspd;
          }
        }
      }
    }
    if (m.stun > 0) sp = 0;
    m.stun = Math.max(0, m.stun - dt);
    const k = Math.exp(-dt * 6); m.kx *= k; m.kz *= k;
    tryMove(m, m.x + (dx * sp + m.kx) * dt, m.z + (dz * sp + m.kz) * dt);
  }
  for (let i = 0; i < mons.length; i++) for (let j = i + 1; j < mons.length; j++) {   // do not stack up
    const a = mons[i], b = mons[j], ddx = b.x - a.x, ddz = b.z - a.z, d2 = ddx * ddx + ddz * ddz;
    if (d2 > 0.49) continue;
    const d = Math.sqrt(d2) || 0.01, push = (0.7 - d) / 2;
    const ux = d2 ? ddx / d : 1, uz = d2 ? ddz / d : 0;
    tryMove(a, a.x - ux * push, a.z - uz * push); tryMove(b, b.x + ux * push, b.z + uz * push);
  }

  for (const p of act) {                        // caught
    if (now < p.catchImmune) continue;
    const h = p.pose.h, chest = [h[0], h[1] - 0.3, h[2]];
    for (const m of mons) {
      const c = [m.x, MON_CY, m.z];
      if (dist2(h, c) < CATCH_DIST ** 2 || dist2(chest, c) < CATCH_DIST ** 2) {
        p.catchImmune = now + CATCH_IMMUNE_MS;
        broadcast(room, { t: 'caught', id: p.id, m: m.id });
        break;
      }
    }
  }

  for (const p of act) {                        // punches
    if (now - p.pose.at > PUNCH_FRESH_MS) continue;
    for (const k of ['l', 'r']) {
      const hp = p.pose[k];
      if (!hp || p.hv[k] < PUNCH_SPEED) continue;
      for (let i = 0; i < mons.length; i++) {
        const m = mons[i];
        if (now - m.lastHit < HIT_GAP_MS) continue;
        if (dist2(hp, [m.x, MON_CY, m.z]) > (MON_R + HAND_R) ** 2) continue;
        m.lastHit = now; m.hp--;
        const hd = p.hd[k] || [0, 0, 0];
        let dx = hd[0], dz = hd[2];
        const l = Math.hypot(dx, dz);
        if (l > 0.05) { dx /= l; dz /= l; } else { const a = Math.random() * Math.PI * 2; dx = Math.cos(a); dz = Math.sin(a); }
        dx = +dx.toFixed(2); dz = +dz.toFixed(2);
        if (m.hp <= 0) {
          mons.splice(i, 1); p.kills++;
          broadcast(room, { t: 'kill', m: m.id, by: p.id, pos: [+m.x.toFixed(2), MON_CY, +m.z.toFixed(2)], dir: [dx, dz], k: p.kills });
        } else {
          m.stun = 0.45; m.kx = dx * 4; m.kz = dz * 4;
          chase(room, m, p, now); alertNear(room, m, p, now);
          broadcast(room, { t: 'hit', m: m.id, by: p.id, pos: hp, dir: [dx, dz] });
        }
        break;
      }
    }
  }

  if (mons.length) {
    const f = v => +v.toFixed(2);
    broadcast(room, { t: 'm', m: mons.map(m => [m.id, f(m.x), f(m.z), f(m.ry), m.hp, m.state === 'chase' ? 1 : 0]) }, undefined, true);
  }
}

setInterval(() => {
  const now = Date.now();
  for (const room of rooms.values()) {
    stepMonsters(room, now);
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
  const p = { id: nextId++, conn, room: null, name: '', color: 0, pose: null, lastPose: 0, immune: 0, hv: { l: 0, r: 0 }, hd: { l: null, r: null }, kills: 0, catchImmune: 0 };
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
module.exports = { server, rooms, MAP_ROWS, los, walkable, cellCh, bfs };
