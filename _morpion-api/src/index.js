// Shared leaderboard for Morpion Solitaire 5T# (jacobbudnitz.com/morpion).
//
//   GET  /morpion/api/scores          every shared score, best first
//   GET  /morpion/api/scores/<id>     one score with its full move list
//   POST /morpion/api/scores          submit a game; it is replayed here and
//                                     stored only if every move is legal
//   GET  /morpion/api/card/<id>.png   the scorecard picture for that score
//   GET  /morpion/s/<id>              share page: link previews show the card,
//                                     people are sent on to the replay

const SITE = "https://jacobbudnitz.com";
const MIN_X = 0, MAX_X = 28, MIN_Y = 0, MAX_Y = 8;
const DIRS = { "-": [1, 0], "|": [0, 1], "\\": [1, 1], "/": [1, -1] };
const SMILEY = `${SITE}/images/webclip.png?v=20260606`; // the site's own preview image, used when a score has no card
const OFFICIAL = [193, 190, 187, 185, 182, 178]; // verified records listed on the page
const MAX_BODY = 1_200_000;
const MAX_CARD = 700_000;
const CARD_W = 1200, CARD_H = 630;
const PER_HOUR = 30;
const ID_RE = /^[a-z0-9]{12}$/;

const inBounds = (x, y) => x >= MIN_X && x <= MAX_X && y >= MIN_Y && y <= MAX_Y;
const isInt = (v) => Number.isInteger(v);

class Reject extends Error {}

// Same rules the page applies when it imports a game: 36 distinct starting dots
// on the 29 x 9 board; each move adds one new dot that completes a straight run
// of five, and no two runs in the same direction may share a unit edge.
function checkGame(inits, moves) {
  if (!Array.isArray(inits) || inits.length !== 36) throw new Reject("5T# needs exactly 36 initial dots");
  if (!Array.isArray(moves) || moves.length < 1 || moves.length > 400) throw new Reject("Bad move list");
  const dots = new Set(), edges = new Set();
  for (const p of inits) {
    if (!Array.isArray(p) || p.length !== 2 || !isInt(p[0]) || !isInt(p[1]) || !inBounds(p[0], p[1])) throw new Reject("Bad initial dot");
    const k = p[0] + "," + p[1];
    if (dots.has(k)) throw new Reject("Duplicate initial dot");
    dots.add(k);
  }
  for (let i = 0; i < moves.length; i++) {
    const m = moves[i];
    if (!Array.isArray(m) || m.length !== 5) throw new Reject(`Bad move ${i + 1}`);
    const [px, py, sx, sy, dir] = m;
    const vec = typeof dir === "string" ? DIRS[dir] : null;
    if (!vec || !isInt(px) || !isInt(py) || !isInt(sx) || !isInt(sy)) throw new Reject(`Bad move ${i + 1}`);
    if (!inBounds(px, py) || dots.has(px + "," + py)) throw new Reject(`Illegal dot at move ${i + 1}`);
    const [dx, dy] = vec;
    let onSeg = false, have = 0;
    for (let k = 0; k < 5; k++) {
      const qx = sx + k * dx, qy = sy + k * dy;
      if (!inBounds(qx, qy)) throw new Reject(`Move ${i + 1} leaves the board`);
      if (qx === px && qy === py) onSeg = true;
      else if (dots.has(qx + "," + qy)) have++;
    }
    if (!onSeg || have !== 4) throw new Reject(`Illegal line at move ${i + 1}`);
    for (let k = 0; k < 4; k++) {
      const e = (sx + k * dx) + "," + (sy + k * dy) + "," + dir;
      if (edges.has(e)) throw new Reject(`Overlapping line at move ${i + 1}`);
      edges.add(e);
    }
    dots.add(px + "," + py);
  }
}

async function sha256Hex(text) {
  const buf = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(text));
  return [...new Uint8Array(buf)].map(b => b.toString(16).padStart(2, "0")).join("");
}

function newId() {
  const bytes = crypto.getRandomValues(new Uint8Array(12));
  return [...bytes].map(b => (b % 36).toString(36)).join("");
}

function cleanName(v) {
  if (typeof v !== "string") return "";
  return v.normalize("NFC").replace(/[\u0000-\u001f\u007f-\u009f\u200b-\u200f\u2028-\u202e]/g, "").trim().slice(0, 32);
}

function decodeCard(b64) {
  if (typeof b64 !== "string" || !b64 || b64.length > MAX_CARD * 1.4) return null;
  let bin;
  try { bin = atob(b64); } catch { return null; }
  if (bin.length < 64 || bin.length > MAX_CARD) return null;
  const u8 = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) u8[i] = bin.charCodeAt(i);
  const sig = [0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A];
  if (!sig.every((b, i) => u8[i] === b)) return null;
  const dv = new DataView(u8.buffer);
  if (dv.getUint32(16) !== CARD_W || dv.getUint32(20) !== CARD_H) return null;
  return u8;
}

const esc = (s) => String(s).replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));

function corsHeaders(request) {
  const origin = request.headers.get("Origin") || "";
  // The live page is same-origin. Only a local copy under development needs this.
  if (/^http:\/\/(localhost|127\.0\.0\.1)(:\d+)?$/.test(origin)) {
    return { "Access-Control-Allow-Origin": origin, "Access-Control-Allow-Methods": "GET, POST, OPTIONS", "Access-Control-Allow-Headers": "Content-Type", "Vary": "Origin" };
  }
  return {};
}

function json(request, body, status = 200, extra = {}) {
  return new Response(JSON.stringify(body), {
    status,
    headers: { "Content-Type": "application/json; charset=utf-8", "Cache-Control": "no-store", ...corsHeaders(request), ...extra }
  });
}

async function rankOf(env, score, ts) {
  const row = await env.DB.prepare("SELECT COUNT(*) AS n FROM scores WHERE score > ?1 OR (score = ?1 AND ts < ?2)").bind(score, ts).first();
  return 1 + (row ? row.n : 0) + OFFICIAL.filter(s => s >= score).length;
}

async function listScores(request, env) {
  const { results } = await env.DB.prepare(
    "SELECT id, name, flag, score, time_str AS timeStr, ts FROM scores ORDER BY score DESC, ts ASC LIMIT 500"
  ).all();
  return json(request, { scores: results });
}

async function getScore(request, env, id) {
  const row = await env.DB.prepare(
    "SELECT id, name, flag, score, time_str AS timeStr, ts, inits, moves FROM scores WHERE id = ?1"
  ).bind(id).first();
  if (!row) return json(request, { error: "Not found" }, 404);
  return json(request, { ...row, inits: JSON.parse(row.inits), moves: JSON.parse(row.moves), rank: await rankOf(env, row.score, row.ts) });
}

async function submitScore(request, env) {
  if (Number(request.headers.get("Content-Length") || 0) > MAX_BODY) return json(request, { error: "Too large" }, 413);
  const text = await request.text();
  if (text.length > MAX_BODY) return json(request, { error: "Too large" }, 413);
  let body;
  try { body = JSON.parse(text); } catch { return json(request, { error: "Bad JSON" }, 400); }

  const name = cleanName(body.name);
  if (!name) return json(request, { error: "Name required" }, 400);
  const flag = typeof body.flag === "string" && /^([a-z]{2}|other)$/.test(body.flag) ? body.flag : "other";
  const timeStr = typeof body.timeStr === "string" && /^\d{1,4}:\d{2}(:\d{2})?$/.test(body.timeStr) ? body.timeStr : "0:00";
  try {
    checkGame(body.inits, body.moves);
  } catch (err) {
    if (err instanceof Reject) return json(request, { error: err.message }, 422);
    throw err;
  }

  const initsJson = JSON.stringify(body.inits);
  const movesJson = JSON.stringify(body.moves);
  const gameHash = await sha256Hex(initsJson + "|" + movesJson);

  // Sending the same game under the same name again returns the first entry
  const dup = await env.DB.prepare("SELECT id, score, ts FROM scores WHERE name = ?1 AND game_hash = ?2").bind(name, gameHash).first();
  if (dup) return json(request, { id: dup.id, rank: await rankOf(env, dup.score, dup.ts), duplicate: true });

  const now = Date.now();
  const ip = request.headers.get("CF-Connecting-IP") || "local";
  const ipKey = (await sha256Hex("morpion|" + ip)).slice(0, 20);
  const recent = await env.DB.prepare("SELECT COUNT(*) AS n FROM scores WHERE ip_key = ?1 AND ts > ?2").bind(ipKey, now - 3600_000).first();
  if (recent && recent.n >= PER_HOUR) return json(request, { error: "Too many submissions, try again later" }, 429);

  const id = newId();
  const card = decodeCard(body.card);
  await env.DB.prepare(
    "INSERT INTO scores (id, name, flag, score, time_str, ts, game_hash, inits, moves, ip_key, card) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11)"
  ).bind(id, name, flag, body.moves.length, timeStr, now, gameHash, initsJson, movesJson, ipKey, card ? card.buffer : null).run();
  return json(request, { id, rank: await rankOf(env, body.moves.length, now) }, 201);
}

async function getCard(request, env, id) {
  const row = await env.DB.prepare("SELECT card FROM scores WHERE id = ?1").bind(id).first();
  if (!row || !row.card) return new Response("Not found", { status: 404 });
  const bytes = row.card instanceof ArrayBuffer ? new Uint8Array(row.card) : new Uint8Array(row.card);
  return new Response(bytes, { headers: { "Content-Type": "image/png", "Cache-Control": "public, max-age=31536000, immutable" } });
}

async function sharePage(env, id) {
  const row = await env.DB.prepare("SELECT name, score, ts, card IS NOT NULL AS hasCard FROM scores WHERE id = ?1").bind(id).first();
  const play = `${SITE}/morpion/`;
  if (!row) return Response.redirect(play, 302);
  const rank = await rankOf(env, row.score, row.ts);
  const title = `${row.name} scored ${row.score} in Morpion Solitaire 5T#`;
  const desc = `Rank #${rank} on the leaderboard. Watch the replay, then try to beat it.`;
  const url = `${SITE}/morpion/s/${id}`;
  const img = `${SITE}/morpion/api/card/${id}.png`;
  const target = `${play}?s=${id}`;
  const image = row.hasCard ? `
<meta property="og:image" content="${img}">
<meta property="og:image:type" content="image/png">
<meta property="og:image:width" content="${CARD_W}">
<meta property="og:image:height" content="${CARD_H}">
<meta property="og:image:alt" content="${esc(title)}">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:image" content="${img}">` : `
<meta property="og:image" content="${SMILEY}">
<meta property="og:image:type" content="image/png">
<meta property="og:image:width" content="512">
<meta property="og:image:height" content="512">
<meta property="og:image:alt" content="Smiley face icon">
<meta name="twitter:card" content="summary">
<meta name="twitter:image" content="${SMILEY}">`;
  const html = `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(title)}</title>
<meta name="description" content="${esc(desc)}">
<link rel="canonical" href="${url}">
<meta property="og:type" content="website">
<meta property="og:site_name" content="Morpion Solitaire 5T#">
<meta property="og:url" content="${url}">
<meta property="og:title" content="${esc(title)}">
<meta property="og:description" content="${esc(desc)}">
<meta name="twitter:title" content="${esc(title)}">
<meta name="twitter:description" content="${esc(desc)}">${image}
<meta http-equiv="refresh" content="0; url=${target}">
<style>body{background:#050608;color:#F4F6FA;font-family:Georgia,serif;text-align:center;padding:48px 16px}a{color:#3DD794}img{max-width:100%;height:auto;margin-top:24px}</style>
</head>
<body>
<p>${esc(title)}</p>
<p><a href="${target}">Watch the replay</a></p>
${row.hasCard ? `<img src="${img}" width="${CARD_W}" height="${CARD_H}" alt="${esc(title)}">` : ""}
<script>location.replace(${JSON.stringify(target)});</script>
</body>
</html>`;
  return new Response(html, { headers: { "Content-Type": "text/html; charset=utf-8", "Cache-Control": "public, max-age=300" } });
}

export default {
  async fetch(request, env) {
    const { pathname } = new URL(request.url);
    try {
      if (request.method === "OPTIONS") return new Response(null, { status: 204, headers: corsHeaders(request) });
      let m;
      if (pathname === "/morpion/api/scores") {
        if (request.method === "GET") return await listScores(request, env);
        if (request.method === "POST") return await submitScore(request, env);
        return json(request, { error: "Method not allowed" }, 405);
      }
      if (request.method !== "GET" && request.method !== "HEAD") return json(request, { error: "Method not allowed" }, 405);
      if ((m = pathname.match(/^\/morpion\/api\/scores\/([a-z0-9]+)$/)) && ID_RE.test(m[1])) return await getScore(request, env, m[1]);
      if ((m = pathname.match(/^\/morpion\/api\/card\/([a-z0-9]+)\.png$/)) && ID_RE.test(m[1])) return await getCard(request, env, m[1]);
      if ((m = pathname.match(/^\/morpion\/s\/([a-z0-9]+)\/?$/)) && ID_RE.test(m[1])) return await sharePage(env, m[1]);
      if (pathname.startsWith("/morpion/s/")) return Response.redirect(`${SITE}/morpion/`, 302);
      return json(request, { error: "Not found" }, 404);
    } catch (err) {
      console.error(err && err.stack || err);
      return json(request, { error: "Server error" }, 500);
    }
  }
};
