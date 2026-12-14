// Candidate-certificate generator for package E.
// Reimplements, in exact integer arithmetic, the integer part of
//   research/dhl37/target168_gateaudit_high_closed.py
// together with its inputs
//   research/dhl37/target168_rough_chamber.py   (simplex/split/ranks/trians/chambers/leaves)
//   research/dhl37/target168_wide_classes.py   (data/check)
//   research/dhl37/target168_rough_high.py      (ROWS, pieces)
// The duals are read from results/target168_gateaudit_high_closed_duals.json and
// are only candidate data: every produced statement is re-checked by the Lean kernel.

const U = 1000000n;

const ROWS = [
 [530000, 420450, 128800, 355600, 414, -46, -470, -418, 1576, -4, -4222, 0, 0],
 [530350, 421840, 128000, 356500, 425, -42, -424, -424, 1528, -19, -4080, 0, 0],
 [530700, 423260, 127000, 357740, 430, -36, -374, -424, 1478, -34, -3931, 0, 0],
 [531000, 424480, 126000, 359000, 431, -28, -327, -419, 1429, -44, -3798, 0, 0],
 [531500, 426650, 125000, 360600, 426, -5, -253, -396, 1334, -60, -3535, 0, 0],
 [532000, 428660, 123950, 362400, 419, 50, -205, -352, 1213, -55, -3204, 0, 0],
 [532500, 430570, 122700, 364000, 412, 141, -187, -286, 1060, -21, -2829, -2558, 0],
 [533000, 432580, 121100, 366000, 408, 298, -200, -173, 811, 30, -2150, -1769, 0],
 [534000, 436620, 118400, 369500, 430, 522, -256, -18, 427, 114, -1160, -678, 0],
 [535000, 440620, 115740, 373000, 370, 434, 0, 0, 0, 214, -464, 394, 0],
 [536000, 444600, 113000, 376800, 384, 423, 0, 0, 0, 179, -405, 464, 0],
 [537000, 448580, 110200, 380000, 398, 419, 0, 0, 0, 145, -367, 548, -1415]
].map(r => r.map(BigInt));

// ---------- small integer helpers ----------
function gcd(a, b) {
  a = a < 0n ? -a : a; b = b < 0n ? -b : b;
  while (b !== 0n) { const t = a % b; a = b; b = t; }
  return a;
}
function gcdAll(xs) { let g = 0n; for (const v of xs) g = gcd(g, v); return g; }
function lcm(a, b) { return (a === 0n || b === 0n) ? 0n : (a / gcd(a, b)) * b; }
function lcmAll(xs) { let l = 1n; for (const v of xs) l = lcm(l, v); return l; }
function norm(x) { const g = gcdAll(x); return g === 0n ? x.slice() : x.map(v => v / g); }
function primitive(x) { return norm(x); }
function dot(x, y) { let s = 0n; for (let i = 0; i < x.length; i++) s += x[i] * y[i]; return s; }
function popcount(m) { let c = 0; let v = m; while (v > 0n) { c += Number(v & 1n); v >>= 1n; } return c; }
function bitsOf(m) { const out = []; let i = 0; while ((m >> BigInt(i)) > 0n) { if ((m >> BigInt(i)) & 1n) out.push(i); i++; } return out; }
function cmpBig(a, b) { return a < b ? -1 : (a > b ? 1 : 0); }

// ---------- rationals (only for the wide-classes witness check) ----------
function frac(s) {
  const parts = String(s).split('/');
  let n = BigInt(parts[0]); let d = parts.length > 1 ? BigInt(parts[1]) : 1n;
  if (d < 0n) { n = -n; d = -d; }
  const g = gcd(n, d);
  return { n: n / g, d: d / g };
}
function fNorm(f) { const g = gcd(f.n, f.d); return { n: f.n / g, d: f.d / g }; }
function fAdd(a, b) { return fNorm({ n: a.n * b.d + b.n * a.d, d: a.d * b.d }); }
function fSub(a, b) { return fNorm({ n: a.n * b.d - b.n * a.d, d: a.d * b.d }); }
function fMul(a, b) { return fNorm({ n: a.n * b.n, d: a.d * b.d }); }
function fGE(a, b) { return a.n * b.d >= b.n * a.d; }
function fLE(a, b) { return a.n * b.d <= b.n * a.d; }
function fEq(a, b) { return a.n * b.d === b.n * a.d; }

// ---------- target168_wide_classes ----------
function dataDown(k) {
  const full = (1 << k) - 1;
  const tails = [];
  for (let m = 0; m <= full; m++) {
    const t = [];
    for (let i = 0; i < k; i++) t.push(popcount(BigInt(m >> i)));
    tails.push(t);
  }
  const le = (z, y) => { const tz = tails[z], ty = tails[y]; for (let i = 0; i < k; i++) if (tz[i] > ty[i]) return false; return true; };
  const down = [];
  const downBits = [];
  for (let y = 0; y <= full; y++) {
    const s = new Set(); let bits = 0n;
    for (let z = 0; z <= full; z++) if (le(z, y)) { s.add(z); bits |= (1n << BigInt(z)); }
    down.push(s); downBits.push(bits);
  }
  return { full, down, downBits };
}
function wideRows(k, C) {
  const out = [];
  for (let i = 0; i < k - 1; i++) {
    const r = []; for (let j = 0; j < k; j++) r.push(BigInt((j === i ? 1 : 0) - (j === i + 1 ? 1 : 0)));
    r.push(0n); out.push([r, 0n]);
  }
  const r2 = [-1n]; for (let j = 0; j < k - 1; j++) r2.push(0n); r2.push(-2n); out.push([r2, -1n]);
  for (const s of C) {
    const r = []; for (let j = 0; j < k; j++) r.push(BigInt((s >> j) & 1)); r.push(-1n); out.push([r, 0n]);
  }
  return out;
}
function wideCheck(k, C, x, dual, y) {
  const m = wideRows(k, C);
  let s = { n: 0n, d: 1n };
  for (let i = 0; i < k; i++) s = fAdd(s, x[i]);
  if (!fEq(s, { n: 1n, d: 1n })) throw new Error('wide check: sum');
  for (const [r, b] of m) {
    let acc = { n: 0n, d: 1n };
    for (let j = 0; j < k + 1; j++) acc = fAdd(acc, fMul({ n: r[j], d: 1n }, x[j]));
    if (!fLE(acc, { n: b, d: 1n })) throw new Error('wide check: row');
  }
  for (const key of Object.keys(dual)) if (!fGE(dual[key], { n: 0n, d: 1n })) throw new Error('wide check: dual sign');
  for (let j = 0; j < k + 1; j++) {
    let acc = { n: 0n, d: 1n };
    for (const key of Object.keys(dual)) acc = fAdd(acc, fMul(dual[key], { n: m[Number(key)][0][j], d: 1n }));
    if (!fEq(acc, j < k ? y : { n: -1n, d: 1n })) throw new Error('wide check: dual combination');
  }
  let acc2 = { n: 0n, d: 1n };
  for (const key of Object.keys(dual)) acc2 = fAdd(acc2, fMul(dual[key], { n: m[Number(key)][1], d: 1n }));
  if (!fEq(fSub(y, acc2), x[k])) throw new Error('wide check: slack');
  return true;
}

// ---------- target168_rough_chamber ----------
function leaves(k, tree, skipCheck) {
  const { full, down, downBits } = dataDown(k);
  const out = [];
  function replay(node, smallBits, chosen) {
    const x = node.w.map(frac);
    if (!skipCheck) {
      const dual = {};
      for (const key of Object.keys(node.u)) dual[key] = frac(node.u[key]);
      wideCheck(k, chosen, x, dual, frac(node.y));
    }
    if (fGE(x[x.length - 1], { n: 9n, d: 20n })) return;
    if (popcount(smallBits) === (1 << (k - 1))) {
      const sorted = [];
      for (let i = 0; i <= full; i++) if ((smallBits >> BigInt(i)) & 1n) sorted.push(i);
      const maximal = sorted.filter(s => sorted.every(q => q === s || !down[q].has(s)));
      out.push([x[x.length - 1], sorted, maximal]);
      return;
    }
    const z = node.branch;
    for (let i = 0; i < 2; i++) {
      const r = i === 0 ? z : (z ^ full);
      replay(node.next[i], smallBits | downBits[r], chosen.concat([r]));
    }
  }
  const s0 = downBits[1 << (k - 1)];
  replay(tree, s0, [1 << (k - 1)]);
  return out;
}
function facesOf(masks) {
  const res = new Map();
  for (let i = 0; i < masks.length; i++) {
    for (const j of bitsOf(masks[i])) res.set(j, (res.get(j) || 0n) | (1n << BigInt(i)));
  }
  return res;
}
function simplex(k, lam) {
  const full = (1 << k) - 1;
  const v = [];
  for (let i = 0; i < k; i++) {
    const x = [];
    for (let j = 0; j < k; j++) x.push(j < i ? lam * BigInt(k - i) : U - lam * BigInt(i));
    v.push([norm(x), BigInt(full ^ (1 << i))]);
  }
  return v;
}
function split(v, bitsel, a) {
  if (v.length === 0) return [[], []];
  const h = v.map(([x]) => {
    let s = 0n; for (const t of x) s += t;
    let sel = 0n; for (const j of bitsOf(bitsel)) sel += x[j];
    return a * s - U * sel;
  });
  let minH = h[0], maxH = h[0];
  for (const t of h) { if (t < minH) minH = t; if (t > maxH) maxH = t; }
  if (minH >= 0n) return [v, []];
  if (maxH <= 0n) return [[], v];
  const ft = facesOf(v.map(([x, m]) => m));
  let maxKey = 0; for (const key of ft.keys()) if (key > maxKey) maxKey = key;
  const nextbit = 1n << BigInt(maxKey + 1);
  const lower = [], upper = [];
  for (let i = 0; i < v.length; i++) {
    const [x, m] = v[i];
    if (h[i] === 0n) { lower.push([x, m | nextbit]); upper.push([x, m | nextbit]); }
    else if (h[i] > 0n) lower.push([x, m]);
    else upper.push([x, m]);
  }
  for (let i = 0; i < v.length; i++) {
    if (h[i] <= 0n) continue;
    const [x, m] = v[i];
    for (let j = 0; j < v.length; j++) {
      if (h[j] >= 0n) continue;
      const [y, n] = v[j];
      const mask = m & n;
      if (popcount(mask) < x.length - 2) continue;
      let line = (1n << BigInt(v.length)) - 1n;
      for (const l of bitsOf(mask)) line &= (ft.has(l) ? ft.get(l) : 0n);
      if (popcount(line) !== 2) continue;
      const w = norm(x.map((xa, idx) => h[i] * y[idx] - h[j] * xa));
      lower.push([w, mask | nextbit]); upper.push([w, mask | nextbit]);
    }
  }
  return [lower, upper];
}
function trians(v, k) {
  const fm = facesOf(v.map(([x, m]) => m));
  const ftSet = new Set(); for (const val of fm.values()) ftSet.add(val);
  const ft = [...ftSet].sort(cmpBig);
  const memo = new Map();
  function step(F, r) {
    const key = F.toString() + '/' + r;
    if (memo.has(key)) return memo.get(key);
    let res;
    if (popcount(F) === r) res = [bitsOf(F)];
    else {
      const faces1 = new Set();
      for (const m of ft) { const mm = m & F; if (mm !== F && popcount(mm) >= r - 1) faces1.add(mm); }
      const all = [...faces1];
      const fs = all.filter(m => !all.some(b => m !== b && (m & b) === m));
      let best = -1, bestCount = -1;
      for (const j of bitsOf(F)) {
        let c = 0; for (const m of fs) if ((m >> BigInt(j)) & 1n) c++;
        if (c > bestCount) { bestCount = c; best = j; }
      }
      res = [];
      for (const g of [...fs].sort(cmpBig)) {
        if ((g >> BigInt(best)) & 1n) continue;
        for (const tail of step(g, r - 1)) res.push([best, ...tail]);
      }
    }
    memo.set(key, res);
    return res;
  }
  const out = [];
  for (const ids of step((1n << BigInt(v.length)) - 1n, k)) out.push(ids.map(i => v[i][0]));
  return out;
}
function ranks(v, labels, k) {
  const out = [];
  function go(poly, j, count) {
    if (poly.length === 0) return;
    if (j === labels.length) { out.push([poly, count.slice()]); return; }
    let p = poly;
    for (let i = 0; i < k; i++) {
      if (p.length === 0) return;
      const [lower, higher] = split(p, 1n << BigInt(i), labels[j]);
      if (higher.length > 0) go(higher, j + 1, count.concat([i]));
      p = lower;
    }
    if (p.length > 0) go(p, j + 1, count.concat([k]));
  }
  go(v, 0, []);
  return out;
}
function chambers(k, a, labels, leavesK) {
  const out = [];
  const lam = U - 2n * a;
  if (BigInt(k) * lam >= U) return out;
  for (let index = 0; index < leavesK.length; index++) {
    const [amin, small, maximal] = leavesK[index];
    if (fGE(amin, { n: a, d: U })) continue;
    let poly = simplex(k, lam);
    for (const s of maximal) {
      poly = split(poly, BigInt(s), a)[0];
      if (poly.length === 0) break;
    }
    if (poly.length > 0) {
      for (const [t, c] of ranks(poly, labels, k)) out.push({ index, small, c, poly: t });
    }
  }
  return out;
}

// ---------- target168_gateaudit_high / high_closed ----------
function lt(k, mask, a) {
  const out = [];
  for (let j = 0; j < k; j++) out.push(a - U * BigInt((mask >> j) & 1));
  return out;
}
function neg(x) { return x.map(v => -v); }
function baseH(k, l) {
  const H = [neg(lt(k, 1, l))];
  for (let i = 0; i < k - 1; i++) {
    const row = [];
    for (let j = 0; j < k; j++) row.push(BigInt((j === i + 1 ? 1 : 0) - (j === i ? 1 : 0)));
    H.push(row);
  }
  return H;
}
function maskRoot(k, a, maximal) {
  return baseH(k, U - 2n * a).concat(maximal.map(m => lt(k, m, a)));
}
function extendH(H, k, t, j) {
  const out = H.slice();
  if (j) out.push(lt(k, 1 << (j - 1), t));
  if (j < k) out.push(neg(lt(k, 1 << j, t)));
  return out;
}
function signedDet(matrix) {
  const n = matrix.length;
  if (n === 0) return 1n;
  const cur = matrix.map(r => r.slice());
  let sign = 1n, divisor = 1n;
  for (let k = 0; k < n - 1; k++) {
    let p = null;
    for (let j = k; j < n; j++) if (cur[j][k] !== 0n) { p = j; break; }
    if (p === null) return 0n;
    if (p !== k) { const tmp = cur[k]; cur[k] = cur[p]; cur[p] = tmp; sign = -sign; }
    const a = cur[k][k];
    for (let j = k + 1; j < n; j++) {
      for (let r = k + 1; r < n; r++) {
        const v = cur[j][r] * a - cur[j][k] * cur[k][r];
        if (((v % divisor) + divisor) % divisor !== 0n) throw new Error('signed_det: inexact');
        cur[j][r] = v / divisor;
      }
    }
    divisor = a;
  }
  return sign * cur[n - 1][n - 1];
}
function facetCoordinates(simplexV) {
  const d = lcmAll(simplexV.map(v => v.reduce((p, q) => p + q, 0n)));
  const Z = simplexV.map(v => { const s = v.reduce((p, q) => p + q, 0n); return v.map(x => x * d / s); });
  for (const z of Z) if (z.reduce((p, q) => p + q, 0n) !== d) throw new Error('facet: row sum');
  const n = Z.length;
  const det = signedDet(Z);
  if (det === 0n) throw new Error('facet: singular');
  const D = det < 0n ? -det : det;
  const sgn = det > 0n ? 1n : -1n;
  const cofactor = (i, j) => {
    const M = [];
    for (let r = 0; r < n; r++) { if (r === i) continue; const row = []; for (let c = 0; c < n; c++) { if (c === j) continue; row.push(Z[r][c]); } M.push(row); }
    const s = signedDet(M);
    return ((i + j) % 2 === 0) ? s : -s;
  };
  const L = [];
  for (let i = 0; i < n; i++) { const row = []; for (let j = 0; j < n; j++) row.push(sgn * d * cofactor(i, j)); L.push(row); }
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (dot(L[i], Z[j]) !== d * D * (i === j ? 1n : 0n)) throw new Error('facet: identity 1');
      let s = 0n; for (let r = 0; r < n; r++) s += L[r][i] * Z[r][j];
      if (s !== d * D * (i === j ? 1n : 0n)) throw new Error('facet: identity 2');
    }
  }
  return { d, e: D, Z, L };
}
function checkDual(H, pairs) {
  if (!pairs || pairs.length === 0) throw new Error('dual: empty');
  for (const [i, w] of pairs) {
    if (!(i >= 0 && i < H.length)) throw new Error('dual: row index');
    if (BigInt(w) <= 0n) throw new Error('dual: nonpositive multiplier');
  }
  for (let j = 0; j < H[0].length; j++) {
    let s = 0n;
    for (const [i, w] of pairs) s += H[i][j] * BigInt(w);
    if (s > 0n) throw new Error('dual: positive coordinate');
  }
}
function boundaryData(H, cells) {
  const k = H[0].length;
  if (cells.length === 0) throw new Error('boundary: no cells');
  const coords = cells.map(c => facetCoordinates(c));
  const faces = cells.map(() => new Array(k).fill(null));
  const interior = new Map();
  let outside = 0;
  for (let s = 0; s < cells.length; s++) {
    const simplexV = cells[s];
    if (simplexV.length !== k) throw new Error('boundary: shape');
    if (signedDet(simplexV) === 0n) throw new Error('boundary: singular simplex');
    for (const v of simplexV) {
      for (const x of v) if (x <= 0n) throw new Error('boundary: nonpositive vertex');
      for (const g of H) if (dot(v, g) < 0n) throw new Error('boundary: vertex outside room');
    }
    const L = coords[s].L;
    for (let i = 0; i < k; i++) {
      const edge = simplexV.slice(0, i).concat(simplexV.slice(i + 1)).slice().sort((a, b) => {
        for (let t = 0; t < k; t++) { if (a[t] !== b[t]) return a[t] < b[t] ? -1 : 1; }
        return 0;
      });
      const edgeKey = JSON.stringify(edge.map(v => v.map(String)));
      let wallRow = -1;
      for (let q = 0; q < H.length; q++) {
        if (edge.every(v => dot(H[q], v) === 0n)) { wallRow = q; break; }
      }
      if (wallRow >= 0) { outside++; faces[s][i] = { isWall: true, q: wallRow }; continue; }
      const extra = simplexV[i];
      const sgn = signedDet(edge.concat([extra]));
      if (!interior.has(edgeKey)) interior.set(edgeKey, []);
      interior.get(edgeKey).push({ s, i, extra, L: L[i], sgn });
    }
  }
  let pairs = 0;
  for (const [, ds] of interior) {
    if (ds.length !== 2) throw new Error('boundary: face multiplicity ' + ds.length);
    if (ds[0].sgn * ds[1].sgn >= 0n) throw new Error('boundary: same orientation');
    pairs++;
    for (let t = 0; t < 2; t++) {
      const A = ds[t], B = ds[1 - t];
      if (dot(A.extra, B.L) >= 0n) throw new Error('boundary: dual sign');
      // vertex matching by primitive integer representatives
      const m1 = new Array(k).fill(0), m2 = new Array(k).fill(0);
      for (let r = 0; r < k; r++) {
        if (r === A.i) continue;
        let found = -1;
        for (let s2 = 0; s2 < k; s2++) {
          if (s2 === B.i) continue;
          const va = cells[A.s][r], vb = cells[B.s][s2];
          if (va.length === vb.length && va.every((x, idx) => x === vb[idx])) { found = s2; break; }
        }
        if (found < 0) throw new Error('boundary: no matching vertex');
        m1[r] = found;
      }
      for (let s2 = 0; s2 < k; s2++) {
        if (s2 === B.i) continue;
        let found = -1;
        for (let r = 0; r < k; r++) {
          if (r === A.i) continue;
          const va = cells[A.s][r], vb = cells[B.s][s2];
          if (va.length === vb.length && va.every((x, idx) => x === vb[idx])) { found = r; break; }
        }
        if (found < 0) throw new Error('boundary: no matching vertex (2)');
        m2[s2] = found;
      }
      faces[A.s][A.i] = { isWall: false, b: B.s, j: B.i, m1, m2 };
    }
  }
  if (outside + 2 * interior.size !== k * cells.length) throw new Error('boundary: face count');
  return { outside, pairs, coords, faces };
}

// ---------- one (row, N) branch ----------
function branch(rowIndex, k, wideTree, duals, parentsIn, skipCheck) {
  const row = ROWS[rowIndex];
  const T = row[0], a = row[1], u = row[2], I = row[3], r = row[8];
  const lam = U - 2n * a;
  const labels = [U - a - I - 20n, 208000n];
  if (r !== 0n) labels.push(lam + u);
  // parentsIn is only a cache of leaves(k, wideTree), which does not depend on the row.
  const parents = parentsIn || leaves(k, wideTree, skipCheck);
  const buckets = new Map();
  for (const ch of chambers(k, a, labels, parents)) {
    if (ch.small.join(',') !== parents[ch.index][1].join(',')) throw new Error('bucket: small set');
    for (const sl of trians(ch.poly, k)) {
      const key = ch.index + '|' + ch.c.join(',');
      if (!buckets.has(key)) buckets.set(key, { idx: ch.index, c: ch.c, cells: [] });
      buckets.get(key).cells.push(sl.map(v => primitive(v)));
    }
  }
  const out = { T: T.toString(), row: rowIndex + 6, N: k, labels: labels.map(String), nodes: [], tally: { used: 0, wall: 0, pairs: 0, rejected: 0, simplices: 0 } };
  // prefix index of the buckets: hit(idx, q) <=> some bucket has this idx and c[:len(q)] = q
  const prefixes = new Set();
  for (const b of buckets.values()) {
    for (let L = 0; L <= b.c.length; L++) prefixes.add(b.idx + '|' + b.c.slice(0, L).join(','));
  }
  const seen = new Set();
  function extendAll(idx, q, H) {
    const name = [T.toString(), k, idx].concat(q.map(String)).join('.');
    const hit = prefixes.has(idx + '|' + q.join(','));
    if (!hit) {
      if (seen.has(name)) throw new Error('duplicate rejected name');
      seen.add(name);
      const dual = duals[name];
      if (dual === undefined) throw new Error('missing dual for ' + name);
      checkDual(H, dual);
      out.tally.rejected++;
      out.nodes.push({ kind: 'rejected', name, idx, q: q.slice(), H: H.map(r2 => r2.map(String)), dual });
      return;
    }
    if (q.length === labels.length) {
      const b = buckets.get(idx + '|' + q.join(','));
      if (b === undefined) throw new Error('bucket lookup');
      const bd = boundaryData(H, b.cells);
      out.tally.used++; out.tally.wall += bd.outside; out.tally.pairs += bd.pairs; out.tally.simplices += b.cells.length;
      out.nodes.push({
        kind: 'chamber', name, idx, q: q.slice(), H: H.map(r2 => r2.map(String)),
        cells: b.cells.map((c, s) => ({
          d: bd.coords[s].d.toString(), e: bd.coords[s].e.toString(),
          Z: bd.coords[s].Z.map(r2 => r2.map(String)), L: bd.coords[s].L.map(r2 => r2.map(String)),
          faces: bd.faces[s]
        }))
      });
      return;
    }
    for (let j = 0; j <= k; j++) extendAll(idx, q.concat([j]), extendH(H, k, labels[q.length], j));
  }
  for (let idx = 0; idx < parents.length; idx++) extendAll(idx, [], maskRoot(k, a, parents[idx][2]));
  if (out.tally.used !== buckets.size) throw new Error('bucket count');
  return out;
}
return { ROWS, branch, leaves, dataDown };
