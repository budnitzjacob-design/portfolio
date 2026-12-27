/* Statcheck Browser Engine & GitHub Private-Repo Backend
 * 100% client-side, zero-server statistical calculators, JATS PMC XML renderer,
 * and private GitHub repository database adapter for jacobbudnitz.com/statcheck.
 */
(function (global) {
  "use strict";

  const MODULE_CATALOG = [
    ["count_pct", "Count / %"],
    ["statcheck", "Statcheck"],
    ["ratio_ci", "Ratio / CI"],
    ["granularity", "GRIM / GRIMMER"],
    ["variance_homogeneity", "SD Homogeneity"],
    ["fingerprint", "Cloned Table"],
    ["carlisle_barnett", "Table 1 Disp."],
  ];
  const MODULE_LABELS = Object.fromEntries(MODULE_CATALOG);
  const DEFAULT_USERS_SPEC = [
    { username: "reviewer1", role: "reviewer1", display_name: "Reviewer 1", default_pin: "rev1" },
    { username: "reviewer2", role: "reviewer2", display_name: "Reviewer 2", default_pin: "rev2" },
    { username: "reviewer3", role: "reviewer3", display_name: "Reviewer 3", default_pin: "rev3" },
    { username: "supervisor", role: "supervisor", display_name: "Supervisor", default_pin: "super" },
    { username: "admin", role: "admin", display_name: "Administrator", default_pin: "admin" },
  ];
  const BLIND_ROLES = new Set(["reviewer1", "reviewer2", "reviewer3"]);

  /* ======================================================================
   * 1. Exact Mathematical & Statistical Distributions (Pure JS)
   * ====================================================================== */
  function toFloat(v, def = null) {
    if (v === null || v === undefined || v === "") return def;
    const s = String(v).trim().replace(/−/g, "-").replace(/,/g, "");
    if (!s) return def;
    const n = Number(s);
    return Number.isFinite(n) ? n : def;
  }

  function toInt(v, def = null) {
    const f = toFloat(v, null);
    return f === null ? def : Math.round(f);
  }

  function roundTo(x, d) {
    const f = Math.pow(10, d);
    return Math.round((x + Number.EPSILON) * f) / f;
  }

  function fmtP(p) {
    if (p === null || p === undefined || Number.isNaN(p)) return "—";
    if (p === 0) return "< 1e-16";
    if (p < 0.0001) return p.toExponential(3);
    if (p < 0.01) return p.toFixed(5);
    return p.toFixed(4);
  }

  function fmtPShort(p) {
    const v = toFloat(p, null);
    if (v === null) return String(p ?? "");
    if (v < 0.0001) return v.toExponential(1);
    if (v < 0.01) return v.toFixed(4);
    return v.toFixed(3);
  }

  function decimalPlaces(s) {
    const str = String(s ?? "").trim().replace(/[−-]/g, "");
    if (!str) return 0;
    const low = str.toLowerCase();
    if (low.includes("e")) return 4;
    const dot = str.indexOf(".");
    if (dot === -1) return 0;
    const frac = str.slice(dot + 1).replace(/[^0-9]/g, "");
    return frac.length;
  }

  function roundingHalfWidth(s) {
    const d = decimalPlaces(s);
    return 0.5 * Math.pow(10, -d);
  }

  // Lanczos approximation for ln(Gamma(z))
  function logGamma(z) {
    const g = 7;
    const p = [
      0.99999999999980993,
      676.5203681218851,
      -1259.1392167224028,
      771.32342877765313,
      -176.61502916214059,
      12.507343278686905,
      -0.13857109526572012,
      9.9843695780195716e-6,
      1.5056327351493116e-7,
    ];
    if (z < 0.5) {
      return Math.log(Math.PI / Math.sin(Math.PI * z)) - logGamma(1 - z);
    }
    z -= 1;
    let x = p[0];
    for (let i = 1; i < g + 2; i++) x += p[i] / (z + i);
    const t = z + g + 0.5;
    return 0.5 * Math.log(2 * Math.PI) + (z + 0.5) * Math.log(t) - t + Math.log(x);
  }

  // Complementary error function erfc(x) (Abramowitz & Stegun / Chebyshev high-precision)
  function erfc(x) {
    const z = Math.abs(x);
    const t = 1 / (1 + 0.5 * z);
    const ans = t * Math.exp(
      -z * z - 1.26551223 + t * (
        1.00002368 + t * (
          0.37409196 + t * (
            0.09678418 + t * (
              -0.18628806 + t * (
                0.27886807 + t * (
                  -1.13520398 + t * (
                    1.48851587 + t * (
                      -0.82215223 + t * 0.17087277
                    )
                  )
                )
              )
            )
          )
        )
      )
    );
    return x >= 0 ? ans : 2 - ans;
  }

  function normCdf(z) {
    return 0.5 * erfc(-z / Math.SQRT2);
  }

  function normTwoSidedP(z) {
    return Math.max(0, Math.min(1, erfc(Math.abs(z) / Math.SQRT2)));
  }

  // Acklam's inverse standard normal CDF (accurate to ~1.15e-9)
  function normPpf(p) {
    if (p <= 0) return -8.5;
    if (p >= 1) return 8.5;
    const a = [-3.969683028665376e+01, 2.209460984245205e+02, -2.759285104469687e+02, 1.383577518672690e+02, -3.066479806614716e+01, 2.506628277459239e+00];
    const b = [-5.447609879822406e+01, 1.615858368580409e+02, -1.556989798598866e+02, 6.680131188771972e+01, -1.328068155288572e+01];
    const c = [-7.784894002430293e-03, -3.223964580411365e-01, -2.400758277161838e+00, -2.549732539343734e+00, 4.374664141464968e+00, 2.938163982698783e+00];
    const d = [7.784695709041462e-03, 3.224671290700398e-01, 2.445134137142996e+00, 3.754408661907416e+00];
    const pLow = 0.02425;
    const pHigh = 1 - pLow;
    let q, r;
    if (p < pLow) {
      q = Math.sqrt(-2 * Math.log(p));
      return (((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) /
        ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1);
    }
    if (p <= pHigh) {
      q = p - 0.5;
      r = q * q;
      return (((((a[0] * r + a[1]) * r + a[2]) * r + a[3]) * r + a[4]) * r + a[5]) * q /
        (((((b[0] * r + b[1]) * r + b[2]) * r + b[3]) * r + b[4]) * r + 1);
    }
    q = Math.sqrt(-2 * Math.log(1 - p));
    return -(((((c[0] * q + c[1]) * q + c[2]) * q + c[3]) * q + c[4]) * q + c[5]) /
      ((((d[0] * q + d[1]) * q + d[2]) * q + d[3]) * q + 1);
  }

  // Regularized incomplete beta I_x(a, b) via Lentz continued fraction
  function betacf(a, b, x) {
    const MAXIT = 300;
    const EPS = 3e-14;
    const FPMIN = 1e-300;
    const qab = a + b, qap = a + 1, qam = a - 1;
    let c = 1;
    let d = 1 - qab * x / qap;
    if (Math.abs(d) < FPMIN) d = FPMIN;
    d = 1 / d;
    let h = d;
    for (let m = 1; m <= MAXIT; m++) {
      const m2 = 2 * m;
      let aa = m * (b - m) * x / ((qam + m2) * (a + m2));
      d = 1 + aa * d;
      if (Math.abs(d) < FPMIN) d = FPMIN;
      c = 1 + aa / c;
      if (Math.abs(c) < FPMIN) c = FPMIN;
      d = 1 / d;
      h *= d * c;
      aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2));
      d = 1 + aa * d;
      if (Math.abs(d) < FPMIN) d = FPMIN;
      c = 1 + aa / c;
      if (Math.abs(c) < FPMIN) c = FPMIN;
      d = 1 / d;
      const del = d * c;
      h *= del;
      if (Math.abs(del - 1) < EPS) break;
    }
    return h;
  }

  function regIncompleteBeta(a, b, x) {
    if (x <= 0) return 0;
    if (x >= 1) return 1;
    const bt = Math.exp(logGamma(a + b) - logGamma(a) - logGamma(b) + a * Math.log(x) + b * Math.log(1 - x));
    if (x < (a + 1) / (a + b + 2)) {
      return bt * betacf(a, b, x) / a;
    }
    return 1 - bt * betacf(b, a, 1 - x) / b;
  }

  // Regularized upper incomplete gamma Q(a, x)
  function regGammaQ(a, x) {
    if (x <= 0) return 1;
    if (a <= 0) return 0;
    const gln = logGamma(a);
    if (x < a + 1) {
      let ap = a, sum = 1 / a, del = sum;
      for (let n = 1; n <= 300; n++) {
        ap += 1;
        del *= x / ap;
        sum += del;
        if (Math.abs(del) < Math.abs(sum) * 3e-14) break;
      }
      const P = sum * Math.exp(-x + a * Math.log(x) - gln);
      return Math.max(0, Math.min(1, 1 - P));
    }
    // Lentz continued fraction for Q(a, x)
    const FPMIN = 1e-300;
    let b = x + 1 - a;
    let c = 1 / FPMIN;
    let d = 1 / b;
    let h = d;
    for (let i = 1; i <= 300; i++) {
      const an = -i * (i - a);
      b += 2;
      d = an * d + b;
      if (Math.abs(d) < FPMIN) d = FPMIN;
      c = b + an / c;
      if (Math.abs(c) < FPMIN) c = FPMIN;
      d = 1 / d;
      const del = d * c;
      h *= del;
      if (Math.abs(del - 1) < 3e-14) break;
    }
    return Math.max(0, Math.min(1, Math.exp(-x + a * Math.log(x) - gln) * h));
  }

  function tTwoSidedP(tVal, df) {
    if (df <= 0) return 1;
    const x = df / (df + tVal * tVal);
    return Math.max(0, Math.min(1, regIncompleteBeta(df / 2, 0.5, x)));
  }

  function fCdf(fVal, df1, df2) {
    if (fVal <= 0) return 0;
    const x = (df1 * fVal) / (df1 * fVal + df2);
    return Math.max(0, Math.min(1, regIncompleteBeta(df1 / 2, df2 / 2, x)));
  }

  function fSf(fVal, df1, df2) {
    if (fVal <= 0) return 1;
    const x = df2 / (df2 + df1 * fVal);
    return Math.max(0, Math.min(1, regIncompleteBeta(df2 / 2, df1 / 2, x)));
  }

  function chi2Sf(x, df) {
    if (x <= 0) return 1;
    return regGammaQ(df / 2, x / 2);
  }

  function rTwoSidedP(r, df) {
    if (Math.abs(r) >= 1) return 0;
    const t = r * Math.sqrt(df / (1 - r * r));
    return tTwoSidedP(t, df);
  }

  function fisherCombine(pvals) {
    const clean = pvals.map(p => Math.max(1e-300, Math.min(1, p)));
    if (!clean.length) return [0, 1];
    let chi2 = 0;
    for (const p of clean) chi2 += -2 * Math.log(p);
    return [chi2, chi2Sf(chi2, 2 * clean.length)];
  }

  function stoufferCombine(pvals) {
    const clean = pvals.map(p => Math.max(1e-15, Math.min(1 - 1e-15, p)));
    if (!clean.length) return [0, 0.5, 0.5];
    let sumZ = 0;
    for (const p of clean) sumZ += normPpf(1 - p);
    const z = sumZ / Math.sqrt(clean.length);
    const pOver = 1 - normCdf(z);
    const pUnder = normCdf(z);
    return [z, pOver, pUnder];
  }

  function twoSampleTTest(m1, s1, n1, m2, s2, n2, equalVar = false) {
    if (s1 === 0 && s2 === 0) {
      return m1 === m2 ? [0, n1 + n2 - 2, 1] : [Infinity, n1 + n2 - 2, 0];
    }
    const v1 = s1 * s1, v2 = s2 * s2;
    let se, df;
    if (equalVar) {
      df = n1 + n2 - 2;
      const sp2 = ((n1 - 1) * v1 + (n2 - 1) * v2) / df;
      se = Math.sqrt(sp2 * (1 / n1 + 1 / n2));
    } else {
      const a = v1 / n1, b = v2 / n2;
      se = Math.sqrt(a + b);
      const denom = (a * a) / (n1 - 1) + (b * b) / (n2 - 1);
      df = denom > 0 ? ((a + b) * (a + b)) / denom : (n1 + n2 - 2);
    }
    if (se <= 0) return [0, df, 1];
    const t = (m1 - m2) / se;
    return [t, df, tTwoSidedP(t, df)];
  }

  function oneWayAnova(arms) {
    const k = arms.length;
    let N = 0, weightedSum = 0;
    for (const [m, , n] of arms) { N += n; weightedSum += m * n; }
    const grand = weightedSum / N;
    let ssb = 0, ssw = 0;
    for (const [m, s, n] of arms) {
      ssb += n * (m - grand) * (m - grand);
      ssw += (n - 1) * s * s;
    }
    const df1 = k - 1, df2 = N - k;
    if (df1 <= 0 || df2 <= 0) return [0, df1, df2, 1];
    const msb = ssb / df1, msw = ssw / df2;
    if (msw <= 0) return [msb === 0 ? 0 : Infinity, df1, df2, msb === 0 ? 1 : 0];
    const F = msb / msw;
    return [F, df1, df2, fSf(F, df1, df2)];
  }

  function wilsonCI(k, n, z = 1.959963984540054) {
    if (n <= 0) return null;
    const p = k / n;
    const denom = 1 + (z * z) / n;
    const ctr = (p + (z * z) / (2 * n)) / denom;
    const rad = (z * Math.sqrt((p * (1 - p) + (z * z) / (4 * n)) / n)) / denom;
    return [roundTo(100 * Math.max(0, ctr - rad), 1), roundTo(100 * Math.min(1, ctr + rad), 1)];
  }

  function cohensKappa(cc, cr, rc, rr) {
    const n = cc + cr + rc + rr;
    if (n <= 0) return null;
    const po = (cc + rr) / n;
    const r1c = (cc + cr) / n, r2c = (cc + rc) / n;
    const r1r = (rc + rr) / n, r2r = (cr + rr) / n;
    const pe = r1c * r2c + r1r * r2r;
    if (Math.abs(1 - pe) < 1e-12) return 1.0;
    return roundTo((po - pe) / (1 - pe), 3);
  }

  /* ======================================================================
   * 2. Granularity Primitives (GRIM, GRIMMER, DEBIT)
   * ====================================================================== */
  function roundHalfUp(val, d) {
    const f = Math.pow(10, d);
    const sgn = val < 0 ? -1 : 1;
    return sgn * Math.floor(Math.abs(val) * f + 0.5 + 1e-12) / f;
  }

  function roundHalfEven(val, d) {
    const f = Math.pow(10, d);
    const sgn = val < 0 ? -1 : 1;
    const scaled = Math.abs(val) * f;
    const fl = Math.floor(scaled);
    const diff = scaled - fl;
    if (Math.abs(diff - 0.5) < 1e-11) {
      return sgn * (fl % 2 === 0 ? fl : fl + 1) / f;
    }
    return sgn * Math.round(scaled) / f;
  }

  function matchesRounded(val, target, d, rule = "any") {
    const eps = 1e-11;
    const f = Math.pow(10, d);
    if (rule === "truncate") {
      const tr = val >= 0 ? Math.floor(val * f + 1e-12) / f : Math.ceil(val * f - 1e-12) / f;
      return Math.abs(tr - target) < eps;
    }
    if (rule === "half_up") {
      return Math.abs(roundHalfUp(val, d) - target) < eps;
    }
    if (rule === "half_even") {
      return Math.abs(roundHalfEven(val, d) - target) < eps;
    }
    return (
      Math.abs(roundHalfUp(val, d) - target) < eps ||
      Math.abs(roundHalfEven(val, d) - target) < eps ||
      Math.abs(val - target) <= 0.5 * Math.pow(10, -d) + 1e-9
    );
  }

  function grimPossible(meanStr, n, items = 1, rule = "any") {
    const m = toFloat(meanStr, null);
    if (m === null || n < 1 || items < 1) return [false, true];
    const d = decimalPlaces(meanStr);
    const denom = n * items;
    const hasPower = denom < Math.pow(10, d);
    if (!hasPower) return [false, true];
    const pad = rule === "any" ? (0.5 * Math.pow(10, -d) + 1e-9) : Math.pow(10, -d);
    const lo = Math.floor((m - pad) * denom);
    const hi = Math.ceil((m + pad) * denom);
    for (let s = lo; s <= hi; s++) {
      if (matchesRounded(s / denom, m, d, rule)) return [true, true];
    }
    return [true, false];
  }

  function grimmerPossible(meanStr, sdStr, n, ddof = 1, rule = "any") {
    const m = toFloat(meanStr, null);
    const sd = toFloat(sdStr, null);
    if (m === null || sd === null || n < 2) return [false, true];
    if (sd < 0) return [true, false];
    const dM = decimalPlaces(meanStr);
    const dS = decimalPlaces(sdStr);
    if (dS === 0) return [false, true];
    if (n >= Math.pow(10, Math.max(dM, dS) + 1)) return [false, true];

    const padM = rule === "any" ? (0.5 * Math.pow(10, -dM) + 1e-9) : Math.pow(10, -dM);
    const padS = rule === "any" ? (0.5 * Math.pow(10, -dS) + 1e-9) : Math.pow(10, -dS);
    const sLo = Math.floor((m - padM) * n);
    const sHi = Math.ceil((m + padM) * n);
    const sdLo = Math.max(0, sd - padS);
    const sdHi = sd + padS;
    const df = n - ddof;
    if (df <= 0) return [false, true];

    for (let S = sLo; S <= sHi; S++) {
      const realMean = S / n;
      if (!matchesRounded(realMean, m, dM, rule)) continue;
      // Sum of squares SS = sum(x_i^2) must be an integer with same parity as S
      const base = (S * S) / n;
      const ssMin = Math.ceil(df * sdLo * sdLo + base - 1e-9);
      const ssMax = Math.floor(df * sdHi * sdHi + base + 1e-9);
      if (ssMax - ssMin > 50000) return [false, true];
      for (let SS = Math.max(0, ssMin); SS <= ssMax; SS++) {
        if ((SS - S) % 2 !== 0) continue;
        const varNum = SS - base;
        if (varNum < -1e-12) continue;
        const candSd = Math.sqrt(Math.max(0, varNum) / df);
        if (matchesRounded(candSd, sd, dS, rule)) return [true, true];
      }
    }
    return [true, false];
  }

  function debitPossible(meanStr, sdStr, n, ddof = 1, asSe = false, rule = "any") {
    const m = toFloat(meanStr, null);
    const sd = toFloat(sdStr, null);
    if (m === null || sd === null || n < 2) return [false, true];
    if (m < 0 || m > 1 || sd < 0) return [true, false];
    const dM = decimalPlaces(meanStr);
    const dS = decimalPlaces(sdStr);
    const padM = rule === "any" ? (0.5 * Math.pow(10, -dM) + 1e-9) : Math.pow(10, -dM);
    const kLo = Math.max(0, Math.floor((m - padM) * n));
    const kHi = Math.min(n, Math.ceil((m + padM) * n));
    const df = n - ddof;
    if (df <= 0) return [false, true];
    for (let k = kLo; k <= kHi; k++) {
      if (!matchesRounded(k / n, m, dM, rule)) continue;
      const v = (k * (n - k)) / (n * df);
      const sVal = Math.sqrt(Math.max(0, v));
      const cmp = asSe ? sVal / Math.sqrt(n) : sVal;
      if (matchesRounded(cmp, sd, dS, rule)) return [true, true];
    }
    return [true, false];
  }

  /* ======================================================================
   * 3. Safe Recursive-Descent Math Expression Parser (No eval!)
   * ====================================================================== */
  function safeEvalMathExpr(rawExpr) {
    const expr = String(rawExpr || "").trim()
      .replace(/×/g, "*").replace(/÷/g, "/").replace(/−/g, "-").replace(/\^/g, "**");
    if (!expr || expr.length > 200) {
      return { error: "Enter a math expression (e.g. 14/52*100 or sqrt(0.93*5.21))." };
    }
    const tokens = [];
    let i = 0;
    while (i < expr.length) {
      const ch = expr[i];
      if (/\s/.test(ch)) { i++; continue; }
      if (expr.slice(i, i + 2) === "**") { tokens.push({ t: "op", v: "**" }); i += 2; continue; }
      if ("+-*/%(),".includes(ch)) { tokens.push({ t: "op", v: ch }); i++; continue; }
      const mNum = expr.slice(i).match(/^(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?/);
      if (mNum) { tokens.push({ t: "num", v: Number(mNum[0]) }); i += mNum[0].length; continue; }
      const mId = expr.slice(i).match(/^[A-Za-z_][A-Za-z0-9_]*/);
      if (mId) { tokens.push({ t: "id", v: mId[0].toLowerCase() }); i += mId[0].length; continue; }
      return { error: `Unexpected character: ${ch}` };
    }

    const FUNCS = {
      sqrt: Math.sqrt, ln: Math.log, log: Math.log, log10: Math.log10,
      exp: Math.exp, abs: Math.abs, round: Math.round, min: Math.min, max: Math.max,
    };
    const CONSTS = { pi: Math.PI, e: Math.E };
    let pos = 0;
    const peek = () => tokens[pos] || null;
    const next = () => tokens[pos++];

    function parseExpr() {
      let left = parseTerm();
      while (peek() && peek().t === "op" && (peek().v === "+" || peek().v === "-")) {
        const op = next().v;
        const right = parseTerm();
        left = op === "+" ? left + right : left - right;
      }
      return left;
    }

    function parseTerm() {
      let left = parsePower();
      while (peek() && peek().t === "op" && (peek().v === "*" || peek().v === "/" || peek().v === "%")) {
        const op = next().v;
        const right = parsePower();
        if (op === "*") left *= right;
        else if (op === "/") left /= right;
        else left %= right;
      }
      return left;
    }

    function parsePower() {
      const base = parseUnary();
      if (peek() && peek().t === "op" && peek().v === "**") {
        next();
        const exp = parsePower();
        if (Math.abs(exp) > 1000) throw new Error("Exponent too large.");
        return Math.pow(base, exp);
      }
      return base;
    }

    function parseUnary() {
      if (peek() && peek().t === "op" && (peek().v === "+" || peek().v === "-")) {
        const op = next().v;
        const val = parseUnary();
        return op === "-" ? -val : val;
      }
      return parsePrimary();
    }

    function parsePrimary() {
      const tok = peek();
      if (!tok) throw new Error("Unexpected end of expression.");
      if (tok.t === "num") { next(); return tok.v; }
      if (tok.t === "op" && tok.v === "(") {
        next();
        const v = parseExpr();
        if (!peek() || peek().v !== ")") throw new Error("Missing closing parenthesis.");
        next();
        return v;
      }
      if (tok.t === "id") {
        next();
        if (peek() && peek().t === "op" && peek().v === "(") {
          const fn = FUNCS[tok.v];
          if (!fn) throw new Error(`Unknown function: ${tok.v}`);
          next();
          const args = [];
          if (!(peek() && peek().v === ")")) {
            args.push(parseExpr());
            while (peek() && peek().v === ",") { next(); args.push(parseExpr()); }
          }
          if (!peek() || peek().v !== ")") throw new Error("Missing ')' after function arguments.");
          next();
          return fn(...args);
        }
        if (Object.prototype.hasOwnProperty.call(CONSTS, tok.v)) return CONSTS[tok.v];
        throw new Error(`Unknown identifier: ${tok.v}`);
      }
      throw new Error("Invalid syntax.");
    }

    try {
      const val = parseExpr();
      if (pos !== tokens.length) throw new Error("Unexpected trailing tokens.");
      if (!Number.isFinite(val)) return { error: "Result is not finite." };
      return { expr, result: val, formatted: Number(val.toPrecision(8)).toString() };
    } catch (err) {
      return { error: err.message || "Invalid expression." };
    }
  }

  /* ======================================================================
   * 4. All 7 Statistical Calculators (Exact Mirror of review_calculators.py)
   * ====================================================================== */
  const CI_Z = { 90: 1.6448536269514722, 95: 1.959963984540054, 99: 2.5758293035489004 };

  function calcCountPct(payload) {
    const n = toFloat(payload.n);
    const N = toFloat(payload.N);
    const pctStr = String(payload.pct ?? "").trim().replace(/%$/, "");
    const pct = toFloat(pctStr);
    if (n === null || N === null || N <= 0) return { error: "Enter valid n and N > 0." };

    const exact = (100 * n) / N;
    const comp = 100 - exact;
    const d = pctStr && pct !== null ? decimalPlaces(pctStr) : 1;
    const hw = Math.max(0.5 * Math.pow(10, -d), 0.05);

    const out = {
      exact_pct: roundTo(exact, 4),
      exact_0: `${exact.toFixed(0)}%`,
      exact_1: `${exact.toFixed(1)}%`,
      exact_2: `${exact.toFixed(2)}%`,
      complement_pct: roundTo(comp, 2),
      n_gt_N: n > N,
      pct_gt_100: pct !== null && pct > 100,
    };

    if (pct !== null) {
      const diff = pct - exact;
      const absDiff = Math.abs(diff);
      const exactRoundMatch = matchesRounded(exact, pct, d) || absDiff <= hw + 1e-9;
      const isComplement = Math.abs(pct - comp) <= Math.max(hw, 0.25) && absDiff > 0.5;
      out.reported_pct = pct;
      out.diff_pp = roundTo(diff, 3);
      out.abs_diff_pp = roundTo(absDiff, 3);
      out.rounding_match = exactRoundMatch && !out.n_gt_N && !out.pct_gt_100;
      out.matches_complement = isComplement;

      const impliedNs = [];
      if (n > 0 && pct > 0) {
        const center = Math.round((100 * n) / pct);
        for (let cand = Math.max(1, center - 2); cand <= center + 2; cand++) {
          const cPct = (100 * n) / cand;
          if (Math.abs(cPct - pct) <= Math.max(hw, 0.55)) {
            impliedNs.push({ N_eff: cand, pct: roundTo(cPct, 2), delta_N: cand - Math.round(N) });
          }
        }
        impliedNs.sort((a, b) => Math.abs(a.pct - pct) - Math.abs(b.pct - pct));
      }
      out.implied_N_candidates = impliedNs.slice(0, 4);

      if (N > 0 && pct >= 0) {
        const nImp = Math.round((N * pct) / 100);
        out.implied_n = { n: nImp, pct: roundTo((100 * nImp) / N, 2) };
      }
    }
    return out;
  }

  function calcStatcheck(payload) {
    const statType = String(payload.stat_type || "t").trim();
    const valStr = String(payload.val ?? "").trim().replace(/−/g, "-");
    const val = toFloat(valStr);
    const df1 = toFloat(payload.df1);
    const df2 = toFloat(payload.df2);
    const pOp = String(payload.p_op || "=").trim();
    const pRepStr = String(payload.p_reported ?? "").trim();
    const pRep = toFloat(pRepStr);
    const bonfK = Math.max(1, toInt(payload.bonf_k, 1) || 1);

    if (val === null) return { error: "Enter a test statistic value." };
    const st = statType.toLowerCase();

    function evalStat(v) {
      if (st === "t") {
        if (!df1 || df1 <= 0) throw new Error("t-test requires df > 0.");
        return tTwoSidedP(v, df1);
      }
      if (st === "f") {
        if (!df1 || df1 <= 0 || !df2 || df2 <= 0) throw new Error("F-test requires df1 > 0 and df2 > 0.");
        return fSf(Math.max(0, v), df1, df2);
      }
      if (st === "chi2" || st === "χ²" || st === "x2") {
        if (!df1 || df1 <= 0) throw new Error("Chi-squared requires df > 0.");
        return chi2Sf(Math.max(0, v), df1);
      }
      if (st === "r") {
        if (!df1 || df1 <= 0) throw new Error("Correlation r requires df (n-2) > 0.");
        if (Math.abs(v) > 1) throw new Error("|r| must be <= 1.");
        return rTwoSidedP(v, df1);
      }
      if (st === "z") return normTwoSidedP(v);
      throw new Error(`Unsupported test type: ${statType}`);
    }

    let pExact, pMin, pMax;
    try {
      pExact = evalStat(val);
      const hw = valStr ? roundingHalfWidth(valStr) : 0;
      let vLo = val - hw, vHi = val + hw;
      if (st === "r") { vLo = Math.max(-0.9999999, vLo); vHi = Math.min(0.9999999, vHi); }
      else if (st === "f" || st === "chi2" || st === "χ²" || st === "x2") { vLo = Math.max(0, vLo); }
      const pA = evalStat(vLo), pB = evalStat(vHi);
      pMin = Math.min(pA, pB, pExact);
      pMax = Math.max(pA, pB, pExact);
    } catch (err) {
      return { error: err.message };
    }

    const oneSided = (st === "t" || st === "r" || st === "z") ? pExact / 2 : null;
    const bonfP = Math.min(1, pExact * bonfK);

    const out = {
      p_exact: pExact,
      p_exact_str: fmtP(pExact),
      p_min: pMin,
      p_max: pMax,
      p_interval_str: `[${fmtP(pMin)}, ${fmtP(pMax)}]`,
      p_one_sided_str: oneSided !== null ? fmtP(oneSided) : "N/A (upper-tail test)",
      p_bonf_str: fmtP(bonfP),
      bonf_k: bonfK,
    };

    if (pRep !== null) {
      const pHw = pRepStr ? roundingHalfWidth(pRepStr) : 0;
      let consistent = false;
      if (pOp === "=") consistent = (pRep + pHw >= pMin - 1e-12) && (pRep - pHw <= pMax + 1e-12);
      else if (pOp === "<" || pOp === "≤") consistent = pMin <= pRep + 1e-12;
      else if (pOp === ">" || pOp === "≥") consistent = pMax >= pRep - 1e-12;

      const repSig = (pOp === "=" || pOp === "<" || pOp === "≤") ? pRep < 0.05 : false;
      const repNonsig = (pOp === "=" || pOp === ">" || pOp === "≥") ? pRep >= 0.05 : false;
      const calcSig = pMax < 0.05;
      const calcNonsig = pMin >= 0.05;
      out.consistent = consistent;
      out.decision_flip = (repSig && calcNonsig) || (repNonsig && calcSig);
      out.one_tail_match = oneSided !== null && pOp === "=" && Math.abs(pRep - oneSided) <= Math.max(pHw, (pMax - pMin) / 2, 0.002);
      out.abs_diff = roundTo(Math.min(Math.abs(pRep - pMin), Math.abs(pRep - pMax)), 5);
    }
    return out;
  }

  function calcRatioCI(payload) {
    const est = toFloat(payload.est), lo = toFloat(payload.lo), hi = toFloat(payload.hi);
    const ciLevel = toInt(payload.ci_level, 95) || 95;
    const pRep = toFloat(payload.p_reported);
    if (est === null || lo === null || hi === null) return { error: "Enter Estimate, CI Lower, and CI Upper." };

    const zCrit = CI_Z[ciLevel] || CI_Z[95];
    const inverted = lo > hi;
    const outside = inverted ? true : (est < lo || est > hi);
    const arithMid = 0.5 * (lo + hi);
    const out = { inverted, outside_ci: outside, arith_mid: roundTo(arithMid, 4), ci_level: ciLevel };

    if (lo > 0 && hi > 0 && !inverted && hi > lo) {
      const lnLo = Math.log(lo), lnHi = Math.log(hi);
      const geomMid = Math.sqrt(lo * hi);
      const seLn = (lnHi - lnLo) / (2 * zCrit);
      const zFromMid = seLn > 0 ? Math.abs(Math.log(geomMid)) / seLn : 0;
      const pFromMid = normTwoSidedP(zFromMid);
      out.geom_mid = roundTo(geomMid, 4);
      out.se_ln = roundTo(seLn, 4);
      out.z_from_mid = roundTo(zFromMid, 3);
      out.p_from_mid = pFromMid;
      out.p_from_mid_str = fmtP(pFromMid);

      if (est > 0) {
        const lnEst = Math.log(est);
        const halfW = 0.5 * (lnHi - lnLo);
        const relAsym = halfW > 0 ? Math.abs(lnEst - 0.5 * (lnLo + lnHi)) / halfW : 0;
        const zFromEst = seLn > 0 ? Math.abs(lnEst) / seLn : 0;
        const pFromEst = normTwoSidedP(zFromEst);
        out.rel_log_asym_pct = roundTo(100 * relAsym, 1);
        out.z_from_est = roundTo(zFromEst, 3);
        out.p_from_est = pFromEst;
        out.p_from_est_str = fmtP(pFromEst);
        out.matches_arith_mid = Math.abs(est - arithMid) <= 0.02 && Math.abs(est - geomMid) > 0.05;
        out.ci_crosses_1 = lo <= 1 && 1 <= hi;
        if (pRep !== null) {
          out.p_reported = pRep;
          out.p_contradicts_ci =
            (pRep < 0.05 && out.ci_crosses_1 && lo < 0.99 && hi > 1.01) ||
            (pRep >= 0.05 && !out.ci_crosses_1 && (hi < 0.99 || lo > 1.01));
        }
      }
    } else {
      out.geom_mid = null;
      out.note = "Bounds must be positive with lo < hi for log-scale Wald metrics.";
    }
    return out;
  }

  function calcHazardRatio(payload) {
    const mode = String(payload.mode || "events").trim().toLowerCase();
    const ciLevel = toInt(payload.ci_level, 95) || 95;
    const zCrit = CI_Z[ciLevel] || CI_Z[95];
    const repHr = toFloat(payload.rep_hr);
    const repLo = toFloat(payload.rep_lo);
    const repHi = toFloat(payload.rep_hi);

    function allocRatio(n1v, n2v) {
      if (n1v !== null && n2v !== null && n1v > 0 && n2v > 0) {
        const tot = n1v + n2v;
        return [n1v / tot, n2v / tot];
      }
      return [0.5, 0.5];
    }

    function attachRep(out, hrVal) {
      if (repHr === null || repHr <= 0 || hrVal <= 0) return;
      const invHr = 1 / hrVal;
      const relDiffPct = 100 * (hrVal - repHr) / repHr;
      const invRelDiffPct = 100 * Math.abs(invHr - repHr) / repHr;
      out.rep_hr = repHr;
      out.rep_rel_diff_pct = roundTo(relDiffPct, 1);
      out.matches_reciprocal = (invRelDiffPct <= 5.0) && (Math.abs(relDiffPct) > 10.0);
      if (repLo !== null && repHi !== null && repLo > 0 && repHi > repLo) {
        out.calc_in_rep_ci = (repLo <= hrVal && hrVal <= repHi);
      }
    }

    if (mode === "events") {
      const unit = String(payload.input_unit || "counts").trim().toLowerCase();
      const e1 = toFloat(payload.e1), n1 = toFloat(payload.n1);
      const e2 = toFloat(payload.e2), n2 = toFloat(payload.n2);
      if (e1 === null || n1 === null || e2 === null || n2 === null) {
        return { error: "Enter Events and N (or Person-Time) for both Arm 1 and Arm 2." };
      }
      if (e1 <= 0 || e2 <= 0 || n1 <= 0 || n2 <= 0) {
        return { error: "All event counts and denominators must be > 0." };
      }
      if (unit === "person_time") {
        const rate1 = e1 / n1, rate2 = e2 / n2;
        const hr = rate1 / rate2;
        const lnHr = Math.log(hr);
        const seLn = Math.sqrt(1 / e1 + 1 / e2);
        const ciLo = Math.exp(lnHr - zCrit * seLn);
        const ciHi = Math.exp(lnHr + zCrit * seLn);
        const zVal = Math.abs(lnHr) / seLn;
        const pVal = normTwoSidedP(zVal);
        const out = {
          mode, method_label: "Person-Time Rate Ratio (Constant Hazard)", ci_level: ciLevel,
          hr: roundTo(hr, 4), ci_lo: roundTo(ciLo, 4), ci_hi: roundTo(ciHi, 4),
          inv_hr: roundTo(1 / hr, 4), inv_ci_lo: roundTo(1 / ciHi, 4), inv_ci_hi: roundTo(1 / ciLo, 4),
          se_ln: roundTo(seLn, 4), z_val: roundTo(zVal, 3), p_val: pVal, p_str: fmtP(pVal),
          rate1: roundTo(rate1, 5), rate2: roundTo(rate2, 5),
        };
        attachRep(out, hr);
        return out;
      }
      if (e1 >= n1 || e2 >= n2) {
        return { error: "For counts mode, Events must be strictly less than N in both arms (or switch to Person-Time)." };
      }
      const p1 = e1 / n1, p2 = e2 / n2;
      const lh1 = -Math.log(1 - p1), lh2 = -Math.log(1 - p2);
      const hr = lh1 / lh2;
      const lnHr = Math.log(hr);
      const v1 = p1 / (n1 * (1 - p1) * lh1 * lh1);
      const v2 = p2 / (n2 * (1 - p2) * lh2 * lh2);
      const seLn = Math.sqrt(v1 + v2);
      const ciLo = Math.exp(lnHr - zCrit * seLn);
      const ciHi = Math.exp(lnHr + zCrit * seLn);
      const zVal = seLn > 0 ? Math.abs(lnHr) / seLn : 0;
      const pVal = normTwoSidedP(zVal);
      const rr = p1 / p2;
      const orVal = (e1 * (n2 - e2)) / (e2 * (n1 - e1));
      const out = {
        mode, method_label: "Constant-Hazard (cloglog) from Events & N", ci_level: ciLevel,
        hr: roundTo(hr, 4), ci_lo: roundTo(ciLo, 4), ci_hi: roundTo(ciHi, 4),
        inv_hr: roundTo(1 / hr, 4), inv_ci_lo: roundTo(1 / ciHi, 4), inv_ci_hi: roundTo(1 / ciLo, 4),
        se_ln: roundTo(seLn, 4), z_val: roundTo(zVal, 3), p_val: pVal, p_str: fmtP(pVal),
        risk1_pct: roundTo(100 * p1, 2), risk2_pct: roundTo(100 * p2, 2),
        rr: roundTo(rr, 4), or_val: roundTo(orVal, 4),
      };
      attachRep(out, hr);
      return out;
    }

    if (mode === "logrank") {
      const totalE = toFloat(payload.total_events);
      const pLr = toFloat(payload.p_logrank);
      const direction = String(payload.direction || "lt1").trim().toLowerCase();
      const n1 = toFloat(payload.n1), n2 = toFloat(payload.n2);
      if (totalE === null || pLr === null) return { error: "Enter Total Events (E) and two-sided Log-Rank p-value." };
      if (totalE <= 0) return { error: "Total Events (E) must be > 0." };
      if (!(pLr > 0 && pLr < 1)) return { error: "Log-Rank p-value must be between 0 and 1 (exclusive)." };
      const [r1, r2] = allocRatio(n1, n2);
      const vLr = totalE * r1 * r2;
      const seLn = 1 / Math.sqrt(vLr);
      const zVal = Math.abs(normPpf(1 - pLr / 2));
      const lnHr = (direction === "lt1" ? -zVal : zVal) * seLn;
      const hr = Math.exp(lnHr);
      const ciLo = Math.exp(lnHr - zCrit * seLn);
      const ciHi = Math.exp(lnHr + zCrit * seLn);
      const out = {
        mode, method_label: "Parmar / Tierney (Events + Log-Rank p)", ci_level: ciLevel,
        hr: roundTo(hr, 4), ci_lo: roundTo(ciLo, 4), ci_hi: roundTo(ciHi, 4),
        inv_hr: roundTo(1 / hr, 4), inv_ci_lo: roundTo(1 / ciHi, 4), inv_ci_hi: roundTo(1 / ciLo, 4),
        se_ln: roundTo(seLn, 4), z_val: roundTo(zVal, 3), p_val: pLr, p_str: fmtP(pLr),
        variance_v: roundTo(vLr, 2),
      };
      attachRep(out, hr);
      return out;
    }

    if (mode === "medians") {
      const m1 = toFloat(payload.m1), m2 = toFloat(payload.m2);
      const totalE = toFloat(payload.total_events);
      const n1 = toFloat(payload.n1), n2 = toFloat(payload.n2);
      if (m1 === null || m2 === null) return { error: "Enter Median Survival for Arm 1 (M1) and Arm 2 (M2)." };
      if (m1 <= 0 || m2 <= 0) return { error: "Median survival times must be > 0." };
      const hr = m2 / m1;
      const out = {
        mode, method_label: "Exponential Survival (M2 / M1)", ci_level: ciLevel,
        hr: roundTo(hr, 4), inv_hr: roundTo(m1 / m2, 4), median_diff: roundTo(m1 - m2, 3),
      };
      if (totalE !== null && totalE > 0) {
        const [r1, r2] = allocRatio(n1, n2);
        const seLn = 1 / Math.sqrt(totalE * r1 * r2);
        const lnHr = Math.log(hr);
        const ciLo = Math.exp(lnHr - zCrit * seLn);
        const ciHi = Math.exp(lnHr + zCrit * seLn);
        const zVal = Math.abs(lnHr) / seLn;
        const pVal = normTwoSidedP(zVal);
        Object.assign(out, {
          ci_lo: roundTo(ciLo, 4), ci_hi: roundTo(ciHi, 4),
          inv_ci_lo: roundTo(1 / ciHi, 4), inv_ci_hi: roundTo(1 / ciLo, 4),
          se_ln: roundTo(seLn, 4), z_val: roundTo(zVal, 3), p_val: pVal, p_str: fmtP(pVal),
        });
      }
      attachRep(out, hr);
      return out;
    }

    if (mode === "survival") {
      const s1Raw = toFloat(payload.s1), s2Raw = toFloat(payload.s2);
      const totalE = toFloat(payload.total_events);
      const n1 = toFloat(payload.n1), n2 = toFloat(payload.n2);
      if (s1Raw === null || s2Raw === null) return { error: "Enter Survival rates S1(t) and S2(t) (as % or 0–1 proportions)." };
      const s1 = s1Raw > 1 ? s1Raw / 100 : s1Raw;
      const s2 = s2Raw > 1 ? s2Raw / 100 : s2Raw;
      if (!(s1 > 0 && s1 < 1) || !(s2 > 0 && s2 < 1)) return { error: "Survival rates must be strictly between 0% and 100% (or 0 and 1)." };
      const hr = Math.log(s1) / Math.log(s2);
      const out = {
        mode, method_label: "Survival Ratio ln(S1) / ln(S2)", ci_level: ciLevel,
        hr: roundTo(hr, 4), inv_hr: roundTo(1 / hr, 4),
        s1_pct: roundTo(100 * s1, 2), s2_pct: roundTo(100 * s2, 2),
      };
      if (totalE !== null && totalE > 0) {
        const [r1, r2] = allocRatio(n1, n2);
        const seLn = 1 / Math.sqrt(totalE * r1 * r2);
        const lnHr = Math.log(hr);
        const ciLo = Math.exp(lnHr - zCrit * seLn);
        const ciHi = Math.exp(lnHr + zCrit * seLn);
        const zVal = Math.abs(lnHr) / seLn;
        const pVal = normTwoSidedP(zVal);
        Object.assign(out, {
          ci_lo: roundTo(ciLo, 4), ci_hi: roundTo(ciHi, 4),
          inv_ci_lo: roundTo(1 / ciHi, 4), inv_ci_hi: roundTo(1 / ciLo, 4),
          se_ln: roundTo(seLn, 4), z_val: roundTo(zVal, 3), p_val: pVal, p_str: fmtP(pVal),
        });
      }
      attachRep(out, hr);
      return out;
    }

    if (mode === "ci_audit") {
      const n1 = toFloat(payload.n1), n2 = toFloat(payload.n2);
      if (repHr === null || repLo === null || repHi === null) return { error: "Enter Reported HR, CI Lower, and CI Upper." };
      if (repHr <= 0 || repLo <= 0 || repHi <= 0) return { error: "HR and CI bounds must all be > 0." };
      if (repLo >= repHi) return { error: "CI Lower must be strictly less than CI Upper." };
      const outside = repHr < repLo || repHr > repHi;
      const lnLo = Math.log(repLo), lnHi = Math.log(repHi), lnHr = Math.log(repHr);
      const geomMid = Math.sqrt(repLo * repHi);
      const seLn = (lnHi - lnLo) / (2 * zCrit);
      const halfW = 0.5 * (lnHi - lnLo);
      const relAsym = halfW > 0 ? 100 * Math.abs(lnHr - 0.5 * (lnLo + lnHi)) / halfW : 0;
      const zEst = seLn > 0 ? Math.abs(lnHr) / seLn : 0;
      const pEst = normTwoSidedP(zEst);
      const [r1, r2] = allocRatio(n1, n2);
      const impliedEvents = seLn > 0 ? Math.round(1 / (r1 * r2 * seLn * seLn)) : null;
      return {
        mode, method_label: "Reported HR & CI Audit / Flip", ci_level: ciLevel,
        hr: roundTo(repHr, 4), ci_lo: roundTo(repLo, 4), ci_hi: roundTo(repHi, 4),
        outside_ci: outside, geom_mid: roundTo(geomMid, 4), rel_log_asym_pct: roundTo(relAsym, 1),
        inv_hr: roundTo(1 / repHr, 4), inv_ci_lo: roundTo(1 / repHi, 4), inv_ci_hi: roundTo(1 / repLo, 4),
        se_ln: roundTo(seLn, 4), z_val: roundTo(zEst, 3), p_val: pEst, p_str: fmtP(pEst),
        implied_events: impliedEvents,
      };
    }

    return { error: `Unsupported HR calculator mode: ${mode}` };
  }

  function calcGranularity(payload) {
    const meanStr = String(payload.mean ?? "").trim().replace(/−/g, "-");
    const sdStr = String(payload.sd ?? "").trim().replace(/−/g, "-");
    const n = toInt(payload.n);
    const items = Math.max(1, toInt(payload.items, 1) || 1);
    let testMode = String(payload.test_mode ?? "all").trim().toLowerCase();
    if (!["all", "grim", "grimmer", "debit"].includes(testMode)) testMode = "all";
    let spreadType = String(payload.spread_type ?? "sd_sample").trim().toLowerCase();
    if (!["sd_sample", "sd_pop", "se"].includes(spreadType)) spreadType = "sd_sample";
    let rounding = String(payload.rounding ?? "any").trim().toLowerCase();
    if (!["any", "half_up", "half_even", "truncate"].includes(rounding)) rounding = "any";

    const mVal = toFloat(meanStr);
    if (mVal === null || n === null || n < 2) return { error: "Enter a Mean (with decimals) and integer N >= 2." };

    const dM = decimalPlaces(meanStr);
    const denom = n * items;
    const [hasPower, isPoss] = grimPossible(meanStr, n, items, rounding);
    const sLo = Math.floor(mVal * denom), sHi = Math.ceil(mVal * denom);
    const fmtD = Math.max(dM, 2);
    const nearestSet = sLo === sHi ? [sLo] : [sLo, sHi];
    const activeTests = [];
    if (testMode === "all" || testMode === "grim") activeTests.push("GRIM");

    const out = {
      test_mode: testMode,
      spread_type: spreadType,
      rounding,
      active_tests: activeTests,
      grim_has_power: hasPower,
      grim_possible: isPoss,
      denom,
      items,
      decimals: dM,
      nearest_valid_means: nearestSet.map(s => ({ sum: s, mean: (s / denom).toFixed(fmtD) })),
      grim_alt_n_possible: [],
    };

    for (const nTry of [n - 1, n - 2, n - 3, n + 1]) {
      if (nTry < 2) continue;
      const [hp, ok] = grimPossible(meanStr, nTry, items, rounding);
      if (ok) out.grim_alt_n_possible.push({ n: nTry, has_power: hp });
    }

    const sdVal = toFloat(sdStr);
    const hasSd = Boolean(sdStr && sdVal !== null);
    out.has_sd = hasSd;
    out.sd_decimals = hasSd ? decimalPlaces(sdStr) : 0;

    if (hasSd && items === 1) {
      const dS = decimalPlaces(sdStr);
      const [gHp, gOk] = grimmerPossible(meanStr, sdStr, n, 1, rounding);
      const [g0Hp, g0Ok] = grimmerPossible(meanStr, sdStr, n, 0, rounding);
      const seAsSd = (sdVal * Math.sqrt(n)).toFixed(Math.max(dS, 2));
      const [seHp, seOk] = grimmerPossible(meanStr, seAsSd, n, 1, rounding);

      if (testMode === "all" || testMode === "grimmer") activeTests.push("GRIMMER");
      out.grimmer_has_power = spreadType === "sd_sample" ? gHp : (spreadType === "sd_pop" ? g0Hp : seHp);
      out.grimmer_primary_possible = spreadType === "sd_sample" ? gOk : (spreadType === "sd_pop" ? g0Ok : seOk);
      out.grimmer_sample_possible = gOk;
      out.grimmer_pop_possible = g0Ok;
      out.grimmer_if_se_possible = seOk;
      out.sd_if_se = roundTo(sdVal * Math.sqrt(n), Math.max(dS, 2));

      if (mVal >= 0 && mVal <= 1) {
        if (testMode === "all" || testMode === "debit") activeTests.push("DEBIT");
        const [dbHp, dbOk] = debitPossible(meanStr, sdStr, n, 1, false, rounding);
        const [, dbPopOk] = debitPossible(meanStr, sdStr, n, 0, false, rounding);
        const [, dbSeOk] = debitPossible(meanStr, sdStr, n, 1, true, rounding);
        const k1 = Math.max(0, Math.min(n, Math.round(mVal * n)));
        const expSdSamp = Math.sqrt(Math.max(0, (k1 * (n - k1)) / (n * (n - 1))));
        const expSdPop = Math.sqrt(Math.max(0, (k1 * (n - k1)) / (n * n)));
        const expSe = expSdSamp / Math.sqrt(n);
        const expPrimary = spreadType === "sd_sample" ? expSdSamp : (spreadType === "sd_pop" ? expSdPop : expSe);
        const primaryDebitOk = spreadType === "sd_sample" ? dbOk : (spreadType === "sd_pop" ? dbPopOk : dbSeOk);
        const prec = Math.max(dS, 4);
        out.debit_applicable = true;
        out.debit_has_power = dbHp;
        out.debit_possible = dbOk;
        out.debit_pop_possible = dbPopOk;
        out.debit_if_se_possible = dbSeOk;
        out.debit_primary_possible = primaryDebitOk;
        out.debit_implied_ones = k1;
        out.debit_expected_sd = roundTo(expSdSamp, prec);
        out.debit_expected_pop_sd = roundTo(expSdPop, prec);
        out.debit_expected_se = roundTo(expSe, prec);
        out.debit_expected_primary = roundTo(expPrimary, prec);
      } else {
        out.debit_applicable = false;
        out.debit_reason = "Mean must be between 0 and 1 for binary (0/1) data.";
      }
    } else {
      out.debit_applicable = false;
      if (!hasSd) {
        out.grimmer_reason = "Enter SD or SE to run GRIMMER.";
        out.debit_reason = "Enter SD or SE (with Mean in 0–1) to run DEBIT.";
      } else if (items > 1) {
        out.grimmer_reason = "GRIMMER requires Scale Items k = 1.";
        out.debit_reason = "DEBIT requires Scale Items k = 1 (binary 0/1).";
      }
    }
    return out;
  }

  function calcVarianceHomogeneity(payload) {
    let rows = payload.rows;
    if (!rows || !rows.length) {
      const sd1 = toFloat(payload.sd1), sd2 = toFloat(payload.sd2);
      const n1 = toInt(payload.n1), n2 = toInt(payload.n2);
      if (!sd1 || !sd2 || sd1 <= 0 || sd2 <= 0 || !n1 || !n2 || n1 < 2 || n2 < 2) {
        return { error: "Enter SD1 > 0, N1 >= 2, SD2 > 0, N2 >= 2." };
      }
      rows = [{ label: "Row 1", sd1, sd2, n1, n2, sd1_str: String(payload.sd1), sd2_str: String(payload.sd2) }];
    }
    const evaluated = [], pList = [], ratios = [];
    let exactClones = 0;

    rows.forEach((r, idx) => {
      if (r.enabled === false) return;
      const sd1 = toFloat(r.sd1), sd2 = toFloat(r.sd2);
      const n1 = toInt(r.n1), n2 = toInt(r.n2);
      if (!sd1 || !sd2 || sd1 <= 0 || sd2 <= 0 || !n1 || !n2 || n1 < 2 || n2 < 2) return;
      const ratio = Math.max(sd1, sd2) / Math.min(sd1, sd2);
      const fStat = (sd1 * sd1) / (sd2 * sd2);
      const cdf = fCdf(fStat, n1 - 1, n2 - 1);
      const pClose = Math.max(1e-12, 2 * Math.abs(cdf - 0.5));
      const pTwoSided = Math.min(1, 2 * Math.min(cdf, 1 - cdf));

      const hw1 = roundingHalfWidth(String(r.sd1_str ?? r.sd1));
      const hw2 = roundingHalfWidth(String(r.sd2_str ?? r.sd2));
      const c1 = Math.pow((sd1 + hw1) / Math.max(1e-6, sd2 - hw2), 2);
      const c2 = Math.pow(Math.max(1e-6, sd1 - hw1) / (sd2 + hw2), 2);
      const pC1 = 2 * Math.abs(fCdf(c1, n1 - 1, n2 - 1) - 0.5);
      const pC2 = 2 * Math.abs(fCdf(c2, n1 - 1, n2 - 1) - 0.5);
      const pCons = Math.max(1e-12, Math.min(1, Math.max(pClose, pC1, pC2)));

      if (Math.abs(sd1 - sd2) < 1e-12) exactClones += 1;
      ratios.push(ratio);
      pList.push(pCons);
      evaluated.push({
        label: r.label || `Row ${idx + 1}`,
        sd1, sd2, n1, n2,
        sd_ratio: roundTo(ratio, 4),
        f_stat: roundTo(fStat, 4),
        p_two_sided_str: fmtP(pTwoSided),
        p_close_raw_str: fmtP(pClose),
        p_close_cons: pCons,
        p_close_cons_str: fmtP(pCons),
      });
    });

    if (!evaluated.length) return { error: "No valid enabled rows (need SD > 0, N >= 2)." };
    const [chi2, pComb] = fisherCombine(pList);
    const sr = ratios.slice().sort((a, b) => a - b);
    const mid = Math.floor(sr.length / 2);
    const medR = sr.length % 2 === 1 ? sr[mid] : 0.5 * (sr[mid - 1] + sr[mid]);
    let looP = null;
    if (pList.length >= 2) {
      let worst = 0;
      for (let i = 1; i < pList.length; i++) if (pList[i] < pList[worst]) worst = i;
      [, looP] = fisherCombine(pList.filter((_, i) => i !== worst));
    }
    return {
      k: evaluated.length,
      median_sd_ratio: roundTo(medR, 4),
      exact_clones: exactClones,
      fisher_chi2: roundTo(chi2, 3),
      p_combined: pComb,
      p_combined_str: fmtP(pComb),
      loo_p_str: looP !== null ? fmtP(looP) : "—",
      rows: evaluated,
    };
  }

  function calcCarlisleBarnett(payload) {
    const equalVar = Boolean(payload.equal_var);
    const treatAsSe = Boolean(payload.treat_as_se);
    let rows = payload.rows;
    if (!rows || !rows.length) {
      const m1 = toFloat(payload.m1), sd1 = toFloat(payload.sd1), n1 = toInt(payload.n1);
      const m2 = toFloat(payload.m2), sd2 = toFloat(payload.sd2), n2 = toInt(payload.n2);
      if ([m1, sd1, n1, m2, sd2, n2].includes(null) || n1 < 2 || n2 < 2 || sd1 < 0 || sd2 < 0) {
        return { error: "Enter Mean1, SD1, N1>=2 and Mean2, SD2, N2>=2." };
      }
      rows = [{ label: "Row 1", arms: [{ mean: m1, sd: sd1, n: n1 }, { mean: m2, sd: sd2, n: n2 }] }];
    }

    const evaluated = [], ps = [];
    rows.forEach((r, idx) => {
      if (r.enabled === false) return;
      let armsIn = r.arms;
      if (!armsIn || !armsIn.length) {
        const m1 = toFloat(r.m1), sd1 = toFloat(r.sd1), n1 = toInt(r.n1);
        const m2 = toFloat(r.m2), sd2 = toFloat(r.sd2), n2 = toInt(r.n2);
        if ([m1, sd1, n1, m2, sd2, n2].includes(null)) return;
        armsIn = [{ mean: m1, sd: sd1, n: n1 }, { mean: m2, sd: sd2, n: n2 }];
      }
      const cleanArms = [];
      for (const a of armsIn) {
        const mv = toFloat(a.mean), sv0 = toFloat(a.sd), nv = toInt(a.n);
        if (mv === null || sv0 === null || nv === null || nv < 2 || sv0 < 0) continue;
        const sv = (treatAsSe || String(a.spread_type || "").toLowerCase() === "se") ? sv0 * Math.sqrt(nv) : sv0;
        cleanArms.push([mv, sv, nv]);
      }
      if (cleanArms.length < 2) return;
      let statStr, pVal;
      if (cleanArms.length === 2) {
        const [tStat, df, p] = twoSampleTTest(cleanArms[0][0], cleanArms[0][1], cleanArms[0][2], cleanArms[1][0], cleanArms[1][1], cleanArms[1][2], equalVar);
        statStr = `t(${df.toFixed(1)}) = ${tStat.toFixed(3)}`;
        pVal = p;
      } else {
        const [fStat, df1, df2, p] = oneWayAnova(cleanArms);
        statStr = `F(${df1},${df2}) = ${fStat.toFixed(3)}`;
        pVal = p;
      }
      ps.push(pVal);
      evaluated.push({ label: r.label || `Row ${idx + 1}`, stat_str: statStr, p_val: pVal, p_str: fmtP(pVal) });
    });

    if (!evaluated.length) return { error: "No valid enabled rows." };
    const [zComb, pOver, pUnder] = stoufferCombine(ps);
    let looInfo = null;
    if (ps.length >= 2) {
      let worst = 0;
      for (let i = 1; i < ps.length; i++) if (Math.abs(ps[i] - 0.5) > Math.abs(ps[worst] - 0.5)) worst = i;
      const [zL, poL, puL] = stoufferCombine(ps.filter((_, i) => i !== worst));
      looInfo = { dropped: evaluated[worst].label, z: roundTo(zL, 3), p_over_str: fmtP(poL), p_under_str: fmtP(puL) };
    }
    return {
      k: evaluated.length,
      stouffer_z: roundTo(zComb, 3),
      p_over_str: fmtP(pOver),
      p_under_str: fmtP(pUnder),
      loo: looInfo,
      rows: evaluated,
    };
  }

  function runCalculatorJS(calcType, payload) {
    switch (calcType) {
      case "count_pct": return calcCountPct(payload || {});
      case "statcheck": return calcStatcheck(payload || {});
      case "ratio_ci": return calcRatioCI(payload || {});
      case "hazard_ratio": return calcHazardRatio(payload || {});
      case "granularity": return calcGranularity(payload || {});
      case "variance_homogeneity": return calcVarianceHomogeneity(payload || {});
      case "carlisle_barnett": return calcCarlisleBarnett(payload || {});
      case "basic": return safeEvalMathExpr((payload || {}).expr);
      default: return { error: `Unknown calculator type: ${calcType}` };
    }
  }

  /* ======================================================================
   * 5. Concise Error Formatter (Mirror of jats_renderer.format_concise_error)
   * ====================================================================== */
  function shortLocation(loc) {
    const s = String(loc || "").trim();
    if (s.startsWith("table:")) {
      const parts = s.split(":");
      const tid = parts[1] || "";
      let extra = "";
      for (const p of parts.slice(2)) {
        if (p.startsWith("row=")) extra += ` r${p.slice(4)}`;
        else if (p.startsWith("col=")) extra += ` c${p.slice(4)}`;
      }
      return [`Table ${tid}${extra}`.trim(), tid || null];
    }
    const map = { abstract: "Abstract", results: "Results", full_text: "Full text", methods: "Methods", discussion: "Discussion" };
    return [map[s.toLowerCase()] || s || "Text", null];
  }

  function formatConciseErrorJS(row) {
    const module = row.module || "";
    const checkName = row.check_name || "";
    const reportedRaw = String(row.reported_value || "").trim();
    const expectedRaw = String(row.expected_value || "").trim();
    const rawText = String(row.raw_text || "").trim();
    const [locLabel, tableId] = shortLocation(row.location || "");

    let details = {};
    if (row.details_json) {
      if (typeof row.details_json === "object") details = row.details_json;
      else {
        try { details = JSON.parse(row.details_json); } catch (_) { details = {}; }
      }
    }

    let errorShort = reportedRaw || rawText;
    let expectedShort = expectedRaw;
    let searchHint = rawText;
    let matchedPmid = null;
    let matchedTable = null;
    let calcPrefill = {};

    if (module === "count_pct") {
      const { n, N, pct, exact_pct } = details;
      if (checkName === "pct_over_100") {
        errorShort = n != null ? `${n}/${N} (${pct}%)` : reportedRaw;
        expectedShort = "≤ 100%";
      } else if (checkName === "numerator_exceeds_denominator") {
        errorShort = n != null ? `${n}/${N} (${pct}%)` : reportedRaw;
        expectedShort = N != null ? `n ≤ ${N}` : expectedRaw;
      } else {
        errorShort = (n != null && pct != null) ? `${n}/${N} (${pct}%)` : reportedRaw;
        expectedShort = exact_pct != null ? `${Number(exact_pct).toFixed(1)}%` : expectedRaw;
      }
      if (rawText.includes(":") && rawText.includes("(arm N=")) {
        const beforeArm = rawText.split("(arm N=")[0].trim();
        const idx = beforeArm.lastIndexOf(":");
        searchHint = (idx >= 0 ? beforeArm.slice(idx + 1).trim() : beforeArm) || beforeArm;
      }
      if (n != null || N != null) calcPrefill = { n, N, pct };
    } else if (module === "statcheck") {
      errorShort = rawText || reportedRaw;
      if (details.p_recalc != null) {
        expectedShort = `p = ${fmtPShort(details.p_recalc)}` + (details.decision_error ? " (decision flip)" : "");
      } else {
        expectedShort = expectedRaw.replace(/\s*\(interval.*\)$/, "");
      }
      const mOp = (reportedRaw || rawText).match(/p\s*([=<>≤≥])/i);
      calcPrefill = {
        stat_type: details.stat_type || "t",
        val: details.val, df1: details.df1, df2: details.df2,
        p_op: mOp ? mOp[1] : "=", p_reported: details.p_reported,
      };
    } else if (module === "ratio_ci") {
      const { est, lo, hi } = details;
      if (checkName === "estimate_outside_ci") {
        errorShort = est != null ? `${est} (${lo}–${hi}) — outside CI` : reportedRaw;
        expectedShort = lo != null ? `Between ${lo} and ${hi}` : expectedRaw;
      } else if (checkName === "ci_bounds_inverted") {
        errorShort = est != null ? `${est} (${lo}–${hi}) — inverted CI` : reportedRaw;
        expectedShort = "lo ≤ est ≤ hi";
      } else if (checkName === "ratio_ci_p_mismatch") {
        errorShort = est != null ? `${est} (${lo}–${hi}), p=${details.p_reported}` : reportedRaw;
        expectedShort = details.p_implied_mid != null ? `Implied p ≈ ${fmtPShort(details.p_implied_mid)}` : expectedRaw;
      } else {
        errorShort = est != null ? `${est} (${lo}–${hi})` : reportedRaw;
        expectedShort = details.geom_mid != null ? `Geometric mid ≈ ${Number(details.geom_mid).toFixed(2)}` : expectedRaw.replace(/\s*\(interval.*\)$/, "");
      }
      const mCi = rawText.match(/\b(90|95|99)\s*%/);
      calcPrefill = { est, lo, hi, ci_level: mCi ? Number(mCi[1]) : 95, p_reported: details.p_reported };
    } else if (module === "granularity") {
      const { mean, sd, n, row_label } = details;
      const kind = checkName.includes("grimmer") ? "GRIMMER" : "GRIM";
      if (mean != null && n != null) {
        const valPart = sd != null ? `${mean} ± ${sd}` : String(mean);
        const lblPart = row_label ? `${row_label}: ` : "";
        errorShort = `${kind} — ${lblPart}${valPart} (N=${n})`;
        expectedShort = `Possible integer mean/SD for N=${n}`;
      }
      if (row_label) searchHint = row_label;
      calcPrefill = { mean, sd, n, items: 1 };
    } else if (module === "variance_homogeneity") {
      const bits = [];
      if (details.median_sd_ratio != null) bits.push(`SD ratio ${Number(details.median_sd_ratio).toFixed(3)}`);
      if (details.exact_3sigfig_sd_matches) bits.push(`${details.exact_3sigfig_sd_matches}/${details.k_independent} exact SD clones`);
      errorShort = bits.length ? bits.join(", ") : reportedRaw;
      expectedShort = details.p_sd_too_similar != null ? `Natural F variance (p = ${fmtPShort(details.p_sd_too_similar)})` : "Natural F variance";
      calcPrefill = { table_id: tableId, pmid: row.pmid };
    } else if (module === "fingerprint") {
      matchedPmid = details.matched_pmid ? String(details.matched_pmid) : null;
      matchedTable = details.matched_table || null;
      errorShort = matchedPmid ? `Clones PMID ${matchedPmid} (${matchedTable || ""}, ${details.n_pairs} pairs)` : reportedRaw;
      expectedShort = "Unique table statistics";
      calcPrefill = {
        matched_pmid: matchedPmid, matched_table: matchedTable,
        signature_preview: details.signature_preview || rawText,
        n_pairs: details.n_pairs, author_jaccard: details.author_jaccard,
      };
    } else if (module === "carlisle_barnett") {
      const dir = checkName.includes("under") ? "Underdispersed" : "Overdispersed";
      const z = details.stouffer_z_conservative;
      const dr = details.dispersion_ratio ?? details.barnett_dispersion_ratio;
      const bits = [dir];
      if (z != null) bits.push(`Z=${Number(z).toFixed(2)}`);
      if (dr != null) bits.push(`ratio=${Number(dr).toFixed(2)}`);
      errorShort = bits.length > 1 ? bits.join(" ") : reportedRaw;
      expectedShort = row.p_value != null ? `Z ≈ 0, ratio ≈ 1.0 (p = ${fmtPShort(row.p_value)})` : "Z ≈ 0, ratio ≈ 1.0";
      calcPrefill = { table_id: tableId, pmid: row.pmid };
    }

    const pdfNeedles = [];
    let pdfTableCue = "";
    const mRawTbl = rawText.match(/\btable\s+(\d+)\b/i);
    if (mRawTbl) pdfTableCue = `Table ${Number(mRawTbl[1])}`;
    else if (tableId) {
      const mEnd = tableId.match(/(\d+)\s*$/);
      if (mEnd && Number(mEnd[1]) <= 50) pdfTableCue = `Table ${Number(mEnd[1])}`;
    }
    const addNeedle = (s) => {
      const t = String(s ?? "").trim();
      if (t.length >= 3 && !pdfNeedles.includes(t)) pdfNeedles.push(t);
    };
    if (module === "count_pct") {
      addNeedle(searchHint);
      if (details.n != null && details.pct != null) {
        addNeedle(`${details.n} (${details.pct}%)`);
        addNeedle(`${details.n} (${details.pct})`);
        addNeedle(`${details.pct}%`);
        addNeedle(`${details.pct}`);
      }
    } else if (module === "statcheck") {
      addNeedle(rawText);
      const preP = rawText.split(/[,;]\s*[pP]\s*[=<>≤≥]/)[0].trim();
      if (preP.length >= 5 && preP !== rawText.trim()) addNeedle(preP);
      if (details.val != null) addNeedle(details.val);
    } else if (module === "ratio_ci") {
      addNeedle(rawText);
      const preP = rawText.split(/[,;]\s*[pP]\s*[=<>≤≥]/)[0].trim();
      if (preP.length >= 8 && preP !== rawText.trim()) addNeedle(preP);
      for (const srcStr of [rawText, reportedRaw]) {
        const s = String(srcStr || "");
        const mRng = s.match(/(?:CI[:\s,]*|[(\[]\s*)(\d+(?:\.\d+)?\s*(?:[-–—−]|to|,)\s*\d+(?:\.\d+)?)(?!\s*%)/i)
          || s.match(/(\d+(?:\.\d+)?\s*(?:[-–—−]|to)\s*\d+(?:\.\d+)?)/i);
        if (mRng) addNeedle(mRng[1]);
      }
      if (details.est != null && details.lo != null && details.hi != null) {
        let decPlaces = 0;
        for (const v of [details.est, details.lo, details.hi]) {
          const sv = String(v);
          if (sv.includes(".")) decPlaces = Math.max(decPlaces, sv.split(".")[1].length);
        }
        if (decPlaces >= 2) {
          addNeedle(`${Number(details.lo).toFixed(decPlaces)}–${Number(details.hi).toFixed(decPlaces)}`);
        }
        addNeedle(`${details.lo}–${details.hi}`);
        addNeedle(`${details.est}`);
      }
    } else if (module === "granularity") {
      if (details.mean != null && details.sd != null) {
        addNeedle(`${details.mean} ± ${details.sd}`);
        addNeedle(`${details.mean} (${details.sd})`);
      }
      addNeedle(details.mean);
      addNeedle(details.row_label);
    } else if (module === "fingerprint") {
      String(details.signature_preview || rawText).split(",").slice(0, 3).forEach(p => {
        const pClean = p.trim();
        addNeedle(pClean);
        if (pClean.includes("±")) {
          const [a, b] = pClean.split("±").map(x => x.trim());
          if (a && b) addNeedle(`${a} (${b})`);
        }
      });
    } else if (module === "carlisle_barnett" || module === "variance_homogeneity") {
      const cap = rawText.replace(/^table\s*\d+\s*[:.\-–—]*\s*/i, "").trim();
      if (pdfTableCue && cap.length >= 8) addNeedle(`${pdfTableCue} ${cap.slice(0, 50)}`);
      if (cap.length >= 12) addNeedle(cap.slice(0, 60));
      if (pdfTableCue) addNeedle(pdfTableCue);
    } else {
      addNeedle(rawText);
    }
    if (pdfTableCue) addNeedle(pdfTableCue);

    return {
      error_short: errorShort,
      expected_short: expectedShort,
      location_label: locLabel,
      table_id: tableId,
      search_hint: searchHint,
      matched_pmid: matchedPmid,
      matched_table: matchedTable,
      calc_prefill: calcPrefill,
      pdf_needles: pdfNeedles,
      pdf_table_cue: pdfTableCue,
    };
  }

  /* ======================================================================
   * 6. Browser JATS XML -> Authentic PMC Article HTML Renderer
   * ====================================================================== */
  function escHtml(s) {
    return String(s ?? "")
      .replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
  }

  function renderInlineNode(node) {
    if (!node) return "";
    if (node.nodeType === 3) return escHtml(node.nodeValue || "");
    if (node.nodeType !== 1) return "";
    const tag = node.localName.toLowerCase();
    const inner = Array.from(node.childNodes).map(renderInlineNode).join("");
    if (tag === "italic" || tag === "em") return `<em>${inner}</em>`;
    if (tag === "bold" || tag === "strong") return `<strong>${inner}</strong>`;
    if (tag === "sup") return `<sup>${inner}</sup>`;
    if (tag === "sub") return `<sub>${inner}</sub>`;
    if (tag === "break") return "<br/>";
    if (tag === "xref") {
      const rt = (node.getAttribute("ref-type") || "").toLowerCase();
      return rt === "bibr" ? `<span class="xref-bibr">${inner}</span>` : `<span class="xref-link">${inner}</span>`;
    }
    return inner;
  }

  function renderTableWrap(tw) {
    const tid = tw.getAttribute("id") || "";
    const labelEl = Array.from(tw.children).find(c => c.localName === "label");
    const capEl = Array.from(tw.children).find(c => c.localName === "caption");
    const labelTxt = labelEl ? (labelEl.textContent || "").trim() : "";
    const capHtml = capEl ? Array.from(capEl.children).map(c => renderInlineNode(c)).join(" ") : "";

    const tbl = tw.querySelector("table");
    let tblHtml = '<div class="jats-table-empty">[Table image only — open PMC link above to view image]</div>';
    if (tbl) {
      const renderRows = (container, isBody) => {
        if (!container) return "";
        const trs = Array.from(container.children).filter(c => c.localName === "tr");
        return trs.map((tr, rIdx) => {
          let colIdx = 0;
          const cells = Array.from(tr.children).filter(c => c.localName === "th" || c.localName === "td").map(cell => {
            const cTag = cell.localName;
            const cs = Math.max(1, parseInt(cell.getAttribute("colspan") || "1", 10) || 1);
            const rs = Math.max(1, parseInt(cell.getAttribute("rowspan") || "1", 10) || 1);
            const attrs = [`data-col="${colIdx}"`];
            if (cs > 1) attrs.push(`colspan="${cs}"`);
            if (rs > 1) attrs.push(`rowspan="${rs}"`);
            colIdx += cs;
            return `<${cTag} ${attrs.join(" ")}>${renderInlineNode(cell)}</${cTag}>`;
          }).join("");
          return isBody ? `<tr data-row="${rIdx}">${cells}</tr>` : `<tr>${cells}</tr>`;
        }).join("");
      };
      const thead = tbl.querySelector("thead");
      const tbodies = Array.from(tbl.children).filter(c => c.localName === "tbody");
      const directTrs = Array.from(tbl.children).filter(c => c.localName === "tr");
      let bodyHtml = tbodies.length ? tbodies.map(tb => renderRows(tb, true)).join("") : "";
      if (!bodyHtml && directTrs.length) bodyHtml = renderRows(tbl, true);
      tblHtml = `<div class="jats-table-scroll"><table class="jats-table">${thead ? `<thead>${renderRows(thead, false)}</thead>` : ""}<tbody>${bodyHtml}</tbody></table></div>`;
    }
    const footEl = Array.from(tw.children).find(c => c.localName === "table-wrap-foot");
    const footHtml = footEl ? `<div class="jats-table-foot">${renderInlineNode(footEl)}</div>` : "";
    return `<div class="jats-table-wrap" data-table-id="${escHtml(tid)}"><div class="jats-table-header"><span class="jats-table-label">${escHtml(labelTxt)}</span> ${capHtml}</div>${tblHtml}${footHtml}</div>`;
  }

  function renderBlocks(el, depth, seenTables) {
    if (!el) return "";
    const out = [];
    for (const child of Array.from(el.children)) {
      const tag = child.localName.toLowerCase();
      if (tag === "title") {
        const h = Math.min(4, Math.max(2, depth));
        out.push(`<h${h} class="jats-h${h}">${renderInlineNode(child)}</h${h}>`);
      } else if (tag === "p") {
        out.push(`<p>${renderInlineNode(child)}</p>`);
      } else if (tag === "sec") {
        out.push(`<section class="jats-sec">${renderBlocks(child, depth + 1, seenTables)}</section>`);
      } else if (tag === "table-wrap") {
        if (!seenTables.has(child)) { seenTables.add(child); out.push(renderTableWrap(child)); }
      } else if (tag === "table-wrap-group") {
        for (const tw of Array.from(child.children)) {
          if (tw.localName === "table-wrap" && !seenTables.has(tw)) { seenTables.add(tw); out.push(renderTableWrap(tw)); }
        }
      } else if (tag === "list") {
        const items = Array.from(child.children).filter(c => c.localName === "list-item")
          .map(li => `<li>${renderBlocks(li, depth + 1, seenTables) || renderInlineNode(li)}</li>`).join("");
        out.push(`<ul>${items}</ul>`);
      } else if (tag === "fig") {
        const lbl = child.querySelector("label")?.textContent?.trim() || "Figure";
        const cap = child.querySelector("caption")?.textContent?.trim() || "";
        out.push(`<div class="jats-fig"><strong>${escHtml(lbl)}:</strong> ${escHtml(cap)}</div>`);
      } else if (tag === "boxed-text" || tag === "disp-quote") {
        out.push(`<div class="jats-box">${renderBlocks(child, depth + 1, seenTables)}</div>`);
      }
    }
    return out.join("");
  }

  function renderJatsXmlToHtmlJS(xmlText) {
    const doc = new DOMParser().parseFromString(xmlText, "application/xml");
    if (doc.querySelector("parsererror")) throw new Error("Invalid JATS XML");
    const art = doc.querySelector("article") || doc.documentElement;
    const titleEl = art.querySelector("article-meta title-group article-title");
    const titleHtml = titleEl ? renderInlineNode(titleEl) : "";
    const titlePlain = titleEl ? (titleEl.textContent || "").replace(/\s+/g, " ").trim() : "";
    const journal = (art.querySelector("journal-meta journal-title")?.textContent || "").trim();
    const pubDateEl = art.querySelector("article-meta pub-date");
    const year = (pubDateEl?.querySelector("year")?.textContent || "").trim();
    const month = (pubDateEl?.querySelector("month")?.textContent || "").trim();
    const pubDate = month && year ? `${year}-${month.padStart(2, "0")}` : year;
    const doiEl = Array.from(art.querySelectorAll("article-meta article-id")).find(x => x.getAttribute("pub-id-type") === "doi");
    const doi = (doiEl?.textContent || "").trim();
    const authors = Array.from(art.querySelectorAll("article-meta contrib-group contrib[contrib-type='author']")).map(c => {
      const sn = (c.querySelector("name surname")?.textContent || "").trim();
      const gn = (c.querySelector("name given-names")?.textContent || "").trim();
      return sn ? (gn ? `${gn} ${sn}` : sn) : "";
    }).filter(Boolean);

    const seenTables = new Set();
    const absParts = [];
    for (const ab of Array.from(art.querySelectorAll("article-meta abstract"))) {
      const at = (ab.getAttribute("abstract-type") || "").toLowerCase();
      if (["graphical", "toc", "teaser"].includes(at)) continue;
      const h = renderBlocks(ab, 3, seenTables);
      if (h.trim()) absParts.push(h);
    }
    const bodyEl = Array.from(art.children).find(c => c.localName === "body");
    const bodyHtml = bodyEl ? renderBlocks(bodyEl, 2, seenTables) : "";

    const floatsTables = [];
    for (const tw of Array.from(art.querySelectorAll("table-wrap"))) {
      if (!seenTables.has(tw)) { seenTables.add(tw); floatsTables.push(renderTableWrap(tw)); }
    }
    const parts = [];
    if (absParts.length) parts.push(`<section class="jats-sec jats-abstract"><h2 class="jats-h2">Abstract</h2>${absParts.join("")}</section>`);
    if (bodyHtml) parts.push(bodyHtml);
    if (floatsTables.length) parts.push(`<section class="jats-sec jats-floats"><h2 class="jats-h2">Tables</h2>${floatsTables.join("")}</section>`);

    return {
      title_html: titleHtml || escHtml(titlePlain),
      title_plain: titlePlain,
      journal, year, pub_date: pubDate, doi, authors,
      html: parts.join(""),
      has_full_text: Boolean(bodyHtml.trim() || floatsTables.length),
      table_count: seenTables.size,
    };
  }

  function renderPubmedXmlFallbackJS(xmlText) {
    const doc = new DOMParser().parseFromString(xmlText, "application/xml");
    const art = doc.querySelector("PubmedArticle");
    if (!art) return null;
    const titlePlain = (art.querySelector("ArticleTitle")?.textContent || "").replace(/\s+/g, " ").trim();
    const journal = (art.querySelector("Journal Title")?.textContent || "").trim();
    const year = (art.querySelector("JournalIssue PubDate Year")?.textContent || "").trim();
    const absBlocks = Array.from(art.querySelectorAll("Abstract AbstractText")).map(ab => {
      const lbl = ab.getAttribute("Label") || "";
      const txt = (ab.textContent || "").trim();
      return txt ? `<p>${lbl ? `<strong>${escHtml(lbl)}:</strong> ` : ""}${escHtml(txt)}</p>` : "";
    }).filter(Boolean);
    return {
      title_html: escHtml(titlePlain),
      title_plain: titlePlain,
      journal, year, pub_date: year, doi: "", authors: [],
      html: '<div class="jats-notice">PMC Open Access full-text XML is unavailable; showing PubMed abstract. Use the PMC link above to view the full article.</div>' +
        `<section class="jats-sec jats-abstract"><h2 class="jats-h2">Abstract</h2>${absBlocks.join("") || "<p>No abstract available.</p>"}</section>`,
      has_full_text: false, table_count: 0,
    };
  }

  async function fetchPaperDirectFromPmc(pmid, pmcid) {
    const normCid = String(pmcid || "").trim().toUpperCase().replace(/[^A-Z0-9]/g, "");
    const cid = normCid ? (normCid.startsWith("PMC") ? normCid : `PMC${normCid}`) : "";

    if (cid) {
      // 1. Official NCBI E-utilities PMC full-text JATS XML (supports CORS *)
      try {
        const r = await fetch(`https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pmc&id=${encodeURIComponent(cid)}&retmode=xml`);
        if (r.ok) {
          const txt = await r.text();
          if (txt.includes("<article")) {
            const parsed = renderJatsXmlToHtmlJS(txt);
            if (parsed.has_full_text || parsed.html) {
              return Object.assign(parsed, { source: "pmc_live", pmid, pmcid: cid });
            }
          }
        }
      } catch (_) {}
      // 2. Europe PMC full-text JATS XML fallback (supports CORS *)
      try {
        const r2 = await fetch(`https://www.ebi.ac.uk/europepmc/webservices/rest/${encodeURIComponent(cid)}/fullTextXML`);
        if (r2.ok) {
          const txt2 = await r2.text();
          if (txt2.includes("<article")) {
            const parsed2 = renderJatsXmlToHtmlJS(txt2);
            return Object.assign(parsed2, { source: "pmc_live", pmid, pmcid: cid });
          }
        }
      } catch (_) {}
    }

    // 3. PubMed abstract fallback
    if (pmid) {
      try {
        const r3 = await fetch(`https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=pubmed&id=${encodeURIComponent(pmid)}&retmode=xml`);
        if (r3.ok) {
          const parsed3 = renderPubmedXmlFallbackJS(await r3.text());
          if (parsed3) return Object.assign(parsed3, { source: "pubmed_abstract", pmid, pmcid: cid });
        }
      } catch (_) {}
    }

    return {
      title_html: escHtml(`PMID ${pmid}`), title_plain: `PMID ${pmid}`,
      journal: "", year: "", pub_date: "", doi: "", authors: [],
      html: '<div class="jats-notice">Could not load full text from PMC. Open the PMC link above.</div>',
      has_full_text: false, table_count: 0, source: "unavailable", pmid, pmcid: cid,
    };
  }

  /* ======================================================================
   * 7. Consensus & Passcode Crypto Helpers
   * ====================================================================== */
  function computeConsensus(r1S, r1R, r2S, r2R, supS, supR, r3S = "unreviewed", r3R = "") {
    const blind = [
      [r1S, r1R],
      [r2S, r2R],
      [r3S, r3R],
    ].filter(([s]) => s === "confirmed" || s === "rejected");
    const uniqueStatuses = new Set(blind.map(([s]) => s));
    const isDis = blind.length >= 2 && uniqueStatuses.size > 1;
    const joinedReasons = blind.map(([, r]) => r).filter(Boolean).join(" | ");

    if (supS === "confirmed" || supS === "rejected") {
      return [supS === "confirmed" ? "adjudicated_confirm" : "adjudicated_reject", supS, supR || (supS === "rejected" ? joinedReasons : ""), isDis];
    }
    if (blind.length >= 2) {
      if (uniqueStatuses.size === 1) {
        const unanimous = blind[0][0];
        return [unanimous === "confirmed" ? "agreed_confirm" : "agreed_reject", unanimous, joinedReasons, false];
      }
      return ["disagreement", "disagreement", "", true];
    }
    if (blind.length === 1) return ["single_reviewed", "pending", "", false];
    return ["unreviewed", "unreviewed", "", false];
  }

  async function sha256Hex(str) {
    if (global.crypto && global.crypto.subtle) {
      const buf = new TextEncoder().encode(str);
      const hash = await global.crypto.subtle.digest("SHA-256", buf);
      return Array.from(new Uint8Array(hash)).map(b => b.toString(16).padStart(2, "0")).join("");
    }
    // Lightweight fallback only if WebCrypto unavailable (non-HTTPS localhost dev)
    let h = 2166136261 >>> 0;
    for (let i = 0; i < str.length; i++) {
      h ^= str.charCodeAt(i);
      h = Math.imul(h, 16777619) >>> 0;
    }
    return "fnv_" + h.toString(16).padStart(8, "0");
  }

  function randomSaltHex() {
    const bytes = new Uint8Array(12);
    if (global.crypto && global.crypto.getRandomValues) global.crypto.getRandomValues(bytes);
    else for (let i = 0; i < bytes.length; i++) bytes[i] = Math.floor(Math.random() * 256);
    return Array.from(bytes).map(b => b.toString(16).padStart(2, "0")).join("");
  }

  async function hashPasscode(pin, salt = null) {
    const s = salt || randomSaltHex();
    const h = await sha256Hex(`rc_xp_v1:${s}:${pin}`);
    return { pin_salt: s, pin_hash: h };
  }

  function utf8ToBase64(str) {
    const bytes = new TextEncoder().encode(str);
    let bin = "";
    const chunk = 0x8000;
    for (let i = 0; i < bytes.length; i += chunk) {
      bin += String.fromCharCode.apply(null, bytes.subarray(i, i + chunk));
    }
    return btoa(bin);
  }

  function base64ToUtf8(b64) {
    const clean = String(b64 || "").replace(/\s+/g, "");
    const bin = atob(clean);
    const bytes = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
    return new TextDecoder("utf-8").decode(bytes);
  }

  /* ======================================================================
   * 8. GitHub Private Repository Backend (100% GitHub-Hosted Database)
   * ====================================================================== */
  class GitHubRepoBackend {
    constructor(repoFullName, token) {
      this.repo = String(repoFullName || "").trim().replace(/^https?:\/\/github\.com\//i, "").replace(/\.git$/i, "").replace(/^\/+|\/+$/g, "");
      this.token = String(token || "").trim();
      this.accounts = null;       // [{username, role, display_name, email, pin_salt, pin_hash}]
      this.accountsSha = null;
      this.googleClientId = "";
      this.requireGoogle = false;
      this.bundle = null;         // {items: [...], table_rows: [...], module_totals: {...}}
      this.bundleSha = null;
      this.verdicts = { reviewer1: {}, reviewer2: {}, reviewer3: {}, supervisor: {} };
      this.verdictShas = { reviewer1: null, reviewer2: null, reviewer3: null, supervisor: null };
      this.pdfIndex = null;       // Map<filename, sha> cached from /contents/pdfs
      this.currentUser = null;
      this._writeQueue = Promise.resolve();
    }

    _headers(extra = {}) {
      const h = Object.assign({
        Accept: "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
      }, extra);
      if (this.token) h["Authorization"] = `Bearer ${this.token}`;
      return h;
    }

    async _ghFetch(path, opts = {}) {
      const url = `https://api.github.com/repos/${this.repo}${path}`;
      const resp = await fetch(url, Object.assign({ cache: "no-store", headers: this._headers(opts.headers) }, opts, { headers: this._headers(opts.headers) }));
      return resp;
    }

    async verifyRepoAccess() {
      if (!this.repo || !this.repo.includes("/")) throw new Error("Enter repo as owner/repo (e.g. budnitzjacob-design/statcheck-data).");
      if (!this.token) throw new Error("Enter your GitHub Personal Access Token.");
      const r = await this._ghFetch("");
      if (r.status === 401) throw new Error("GitHub token rejected (401). Check your PAT.");
      if (r.status === 404) throw new Error(`Repository '${this.repo}' not found or token lacks access.`);
      if (!r.ok) throw new Error(`GitHub API error (HTTP ${r.status}).`);
      const info = await r.json();
      return { full_name: info.full_name, private: Boolean(info.private), default_branch: info.default_branch || "main" };
    }

    async _readJsonFile(filePath, defaultObj = null) {
      const r = await this._ghFetch(`/contents/${filePath}`);
      if (r.status === 404) return { exists: false, data: defaultObj, sha: null };
      if (!r.ok) throw new Error(`Failed to read ${filePath} (HTTP ${r.status})`);
      const meta = await r.json();
      let text = "";
      if (meta.content) {
        text = base64ToUtf8(meta.content);
      } else if (meta.sha) {
        // Large files (>1 MB) use Git Blobs API
        const br = await this._ghFetch(`/git/blobs/${meta.sha}`);
        if (!br.ok) throw new Error(`Failed to read blob for ${filePath} (HTTP ${br.status})`);
        const bmeta = await br.json();
        text = base64ToUtf8(bmeta.content);
      }
      return { exists: true, data: JSON.parse(text || "null") ?? defaultObj, sha: meta.sha };
    }

    async _writeJsonFile(filePath, obj, message, knownSha = null) {
      const bodyObj = {
        message,
        content: utf8ToBase64(JSON.stringify(obj, null, 2)),
      };
      if (knownSha) bodyObj.sha = knownSha;
      const r = await this._ghFetch(`/contents/${filePath}`, {
        method: "PUT",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify(bodyObj),
      });
      if (!r.ok) {
        const err = await r.json().catch(() => ({}));
        const e = new Error(err.message || `GitHub write failed (HTTP ${r.status})`);
        e.status = r.status;
        throw e;
      }
      const res = await r.json();
      return res.content?.sha || null;
    }

    async loadAccounts() {
      const res = await this._readJsonFile("config/accounts.json", null);
      if (!res.exists || !res.data || !Array.isArray(res.data.users)) {
        return { initialized: false, users: [], google_client_id: "", require_google: false };
      }
      this.accounts = res.data.users;
      this.accountsSha = res.sha;
      this.googleClientId = String(res.data.google_client_id || "").trim();
      this.requireGoogle = Boolean(res.data.require_google);
      return {
        initialized: true,
        google_client_id: this.googleClientId,
        require_google: this.requireGoogle,
        users: this.accounts.map(u => ({ username: u.username, role: u.role, display_name: u.display_name })),
      };
    }

    async initializeEmptyRepo() {
      const users = [];
      for (const spec of DEFAULT_USERS_SPEC) {
        const { pin_salt, pin_hash } = await hashPasscode(spec.default_pin);
        users.push({ username: spec.username, role: spec.role, display_name: spec.display_name, email: "", pin_salt, pin_hash });
      }
      const accExisting = await this._readJsonFile("config/accounts.json", null);
      this.accountsSha = await this._writeJsonFile(
        "config/accounts.json",
        { schema_version: 1, google_client_id: "", require_google: false, users },
        "Initialize Statcheck accounts",
        accExisting.sha
      );
      this.accounts = users;
      this.googleClientId = "";
      this.requireGoogle = false;

      const bExisting = await this._readJsonFile("data/sample_bundle.json", null);
      if (!bExisting.exists) {
        const emptyBundle = { schema_version: 1, module_totals: {}, items: [], table_rows: [] };
        this.bundleSha = await this._writeJsonFile("data/sample_bundle.json", emptyBundle, "Initialize empty sample queue (0 items)", null);
        this.bundle = emptyBundle;
      }
      for (const role of ["reviewer1", "reviewer2", "reviewer3", "supervisor"]) {
        const vPath = `data/verdicts_${role}.json`;
        const vEx = await this._readJsonFile(vPath, null);
        if (!vEx.exists) {
          this.verdictShas[role] = await this._writeJsonFile(vPath, {}, `Initialize empty ${role} verdicts`, null);
          this.verdicts[role] = {};
        }
      }
      return { ok: true, users: this.accounts.map(u => ({ username: u.username, role: u.role, display_name: u.display_name })) };
    }

    async login(username, passcode) {
      if (!this.accounts) await this.loadAccounts();
      const u = (this.accounts || []).find(x => x.username === username);
      if (!u) throw new Error("Incorrect username or passcode.");
      if (this.requireGoogle && this.googleClientId && u.role !== "admin") {
        throw new Error("Passcode login is disabled for reviewers — please use Sign in with Google.");
      }
      const { pin_hash } = await hashPasscode(passcode, u.pin_salt);
      if (pin_hash !== u.pin_hash) throw new Error("Incorrect username or passcode.");
      this.currentUser = { username: u.username, role: u.role, display_name: u.display_name, email: u.email || "" };
      await this.syncDataForRole(u.role);
      return { ok: true, user: this.currentUser };
    }

    async verifyGoogleIdToken(idToken) {
      if (!this.accounts) await this.loadAccounts();
      if (!this.googleClientId) throw new Error("Google Sign-In is not configured yet.");
      if (!idToken) throw new Error("Missing Google credential token.");
      const r = await fetch(`https://oauth2.googleapis.com/tokeninfo?id_token=${encodeURIComponent(idToken)}`, { cache: "no-store" });
      if (!r.ok) throw new Error("Google could not verify your sign-in token. Please try again.");
      const info = await r.json();
      if (String(info.aud || "") !== this.googleClientId) {
        throw new Error("Google token audience mismatch (check Client ID).");
      }
      const iss = String(info.iss || "");
      if (iss !== "https://accounts.google.com" && iss !== "accounts.google.com") {
        throw new Error("Invalid Google token issuer.");
      }
      const verified = info.email_verified === true || String(info.email_verified).toLowerCase() === "true";
      const email = String(info.email || "").trim().toLowerCase();
      if (!verified || !email) throw new Error("Google account email is not verified.");
      if (info.exp && Number(info.exp) * 1000 < Date.now() - 30000) {
        throw new Error("Google sign-in token expired. Please try again.");
      }
      const matched = (this.accounts || []).filter(u => String(u.email || "").trim().toLowerCase() === email);
      if (!matched.length) {
        throw new Error(`Access denied: ${email} is not on the authorized reviewer allowlist.`);
      }
      return {
        email,
        name: String(info.name || ""),
        matched_users: matched.map(u => ({ username: u.username, role: u.role, display_name: u.display_name, email: u.email || "" })),
      };
    }

    async loginWithGoogle(idToken, chosenUsername = null) {
      const v = await this.verifyGoogleIdToken(idToken);
      let target = null;
      if (v.matched_users.length === 1) {
        target = v.matched_users[0];
      } else if (chosenUsername) {
        target = v.matched_users.find(u => u.username === chosenUsername) || null;
      }
      if (!target) {
        return { ok: false, choose_role: true, email: v.email, matched_users: v.matched_users };
      }
      this.currentUser = target;
      await this.syncDataForRole(target.role);
      return { ok: true, user: this.currentUser };
    }

    logout() {
      this.currentUser = null;
      this.verdicts = { reviewer1: {}, reviewer2: {}, reviewer3: {}, supervisor: {} };
    }

    async syncDataForRole(role) {
      const bRes = await this._readJsonFile("data/sample_bundle.json", { items: [], table_rows: [], module_totals: {} });
      this.bundle = bRes.data || { items: [], table_rows: [], module_totals: {} };
      this.bundleSha = bRes.sha;
      // Assign stable numeric ids & positions if missing
      const posByMod = {};
      (this.bundle.items || []).forEach((it, idx) => {
        if (it.id == null) it.id = Number(it.check_id || (idx + 1));
        if (!it.position) {
          posByMod[it.module] = (posByMod[it.module] || 0) + 1;
          it.position = posByMod[it.module];
        }
      });

      // STRICT BLINDING: Blind reviewers ONLY fetch their own verdict file!
      const rolesToFetch = BLIND_ROLES.has(role)
        ? [role]
        : ["reviewer1", "reviewer2", "reviewer3", "supervisor"];

      await Promise.all(rolesToFetch.map(async (r) => {
        const res = await this._readJsonFile(`data/verdicts_${r}.json`, {});
        this.verdicts[r] = res.data || {};
        this.verdictShas[r] = res.sha;
      }));
    }

    _displayNamesMap() {
      const m = {};
      (this.accounts || []).forEach(u => { m[u.role] = u.display_name; });
      return m;
    }

    getSummary(role) {
      const items = this.bundle?.items || [];
      const totalsMap = this.bundle?.module_totals || {};
      const names = this._displayNamesMap();

      if (BLIND_ROLES.has(role)) {
        const vMap = this.verdicts[role] || {};
        const byMod = {};
        for (const [k] of MODULE_CATALOG) byMod[k] = { sample_total: 0, confirmed: 0, rejected: 0 };
        for (const it of items) {
          if (!byMod[it.module]) continue;
          byMod[it.module].sample_total += 1;
          const v = vMap[String(it.id)];
          if (v?.status === "confirmed") byMod[it.module].confirmed += 1;
          else if (v?.status === "rejected") byMod[it.module].rejected += 1;
        }
        let totS = 0, totC = 0, totR = 0;
        const modules = MODULE_CATALOG.map(([k, label]) => {
          const st = byMod[k];
          const checked = st.confirmed + st.rejected;
          totS += st.sample_total; totC += st.confirmed; totR += st.rejected;
          return {
            key: k, label, total_in_db: totalsMap[k] || 0,
            sample_total: st.sample_total, checked, outstanding: Math.max(0, st.sample_total - checked),
            confirmed: st.confirmed, rejected: st.rejected,
            confirm_rate: checked > 0 ? roundTo(100 * st.confirmed / checked, 1) : null,
            wilson_ci: wilsonCI(st.confirmed, checked),
          };
        });
        const totChk = totC + totR;
        return {
          reviewer: role, blind_mode: true, has_main_db: false, reviewer_names: names, modules,
          overall: {
            sample_total: totS, checked: totChk, outstanding: Math.max(0, totS - totChk),
            confirmed: totC, rejected: totR,
            confirm_rate: totChk > 0 ? roundTo(100 * totC / totChk, 1) : null,
            wilson_ci: wilsonCI(totC, totChk),
          },
        };
      }

      // Supervisor / Admin consensus view
      const v1 = this.verdicts.reviewer1 || {};
      const v2 = this.verdicts.reviewer2 || {};
      const v3 = this.verdicts.reviewer3 || {};
      const vs = this.verdicts.supervisor || {};
      const perMod = {};
      for (const [k] of MODULE_CATALOG) {
        perMod[k] = {
          sample_total: 0,
          r1_checked: 0, r1_confirmed: 0, r1_rejected: 0,
          r2_checked: 0, r2_confirmed: 0, r2_rejected: 0,
          r3_checked: 0, r3_confirmed: 0, r3_rejected: 0,
          both_reviewed: 0, agreed_multi: 0,
          cc: 0, cr: 0, rc: 0, rr: 0, disagreements: 0, resolved: 0,
          pending_adjudication: 0, sup_confirmed: 0, sup_rejected: 0,
          final_confirmed: 0, final_rejected: 0,
        };
      }
      for (const it of items) {
        const m = perMod[it.module];
        if (!m) continue;
        m.sample_total += 1;
        const r1 = v1[String(it.id)]?.status || "unreviewed";
        const r2 = v2[String(it.id)]?.status || "unreviewed";
        const r3 = v3[String(it.id)]?.status || "unreviewed";
        const sup = vs[String(it.id)]?.status || "unreviewed";
        if (r1 === "confirmed") { m.r1_checked++; m.r1_confirmed++; }
        else if (r1 === "rejected") { m.r1_checked++; m.r1_rejected++; }
        if (r2 === "confirmed") { m.r2_checked++; m.r2_confirmed++; }
        else if (r2 === "rejected") { m.r2_checked++; m.r2_rejected++; }
        if (r3 === "confirmed") { m.r3_checked++; m.r3_confirmed++; }
        else if (r3 === "rejected") { m.r3_checked++; m.r3_rejected++; }
        if (sup === "confirmed") m.sup_confirmed++;
        else if (sup === "rejected") m.sup_rejected++;

        const blindDone = [r1, r2, r3].filter(s => s === "confirmed" || s === "rejected");
        if (blindDone.length >= 2) {
          m.both_reviewed++;
          if (new Set(blindDone).size === 1) m.agreed_multi++;
        }
        const r1d = r1 === "confirmed" || r1 === "rejected";
        const r2d = r2 === "confirmed" || r2 === "rejected";
        if (r1d && r2d) {
          if (r1 === "confirmed" && r2 === "confirmed") m.cc++;
          else if (r1 === "confirmed" && r2 === "rejected") m.cr++;
          else if (r1 === "rejected" && r2 === "confirmed") m.rc++;
          else if (r1 === "rejected" && r2 === "rejected") m.rr++;
        }
        const [, finalV, , isDis] = computeConsensus(r1, "", r2, "", sup, "", r3, "");
        if (isDis) {
          m.disagreements++;
          if (sup === "confirmed" || sup === "rejected") m.resolved++;
          else m.pending_adjudication++;
        }
        if (finalV === "confirmed") m.final_confirmed++;
        else if (finalV === "rejected") m.final_rejected++;
      }

      const ov = {};
      Object.keys(perMod[MODULE_CATALOG[0][0]]).forEach(k => { ov[k] = 0; });
      const modules = MODULE_CATALOG.map(([k, label]) => {
        const m = perMod[k];
        Object.keys(ov).forEach(fk => { ov[fk] += m[fk]; });
        const finalTot = m.final_confirmed + m.final_rejected;
        const agreed = m.agreed_multi;
        return {
          key: k, label, total_in_db: totalsMap[k] || 0,
          sample_total: m.sample_total, checked: m.resolved, outstanding: m.pending_adjudication,
          confirmed: m.final_confirmed, rejected: m.final_rejected,
          r1_checked: m.r1_checked, r1_confirmed: m.r1_confirmed, r1_rejected: m.r1_rejected,
          r2_checked: m.r2_checked, r2_confirmed: m.r2_confirmed, r2_rejected: m.r2_rejected,
          r3_checked: m.r3_checked, r3_confirmed: m.r3_confirmed, r3_rejected: m.r3_rejected,
          sup_confirmed: m.sup_confirmed, sup_rejected: m.sup_rejected,
          both_reviewed: m.both_reviewed, agreed, agreed_confirm: m.cc, agreed_reject: m.rr,
          disagreements: m.disagreements, resolved: m.resolved, pending_adjudication: m.pending_adjudication,
          pct_agreement: m.both_reviewed > 0 ? roundTo(100 * agreed / m.both_reviewed, 1) : null,
          kappa: cohensKappa(m.cc, m.cr, m.rc, m.rr),
          confirm_rate: finalTot > 0 ? roundTo(100 * m.final_confirmed / finalTot, 1) : null,
          wilson_ci: wilsonCI(m.final_confirmed, finalTot),
        };
      });
      const ovFinalTot = ov.final_confirmed + ov.final_rejected;
      const ovAgreed = ov.agreed_multi;
      return {
        reviewer: "supervisor", blind_mode: false, has_main_db: false, reviewer_names: names, modules,
        overall: {
          sample_total: ov.sample_total, checked: ov.resolved, outstanding: ov.pending_adjudication,
          confirmed: ov.final_confirmed, rejected: ov.final_rejected,
          r1_checked: ov.r1_checked, r1_confirmed: ov.r1_confirmed, r1_rejected: ov.r1_rejected,
          r2_checked: ov.r2_checked, r2_confirmed: ov.r2_confirmed, r2_rejected: ov.r2_rejected,
          r3_checked: ov.r3_checked, r3_confirmed: ov.r3_confirmed, r3_rejected: ov.r3_rejected,
          sup_confirmed: ov.sup_confirmed, sup_rejected: ov.sup_rejected,
          both_reviewed: ov.both_reviewed, agreed: ovAgreed, agreed_confirm: ov.cc, agreed_reject: ov.rr,
          disagreements: ov.disagreements, resolved: ov.resolved, pending_adjudication: ov.pending_adjudication,
          pct_agreement: ov.both_reviewed > 0 ? roundTo(100 * ovAgreed / ov.both_reviewed, 1) : null,
          kappa: cohensKappa(ov.cc, ov.cr, ov.rc, ov.rr),
          confirm_rate: ovFinalTot > 0 ? roundTo(100 * ov.final_confirmed / ovFinalTot, 1) : null,
          wilson_ci: wilsonCI(ov.final_confirmed, ovFinalTot),
        },
      };
    }

    getModuleItems(modKey, role, filterMode = "all") {
      const items = (this.bundle?.items || []).filter(it => it.module === modKey).sort((a, b) => (a.position || 0) - (b.position || 0));
      const v1 = this.verdicts.reviewer1 || {};
      const v2 = this.verdicts.reviewer2 || {};
      const v3 = this.verdicts.reviewer3 || {};
      const vs = this.verdicts.supervisor || {};
      const out = [];

      for (const raw of items) {
        const d = Object.assign({}, raw, formatConciseErrorJS(raw));
        delete d.details_json;
        const key = String(d.id);
        if (BLIND_ROLES.has(role)) {
          const v = (this.verdicts[role] || {})[key] || {};
          d.status = v.status || "unreviewed";
          d.reject_reason = v.reject_reason || "";
          d.note = v.note || "";
          d.updated_at = v.updated_at || null;
          out.push(d);
        } else {
          const r1 = v1[key] || {}, r2 = v2[key] || {}, r3 = v3[key] || {}, sp = vs[key] || {};
          d.status = sp.status || "unreviewed";
          d.reject_reason = sp.reject_reason || "";
          d.note = sp.note || "";
          d.updated_at = sp.updated_at || null;
          d.r1_status = r1.status || "unreviewed";
          d.r1_reason = r1.reject_reason || "";
          d.r1_note = r1.note || "";
          d.r2_status = r2.status || "unreviewed";
          d.r2_reason = r2.reject_reason || "";
          d.r2_note = r2.note || "";
          d.r3_status = r3.status || "unreviewed";
          d.r3_reason = r3.reject_reason || "";
          d.r3_note = r3.note || "";
          const [code, finalV, , isDis] = computeConsensus(d.r1_status, d.r1_reason, d.r2_status, d.r2_reason, d.status, d.reject_reason, d.r3_status, d.r3_reason);
          d.consensus_code = code;
          d.final_status = finalV;
          d.is_disagreement = isDis;
          if (filterMode === "disagreements" && !isDis) continue;
          if (filterMode === "pending_disagreements" && !(isDis && d.status === "unreviewed")) continue;
          out.push(d);
        }
      }
      return out;
    }

    getTableRows(pmid, tableId) {
      const trs = this.bundle?.table_rows || [];
      const match = trs.find(x => String(x.pmid) === String(pmid) && (!tableId || String(x.table_id) === String(tableId)))
        || trs.find(x => String(x.pmid) === String(pmid));
      return {
        pmid, table_id: tableId || "",
        sd_pairs: match?.sd_pairs || [],
        table1_rows: match?.table1_rows || [],
      };
    }

    async saveVerdict(sampleId, status, rejectReason, role, note = undefined) {
      const cleanReason = status === "rejected" ? String(rejectReason || "").trim() : "";
      const key = String(sampleId);
      if (!this.verdicts[role]) this.verdicts[role] = {};
      const prevNote = (this.verdicts[role][key]?.note || "").trim();
      const cleanNote = note === undefined || note === null ? prevNote : String(note).trim();
      const now = (status !== "unreviewed" || cleanNote) ? new Date().toISOString() : null;
      if (status === "unreviewed" && !cleanNote) delete this.verdicts[role][key];
      else this.verdicts[role][key] = { status, reject_reason: cleanReason, note: cleanNote, updated_at: now };

      // Serialize commits to this role's file with automatic 409 SHA conflict retry
      const persist = async () => {
        const vPath = `data/verdicts_${role}.json`;
        for (let attempt = 0; attempt < 3; attempt++) {
          try {
            this.verdictShas[role] = await this._writeJsonFile(
              vPath,
              this.verdicts[role],
              `${role}: ${status} #${sampleId}`,
              this.verdictShas[role]
            );
            return;
          } catch (err) {
            if (err.status === 409 && attempt < 2) {
              const latest = await this._readJsonFile(vPath, {});
              const merged = Object.assign({}, latest.data || {}, this.verdicts[role]);
              if (status === "unreviewed") delete merged[key];
              this.verdicts[role] = merged;
              this.verdictShas[role] = latest.sha;
              continue;
            }
            throw err;
          }
        }
      };
      this._writeQueue = this._writeQueue.then(persist, persist);
      await this._writeQueue;

      return {
        ok: true, sample_id: sampleId, reviewer: role, status, reject_reason: cleanReason, note: cleanNote, updated_at: now,
        summary: this.getSummary(role),
      };
    }

    async getAdminOverview() {
      await this.syncDataForRole("admin");
      const sup = this.getSummary("supervisor");
      const ov = sup.overall;
      const names = sup.reviewer_names;
      const byId = Object.fromEntries((this.bundle?.items || []).map(it => [String(it.id), it]));

      const lastMap = {};
      const recent = [];
      for (const role of ["reviewer1", "reviewer2", "reviewer3", "supervisor"]) {
        const vm = this.verdicts[role] || {};
        for (const [sid, v] of Object.entries(vm)) {
          if (!v || !v.updated_at || (v.status !== "confirmed" && v.status !== "rejected" && !(v.note || "").trim())) continue;
          if (!lastMap[role] || v.updated_at > lastMap[role]) lastMap[role] = v.updated_at;
          const it = byId[sid];
          if (it) {
            recent.push({
              sample_id: it.id, reviewer: role, reviewer_name: names[role] || role,
              status: v.status, reject_reason: v.reject_reason || "", note: v.note || "", updated_at: v.updated_at,
              module: it.module, module_label: MODULE_LABELS[it.module] || it.module,
              position: it.position, pmid: it.pmid, snippet: String(it.reported_value || it.raw_text || "").slice(0, 70),
            });
          }
        }
      }
      recent.sort((a, b) => (b.updated_at || "").localeCompare(a.updated_at || ""));
      const tot = ov.sample_total;
      const reviewers = [
        {
          username: "reviewer1", role: "reviewer1", display_name: names.reviewer1 || "Reviewer 1",
          checked: ov.r1_checked, total: tot, outstanding: Math.max(0, tot - ov.r1_checked),
          pct_done: tot > 0 ? roundTo(100 * ov.r1_checked / tot, 1) : 0,
          confirmed: ov.r1_confirmed, rejected: ov.r1_rejected,
          ppv: ov.r1_checked > 0 ? roundTo(100 * ov.r1_confirmed / ov.r1_checked, 1) : null,
          last_active: lastMap.reviewer1 || null,
        },
        {
          username: "reviewer2", role: "reviewer2", display_name: names.reviewer2 || "Reviewer 2",
          checked: ov.r2_checked, total: tot, outstanding: Math.max(0, tot - ov.r2_checked),
          pct_done: tot > 0 ? roundTo(100 * ov.r2_checked / tot, 1) : 0,
          confirmed: ov.r2_confirmed, rejected: ov.r2_rejected,
          ppv: ov.r2_checked > 0 ? roundTo(100 * ov.r2_confirmed / ov.r2_checked, 1) : null,
          last_active: lastMap.reviewer2 || null,
        },
        {
          username: "reviewer3", role: "reviewer3", display_name: names.reviewer3 || "Reviewer 3",
          checked: ov.r3_checked, total: tot, outstanding: Math.max(0, tot - ov.r3_checked),
          pct_done: tot > 0 ? roundTo(100 * ov.r3_checked / tot, 1) : 0,
          confirmed: ov.r3_confirmed, rejected: ov.r3_rejected,
          ppv: ov.r3_checked > 0 ? roundTo(100 * ov.r3_confirmed / ov.r3_checked, 1) : null,
          last_active: lastMap.reviewer3 || null,
        },
        {
          username: "supervisor", role: "supervisor", display_name: names.supervisor || "Supervisor",
          checked: ov.resolved, total: ov.disagreements, outstanding: ov.pending_adjudication,
          pct_done: ov.disagreements > 0 ? roundTo(100 * ov.resolved / ov.disagreements, 1) : 100,
          confirmed: ov.sup_confirmed, rejected: ov.sup_rejected,
          ppv: (ov.sup_confirmed + ov.sup_rejected) > 0 ? roundTo(100 * ov.sup_confirmed / (ov.sup_confirmed + ov.sup_rejected), 1) : null,
          last_active: lastMap.supervisor || null,
        },
      ];
      return {
        has_main_db: false, overall: ov, modules: sup.modules, reviewers,
        recent_activity: recent.slice(0, 40),
        google_client_id: this.googleClientId || "",
        require_google: Boolean(this.requireGoogle),
        users: (this.accounts || []).map(u => ({ username: u.username, role: u.role, display_name: u.display_name, email: u.email || "" })),
      };
    }

    getAdminAudit(mod = "ALL", filterMode = "all") {
      const items = (this.bundle?.items || []).filter(it => mod === "ALL" || it.module === mod);
      const v1 = this.verdicts.reviewer1 || {}, v2 = this.verdicts.reviewer2 || {}, v3 = this.verdicts.reviewer3 || {}, vs = this.verdicts.supervisor || {};
      const out = [];
      for (const it of items) {
        const key = String(it.id);
        const r1 = v1[key] || {}, r2 = v2[key] || {}, r3 = v3[key] || {}, sp = vs[key] || {};
        const r1s = r1.status || "unreviewed", r2s = r2.status || "unreviewed", r3s = r3.status || "unreviewed", sps = sp.status || "unreviewed";
        const [code, finalV, , isDis] = computeConsensus(r1s, r1.reject_reason || "", r2s, r2.reject_reason || "", sps, sp.reject_reason || "", r3s, r3.reject_reason || "");
        if (filterMode === "disagreements" && !isDis) continue;
        if (filterMode === "pending_tiebreak" && !(isDis && sps === "unreviewed")) continue;
        if (filterMode === "reviewed" && r1s === "unreviewed" && r2s === "unreviewed" && r3s === "unreviewed") continue;
        if (filterMode === "rejected" && finalV !== "rejected" && r1s !== "rejected" && r2s !== "rejected" && r3s !== "rejected") continue;
        const c = formatConciseErrorJS(it);
        out.push({
          id: it.id, module: it.module, module_label: MODULE_LABELS[it.module] || it.module,
          position: it.position, pmid: it.pmid, pmcid: it.pmcid,
          error_short: c.error_short, expected_short: c.expected_short,
          r1_status: r1s, r1_reason: r1.reject_reason || "", r1_note: r1.note || "",
          r2_status: r2s, r2_reason: r2.reject_reason || "", r2_note: r2.note || "",
          r3_status: r3s, r3_reason: r3.reject_reason || "", r3_note: r3.note || "",
          sup_status: sps, sup_reason: sp.reject_reason || "", sup_note: sp.note || "",
          consensus_code: code, final_status: finalV, is_disagreement: isDis,
        });
      }
      return { items: out };
    }

    async updateGoogleConfig(googleClientId, requireGoogle) {
      const latest = await this._readJsonFile("config/accounts.json", null);
      const users = latest.data?.users || this.accounts || [];
      const cid = String(googleClientId || "").trim();
      const reqG = Boolean(requireGoogle) && Boolean(cid);
      this.accountsSha = await this._writeJsonFile(
        "config/accounts.json",
        { schema_version: 1, google_client_id: cid, require_google: reqG, users },
        "Admin updated Google Sign-In settings",
        latest.sha
      );
      this.accounts = users;
      this.googleClientId = cid;
      this.requireGoogle = reqG;
      return { ok: true, google_client_id: cid, require_google: reqG };
    }

    async updateUserAccount(username, displayName, email, newPasscode) {
      const latest = await this._readJsonFile("config/accounts.json", null);
      const users = latest.data?.users || this.accounts || [];
      const u = users.find(x => x.username === username);
      if (!u) throw new Error("User not found");
      if (displayName && displayName.trim()) u.display_name = displayName.trim().slice(0, 40);
      if (email !== undefined && email !== null) u.email = String(email).trim().toLowerCase().slice(0, 200);
      if (newPasscode && newPasscode.trim()) {
        const { pin_salt, pin_hash } = await hashPasscode(newPasscode.trim());
        u.pin_salt = pin_salt;
        u.pin_hash = pin_hash;
      }
      const cid = latest.data?.google_client_id ?? this.googleClientId ?? "";
      const reqG = Boolean(latest.data?.require_google ?? this.requireGoogle);
      this.accountsSha = await this._writeJsonFile(
        "config/accounts.json",
        { schema_version: 1, google_client_id: cid, require_google: reqG, users },
        `Admin updated account ${username}`,
        latest.sha
      );
      this.accounts = users;
      return { ok: true, user: { username: u.username, role: u.role, display_name: u.display_name, email: u.email || "" } };
    }

    async importBundle(bundleIn, replaceExisting = false) {
      const latest = await this._readJsonFile("data/sample_bundle.json", { schema_version: 1, module_totals: {}, items: [], table_rows: [] });
      const cur = replaceExisting ? { schema_version: 1, module_totals: {}, items: [], table_rows: [] } : (latest.data || { schema_version: 1, module_totals: {}, items: [], table_rows: [] });
      cur.module_totals = Object.assign({}, cur.module_totals || {}, bundleIn.module_totals || {});
      const seenIds = new Set((cur.items || []).map(x => Number(x.check_id || x.id)));
      const maxPos = {};
      (cur.items || []).forEach(x => { maxPos[x.module] = Math.max(maxPos[x.module] || 0, Number(x.position || 0)); });
      let inserted = 0;
      for (const raw of (bundleIn.items || [])) {
        if (!MODULE_LABELS[raw.module]) continue;
        const cid = Number(raw.check_id || raw.id);
        if (seenIds.has(cid)) continue;
        seenIds.add(cid);
        const pos = Number(raw.position) || ((maxPos[raw.module] || 0) + 1);
        maxPos[raw.module] = Math.max(maxPos[raw.module] || 0, pos);
        cur.items.push(Object.assign({}, raw, { id: cid, check_id: cid, position: pos }));
        inserted += 1;
      }
      const trMap = new Map((cur.table_rows || []).map(tr => [`${tr.pmid}:${tr.table_id || ""}`, tr]));
      for (const tr of (bundleIn.table_rows || [])) {
        if (tr.pmid) trMap.set(`${tr.pmid}:${tr.table_id || ""}`, tr);
      }
      cur.table_rows = Array.from(trMap.values());
      this.bundleSha = await this._writeJsonFile("data/sample_bundle.json", cur, `Admin imported ${inserted} review items`, latest.sha);
      this.bundle = cur;
      return { ok: true, inserted, table_rows_loaded: (bundleIn.table_rows || []).length, overview: await this.getAdminOverview() };
    }

    async _loadPdfIndex() {
      if (this.pdfIndex !== null) return this.pdfIndex;
      const map = new Map();
      try {
        const r = await this._ghFetch("/contents/pdfs");
        if (r.ok) {
          const list = await r.json();
          if (Array.isArray(list)) {
            for (const entry of list) {
              if (entry && entry.type === "file" && entry.name && entry.sha) {
                map.set(entry.name, entry.sha);
              }
            }
          }
        }
      } catch (_) {}
      this.pdfIndex = map;
      return map;
    }

    async fetchRepoPdfBytes(pmid, pmcid) {
      const normCid = String(pmcid || "").trim().toUpperCase().replace(/[^A-Z0-9]/g, "");
      const cid = normCid ? (normCid.startsWith("PMC") ? normCid : `PMC${normCid}`) : "";
      const keys = cid ? [`${cid}.pdf`, `PMID_${pmid}.pdf`] : [`PMID_${pmid}.pdf`];
      const idx = await this._loadPdfIndex();
      for (const fname of keys) {
        const sha = idx.get(fname);
        if (!sha) continue;
        // Git Blobs API supports raw PDFs up to 100 MB (Contents API caps at 1 MB)
        const r = await this._ghFetch(`/git/blobs/${sha}`, {
          headers: { Accept: "application/vnd.github.raw" },
        });
        if (r.ok) {
          const buf = await r.arrayBuffer();
          const u8 = new Uint8Array(buf);
          if (u8.length >= 1024 && u8[0] === 0x25 && u8[1] === 0x50 && u8[2] === 0x44 && u8[3] === 0x46) {
            return { available: true, bytes: u8, source: "github_pdf", pmcid: cid || `PMID_${pmid}` };
          }
        }
      }
      return { available: false, pmcid: cid };
    }

    exportCsvText(role) {
      const items = (this.bundle?.items || []).slice().sort((a, b) => (a.module || "").localeCompare(b.module || "") || (a.position || 0) - (b.position || 0));
      const v1 = this.verdicts.reviewer1 || {}, v2 = this.verdicts.reviewer2 || {}, v3 = this.verdicts.reviewer3 || {}, vs = this.verdicts.supervisor || {};
      const escCsv = (v) => {
        const s = String(v ?? "");
        return /[",\n\r]/.test(s) ? `"${s.replace(/"/g, '""')}"` : s;
      };
      const lines = [];
      if (BLIND_ROLES.has(role)) {
        const vm = this.verdicts[role] || {};
        lines.push(["module", "position", "check_id", "pmid", "pmcid", "pub_year", "journal", "location", "reported_value", "expected_value", "reviewer", "status", "reject_reason", "note", "updated_at"].join(","));
        for (const it of items) {
          const v = vm[String(it.id)] || {};
          lines.push([it.module, it.position, it.check_id, it.pmid, it.pmcid, it.pub_year, it.journal, it.location, it.reported_value, it.expected_value, role, v.status || "unreviewed", v.reject_reason || "", v.note || "", v.updated_at || ""].map(escCsv).join(","));
        }
      } else {
        lines.push(["module", "position", "check_id", "pmid", "pmcid", "pub_year", "journal", "location", "reported_value", "expected_value", "r1_status", "r1_reason", "r1_note", "r2_status", "r2_reason", "r2_note", "r3_status", "r3_reason", "r3_note", "supervisor_status", "supervisor_reason", "supervisor_note", "consensus_code", "final_status"].join(","));
        for (const it of items) {
          const r1 = v1[String(it.id)] || {}, r2 = v2[String(it.id)] || {}, r3 = v3[String(it.id)] || {}, sp = vs[String(it.id)] || {};
          const [code, finalV] = computeConsensus(r1.status || "unreviewed", r1.reject_reason || "", r2.status || "unreviewed", r2.reject_reason || "", sp.status || "unreviewed", sp.reject_reason || "", r3.status || "unreviewed", r3.reject_reason || "");
          lines.push([it.module, it.position, it.check_id, it.pmid, it.pmcid, it.pub_year, it.journal, it.location, it.reported_value, it.expected_value, r1.status || "unreviewed", r1.reject_reason || "", r1.note || "", r2.status || "unreviewed", r2.reject_reason || "", r2.note || "", r3.status || "unreviewed", r3.reject_reason || "", r3.note || "", sp.status || "unreviewed", sp.reject_reason || "", sp.note || "", code, finalV].map(escCsv).join(","));
        }
      }
      return lines.join("\r\n");
    }
  }

  global.StatcheckEngine = {
    MODULE_CATALOG,
    MODULE_LABELS,
    runCalculatorJS,
    formatConciseErrorJS,
    renderJatsXmlToHtmlJS,
    fetchPaperDirectFromPmc,
    wilsonCI,
    cohensKappa,
    computeConsensus,
    GitHubRepoBackend,
  };
})(typeof window !== "undefined" ? window : globalThis);
