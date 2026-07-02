/**
 * app.js — Four-Bar Coupler Synthesis  (browser frontend)
 *
 * Key fixes over previous version:
 *  1. poseAt() is an EXACT JavaScript port of SynthesisEngine.poseAt()
 *     — same branch-continuity logic, same Newton-Raphson solver
 *  2. Animation uses delta-time  (theta += omega * dt)  so speed is
 *     frame-rate independent
 *  3. previousB is maintained across frames → correct branch tracking
 *  4. Curve regenerated locally when tuning sliders change
 *  5. Full parameter tuning panel: g, a, b, c, ux, uy, x0, y0, gamma
 *  6. Rendering order matches the Swing GUI exactly
 *  7. GET /pose is used ONLY for debugging; animation runs from local JS
 */

'use strict';

// ═══════════════════════════════════════════════════════════════════════
//  CONFIG
// ═══════════════════════════════════════════════════════════════════════

const API = 'http://localhost:8080';

// ═══════════════════════════════════════════════════════════════════════
//  STATE
// ═══════════════════════════════════════════════════════════════════════

let nPoints       = 4;
let userPoints    = [];     // [{x, y}, …]
let allResults    = [];     // raw backend responses
let activeMechIdx = 0;

// Tuning deltas (applied on top of solver result, not stored back)
const tuning = { g:0, a:0, b:0, c:0, ux:0, uy:0, x0:0, y0:0, gamma:0 };

// "Display mechanism" — base result + tuning applied
let displayMech  = null;   // {g,a,b,c,ux,uy,x0,y0,gamma}
let displayCurve = [];     // [{x,y}, …] recomputed locally when tuning

// Animation
let playing      = true;
let animTheta    = 0;
let animOmega    = 0.025;       // radians / second base (scaled by speed slider)
let animPrevB    = null;        // world-frame B point from previous frame → branch continuity
let animPose     = null;        // current pose
let trail        = [];
const MAX_TRAIL  = 1600;
let lastFrameTime = null;

// Viewport
let viewScale = 1.0;
let viewOX    = 0;
let viewOY    = 0;

// Pan / drag
let panning   = false;
let panStart  = null;
let panOrigin = null;
let dragIdx   = -1;

// Speed slider factor (0–200 range maps to 0.02x – 4x base omega)
let speedFactor = 1.0;

// Example point sets
const EX4 = [
  [[-60,40],[-20,80],[30,70],[60,20]],
  [[0,80],[50,60],[70,10],[30,-30]],
  [[-80,-20],[-40,60],[40,80],[80,-10]]
];
const EX5 = [
  [[-70,30],[-38,68],[0,82],[38,62],[64,18]],
  [[0,90],[45,70],[70,20],[45,-30],[-10,-40]]
];

// Colour palette
const MECH_COLS = [
  '#00ffe6','#39ff14','#ff1493','#ff6600','#b400ff',
  '#fff000','#008cff','#ff3232','#c8ff00','#00ffa0'
];
const PT_COLS = ['#00ffe6','#fff000','#39ff14','#ff1493','#ff6600'];

// ═══════════════════════════════════════════════════════════════════════
//  CANVAS SETUP  (DPR-correct)
// ═══════════════════════════════════════════════════════════════════════

const canvas = document.getElementById('mechanismCanvas');
const ctx    = canvas.getContext('2d');

function resizeCanvas() {
  const wrap = document.getElementById('canvas-wrap');
  const dpr  = window.devicePixelRatio || 1;
  const cssW = wrap.clientWidth;
  const cssH = wrap.clientHeight;
  const pxW  = Math.round(cssW * dpr);
  const pxH  = Math.round(cssH * dpr);
  if (canvas.width !== pxW || canvas.height !== pxH) {
    canvas.width  = pxW;
    canvas.height = pxH;
    canvas.style.width  = cssW + 'px';
    canvas.style.height = cssH + 'px';
    ctx.setTransform(1,0,0,1,0,0);
    ctx.scale(dpr, dpr);
    if (viewOX === 0 && viewOY === 0) resetView();
  }
  redraw();
}

function resetView() {
  const wrap = document.getElementById('canvas-wrap');
  viewOX = wrap.clientWidth  / 2;
  viewOY = wrap.clientHeight / 2;
  viewScale = Math.min(wrap.clientWidth, wrap.clientHeight) / 400;
}

// World ↔ CSS-pixel
function sx(wx) { return viewOX + wx * viewScale; }
function sy(wy) { return viewOY - wy * viewScale; }
function wx_(cx) { return (cx - viewOX) / viewScale; }
function wy_(cy) { return (viewOY - cy) / viewScale; }

window.addEventListener('resize', resizeCanvas);

// ═══════════════════════════════════════════════════════════════════════
//  EXACT JAVASCRIPT PORT OF SynthesisEngine.poseAt()
//
//  This is the most critical function — it must be bit-for-bit identical
//  to the Java implementation to guarantee P lies on the coupler curve.
//
//  Java source (SynthesisEngine.java lines 445-484):
//    poseAt(Mech m, double th, Pt prevB, Pose out)
// ═══════════════════════════════════════════════════════════════════════

/**
 * Normalise angle to (-π, π].
 * Mirrors Java normaliseAngle().
 */
function normaliseAngle(a) {
  while (a >  Math.PI) a -= 2*Math.PI;
  while (a <= -Math.PI) a += 2*Math.PI;
  return a;
}

/**
 * Local → World coordinate transform.
 * Mirrors Java SynthesisEngine.localToWorld().
 */
function localToWorld(m, px, py) {
  const cg = Math.cos(m.gamma), sg = Math.sin(m.gamma);
  return {
    x: m.x0 + cg*px - sg*py,
    y: m.y0 + sg*px + cg*py
  };
}

/**
 * World → Local coordinate transform.
 * Mirrors Java SynthesisEngine.worldToLocal().
 */
function worldToLocal(m, wx, wy) {
  const cg = Math.cos(m.gamma), sg = Math.sin(m.gamma);
  const dx = wx - m.x0, dy = wy - m.y0;
  return { x: cg*dx + sg*dy, y: -sg*dx + cg*dy };
}

/**
 * Newton-Raphson loop closure solver.
 * Mirrors Java solveLoopAngles().
 * Returns {phi, psi, ok}.
 */
function solveLoopAngles(m, th, phi0, psi0) {
  let phi = phi0, psi = psi0;
  for (let i = 0; i < 24; i++) {
    // f = a·e^{ith} + b·e^{iphi} - (g + c·e^{ipsi})  in complex form
    const Are = m.a*Math.cos(th),  Aim = m.a*Math.sin(th);
    const Bre = m.b*Math.cos(phi), Bim = m.b*Math.sin(phi);
    const Cre = m.c*Math.cos(psi), Cim = m.c*Math.sin(psi);
    const fre = Are + Bre - m.g - Cre;
    const fim = Aim + Bim - Cim;
    const absf = Math.hypot(fre, fim);
    if (absf < 1e-13) return { phi, psi, ok: true };
    const j11 = -m.b*Math.sin(phi), j12 =  m.c*Math.sin(psi);
    const j21 =  m.b*Math.cos(phi), j22 = -m.c*Math.cos(psi);
    const det = j11*j22 - j12*j21;
    if (Math.abs(det) < 1e-14) return { phi, psi, ok: false };
    phi += 0.8*((-fre)*j22 - j12*(-fim)) / det;
    psi += 0.8*(j11*(-fim) - (-fre)*j21) / det;
  }
  // Check residual
  const Are = m.a*Math.cos(th), Aim = m.a*Math.sin(th);
  const Bre = m.b*Math.cos(phi), Bim = m.b*Math.sin(phi);
  const Cre = m.c*Math.cos(psi), Cim = m.c*Math.sin(psi);
  const res = Math.hypot(Are+Bre-m.g-Cre, Aim+Bim-Cim);
  return { phi, psi, ok: res < 1e-8 };
}

/**
 * Compute kinematic pose at crank angle th.
 * prevB = world-frame B from previous frame (null = first frame).
 *
 * Returns {A, B, P, O2, O4, ok} — all in world frame.
 * Exactly mirrors Java poseAt().
 */
function poseAt(m, th, prevB) {
  // Local-frame crank end A
  const ALx = m.a * Math.cos(th);
  const ALy = m.a * Math.sin(th);

  // O4 in local frame
  const O4Lx = m.g, O4Ly = 0.0;

  const dx = O4Lx - ALx, dy = O4Ly - ALy;
  const d  = Math.hypot(dx, dy);

  if (d < 1e-14 || d > m.b + m.c || d < Math.abs(m.b - m.c)) {
    return { ok: false };
  }

  const alpha = (m.b*m.b - m.c*m.c + d*d) / (2.0*d);
  const h     = Math.sqrt(Math.max(0, m.b*m.b - alpha*alpha));
  const midx  = ALx + alpha*dx/d;
  const midy  = ALy + alpha*dy/d;

  // Two candidate B positions (local frame)
  const B1x = midx + h*(-dy/d),  B1y = midy + h*(dx/d);
  const B2x = midx - h*(-dy/d),  B2y = midy - h*(dx/d);

  // Branch selection — mirror Java logic exactly
  let BIx, BIy;
  if (prevB === null || prevB === undefined) {
    // First call: choose B with larger y (Java: B1.y >= B2.y ? B1 : B2)
    if (B1y >= B2y) { BIx = B1x; BIy = B1y; }
    else            { BIx = B2x; BIy = B2y; }
  } else {
    // Use angle from O4 to compare with prevB in local frame
    const prevBL = worldToLocal(m, prevB.x, prevB.y);
    const prevPsi = Math.atan2(prevBL.y - O4Ly, prevBL.x - O4Lx);
    const psi1    = Math.atan2(B1y - O4Ly, B1x - O4Lx);
    const psi2    = Math.atan2(B2y - O4Ly, B2x - O4Lx);
    const d1 = Math.abs(normaliseAngle(psi1 - prevPsi));
    const d2 = Math.abs(normaliseAngle(psi2 - prevPsi));
    if (d1 <= d2) { BIx = B1x; BIy = B1y; }
    else          { BIx = B2x; BIy = B2y; }
  }

  // Coupler angle phi and rocker angle psi
  let phi = Math.atan2(BIy - ALy, BIx - ALx);
  let psi = Math.atan2(BIy - O4Ly, BIx - O4Lx);

  // Refine with Newton-Raphson loop closure
  const la = solveLoopAngles(m, th, phi, psi);
  if (la.ok) { phi = la.phi; psi = la.psi; }

  // Average of two loop solutions for B (Java: zB = (zBa + zBb) * 0.5)
  const zBax = ALx + m.b*Math.cos(phi), zBay = ALy + m.b*Math.sin(phi);
  const zBbx = m.g + m.c*Math.cos(psi), zBby =        m.c*Math.sin(psi);
  const zBx  = (zBax + zBbx) * 0.5;
  const zBy  = (zBay + zBby) * 0.5;

  // Coupler point P (local frame)
  const cp = Math.cos(phi), sp = Math.sin(phi);
  const PLx = ALx + m.ux*cp - m.uy*sp;
  const PLy = ALy + m.ux*sp + m.uy*cp;

  // Transform to world frame
  const A  = localToWorld(m, ALx,  ALy);
  const B  = localToWorld(m, zBx,  zBy);
  const P  = localToWorld(m, PLx,  PLy);
  const O2 = localToWorld(m, 0,    0);
  const O4 = localToWorld(m, m.g,  0);

  return { A, B, P, O2, O4, phi, psi, ok: true };
}

// ═══════════════════════════════════════════════════════════════════════
//  CURVE GENERATION (local — mirrors SynthesisEngine.generateCurve)
//  Used when tuning changes parameters
// ═══════════════════════════════════════════════════════════════════════

function generateCurveLocal(m, nSamples) {
  nSamples = nSamples || 1400;
  const bounds = curveThetaBounds(m);
  const thS = bounds[0], thE = bounds[1];
  const step = (thE - thS) / nSamples;
  const pts = [];
  let prevB = null;
  for (let i = 0; i <= nSamples; i++) {
    const th = thS + i * step;
    const pose = poseAt(m, th, prevB);
    if (pose.ok) {
      pts.push({ x: pose.P.x, y: pose.P.y });
      prevB = pose.B;
    } else {
      pts.push({ x: null, y: null });
      // Don't reset prevB — try to recover branch on next step
    }
  }
  return pts;
}

/**
 * Compute theta bounds for animation.
 * Mirrors Java SynthesisEngine.curveThetaBounds().
 * theta array must be sorted.
 */
function curveThetaBounds(m) {
  if (!m.theta || m.theta.length === 0) return [0, 2*Math.PI];
  const sorted = [...m.theta].sort((a,b) => a-b);
  let lo = sorted[0], hi = sorted[sorted.length-1];
  if (!isFinite(lo) || !isFinite(hi)) return [0, 2*Math.PI];
  if (hi - lo < 2*Math.PI) hi = lo + 2*Math.PI;
  return [lo, hi];
}

// ═══════════════════════════════════════════════════════════════════════
//  TUNING SYSTEM
// ═══════════════════════════════════════════════════════════════════════

/**
 * Apply tuning deltas to the base solver result to produce displayMech.
 * Mirrors Swing InteractiveApp.rebuildDisplay().
 */
function rebuildDisplay() {
  const r = allResults[activeMechIdx];
  if (!r || !r.mech) { displayMech = null; displayCurve = []; return; }

  const base = r.mech;
  // Scale factors mirror Java:  ls = max(1, SCALE_NORM)*0.005
  const scalenorm = estimateScaleNorm();
  const ls = Math.max(1.0, scalenorm) * 0.005;   // link scale
  const ps = Math.max(1.0, scalenorm) * 0.003;   // position scale

  displayMech = {
    g:     Math.max(1e-3, base.g     + tuning.g     * ls),
    a:     Math.max(1e-3, base.a     + tuning.a     * ls),
    b:     Math.max(1e-3, base.b     + tuning.b     * ls),
    c:     Math.max(1e-3, base.c     + tuning.c     * ls),
    ux:    base.ux    + tuning.ux    * ls,
    uy:    base.uy    + tuning.uy    * ls,
    x0:    base.x0    + tuning.x0    * ps,
    y0:    base.y0    + tuning.y0    * ps,
    gamma: base.gamma + tuning.gamma * 0.5 * Math.PI/180,
    theta: base.theta ? [...base.theta] : []
  };

  // Regenerate curve locally so it is always consistent with displayMech
  displayCurve = generateCurveLocal(displayMech);

  // Update readout
  const tuned = Object.values(tuning).some(v => v !== 0);
  const badge = document.getElementById('tuning-active-badge');
  if (badge) badge.style.display = tuned ? 'inline-block' : 'none';
  const ro = document.getElementById('tune-readout');
  if (ro) ro.innerHTML =
    `g=${displayMech.g.toFixed(3)}  a=${displayMech.a.toFixed(3)}<br>` +
    `b=${displayMech.b.toFixed(3)}  c=${displayMech.c.toFixed(3)}<br>` +
    `ux=${displayMech.ux.toFixed(3)}  uy=${displayMech.uy.toFixed(3)}`;

  redraw();
}

function resetTuning() {
  Object.keys(tuning).forEach(k => { tuning[k] = 0; });
  ['g','a','b','c','ux','uy','x0','y0','gamma'].forEach(k => {
    const sl = document.getElementById(`tun-${k}`);
    const vl = document.getElementById(`tval-${k}`);
    if (sl) sl.value = 0;
    if (vl) vl.textContent = k === 'gamma' ? '0°' : '0';
  });
  rebuildDisplay();
}

function onTuneSlider(key, rawVal) {
  const v = parseInt(rawVal, 10);
  tuning[key] = v;
  const vl = document.getElementById(`tval-${key}`);
  if (vl) vl.textContent = (key === 'gamma') ? v + '°' : String(v);
  rebuildDisplay();
  // Reset animation branch when params change to avoid stale prevB
  animPrevB = null;
}

// ═══════════════════════════════════════════════════════════════════════
//  MOUSE / INTERACTION
// ═══════════════════════════════════════════════════════════════════════

canvas.addEventListener('contextmenu', e => {
  e.preventDefault();
  removeNearestPoint(canvasToWorld(e));
});

canvas.addEventListener('mousedown', e => {
  if (e.button === 1 || (e.button === 0 && e.altKey)) {
    panning = true;
    panStart  = { x: e.clientX, y: e.clientY };
    panOrigin = { x: viewOX, y: viewOY };
    canvas.style.cursor = 'grab';
    return;
  }
  if (e.button === 0) {
    const p = canvasToWorld(e);
    dragIdx = nearestPointIdx(p, 12 / viewScale);
    if (dragIdx < 0 && userPoints.length < nPoints) {
      userPoints.push({ x: p.x, y: p.y });
      updatePointInputs(); redraw();
    }
  }
});

canvas.addEventListener('mousemove', e => {
  if (panning && panStart) {
    viewOX = panOrigin.x + (e.clientX - panStart.x);
    viewOY = panOrigin.y + (e.clientY - panStart.y);
    redraw(); return;
  }
  if (dragIdx >= 0) {
    const p = canvasToWorld(e);
    userPoints[dragIdx] = { x: p.x, y: p.y };
    updatePointInputs(); redraw();
  }
});

canvas.addEventListener('mouseup', () => {
  panning = false; panStart = null; dragIdx = -1;
  canvas.style.cursor = 'crosshair';
});

canvas.addEventListener('wheel', e => {
  e.preventDefault();
  const factor = e.deltaY < 0 ? 1.12 : 0.89;
  const rect = canvas.getBoundingClientRect();
  const mx = e.clientX - rect.left, my = e.clientY - rect.top;
  viewOX = mx + (viewOX - mx)*factor;
  viewOY = my + (viewOY - my)*factor;
  viewScale *= factor;
  redraw();
}, { passive: false });

function canvasToWorld(e) {
  const rect = canvas.getBoundingClientRect();
  return { x: wx_(e.clientX - rect.left), y: wy_(e.clientY - rect.top) };
}
function nearestPointIdx(p, tol) {
  let best = -1, bestD = tol;
  userPoints.forEach((pt, i) => {
    const d = Math.hypot(pt.x-p.x, pt.y-p.y);
    if (d < bestD) { bestD = d; best = i; }
  });
  return best;
}
function removeNearestPoint(p) {
  const idx = nearestPointIdx(p, 16/viewScale);
  if (idx >= 0) { userPoints.splice(idx,1); updatePointInputs(); redraw(); }
}

// ═══════════════════════════════════════════════════════════════════════
//  POINT INPUTS
// ═══════════════════════════════════════════════════════════════════════

function buildPointInputs() {
  const container = document.getElementById('point-inputs');
  container.innerHTML = '';
  for (let i = 0; i < nPoints; i++) {
    const row = document.createElement('div');
    row.className = 'pt-row';
    row.innerHTML = `
      <span class="pt-label c${i+1}">C${i+1}</span>
      <input type="number" id="ptx${i}" placeholder="x" step="any" onchange="onPtInput(${i})"/>
      <input type="number" id="pty${i}" placeholder="y" step="any" onchange="onPtInput(${i})"/>
    `;
    container.appendChild(row);
  }
  updatePointInputs();
}

function updatePointInputs() {
  for (let i = 0; i < nPoints; i++) {
    const xi = document.getElementById(`ptx${i}`);
    const yi = document.getElementById(`pty${i}`);
    if (!xi || !yi) continue;
    if (i < userPoints.length) {
      xi.value = userPoints[i].x.toFixed(2);
      yi.value = userPoints[i].y.toFixed(2);
    } else {
      xi.value = ''; yi.value = '';
    }
  }
}

function onPtInput(i) {
  const xi = parseFloat(document.getElementById(`ptx${i}`).value);
  const yi = parseFloat(document.getElementById(`pty${i}`).value);
  if (!isNaN(xi) && !isNaN(yi)) {
    if (i < userPoints.length) userPoints[i] = { x: xi, y: yi };
    else { while (userPoints.length < i) userPoints.push({x:0,y:0}); userPoints.push({x:xi,y:yi}); }
    redraw();
  }
}

function collectPoints() {
  const pts = [];
  for (let i = 0; i < nPoints; i++) {
    const xi = parseFloat(document.getElementById(`ptx${i}`)?.value);
    const yi = parseFloat(document.getElementById(`pty${i}`)?.value);
    if (!isNaN(xi) && !isNaN(yi)) pts.push({ x: xi, y: yi });
  }
  return pts;
}

// ═══════════════════════════════════════════════════════════════════════
//  MODE SWITCHING
// ═══════════════════════════════════════════════════════════════════════

function setMode(n) {
  nPoints = n;
  document.getElementById('btn4pt').style.borderColor = n===4 ? 'var(--cyan)' : 'var(--border2)';
  document.getElementById('btn4pt').style.color       = n===4 ? 'var(--cyan)' : 'var(--text-sec)';
  document.getElementById('btn5pt').style.borderColor = n===5 ? 'var(--cyan)' : 'var(--border2)';
  document.getElementById('btn5pt').style.color       = n===5 ? 'var(--cyan)' : 'var(--text-sec)';
  if (userPoints.length > nPoints) userPoints = userPoints.slice(0, nPoints);
  buildPointInputs();
  buildExampleBadges();
  allResults = []; displayMech = null; displayCurve = [];
  document.getElementById('mech-list').innerHTML = '';
  redraw();
}

function buildExampleBadges() {
  const cont = document.getElementById('example-badges');
  cont.innerHTML = '';
  (nPoints===4 ? EX4 : EX5).forEach((ex, i) => {
    const b = document.createElement('button');
    b.className = 'badge'; b.textContent = `Ex ${i+1}`;
    b.onclick = () => loadExample(ex);
    cont.appendChild(b);
  });
}

function loadExample(ex) {
  userPoints = ex.map(([x,y]) => ({x,y}));
  updatePointInputs();
  autoFitView();
  redraw();
}

function autoFitView() {
  if (userPoints.length === 0) return;
  let xmn=Infinity,xmx=-Infinity,ymn=Infinity,ymx=-Infinity;
  userPoints.forEach(p => { xmn=Math.min(xmn,p.x); xmx=Math.max(xmx,p.x); ymn=Math.min(ymn,p.y); ymx=Math.max(ymx,p.y); });
  const wrap = document.getElementById('canvas-wrap');
  const pad = 80;
  const scx = (wrap.clientWidth  - 2*pad) / Math.max(1, xmx-xmn);
  const scy = (wrap.clientHeight - 2*pad) / Math.max(1, ymx-ymn);
  viewScale = Math.min(scx, scy);
  viewOX = wrap.clientWidth /2 - ((xmx+xmn)/2)*viewScale;
  viewOY = wrap.clientHeight/2 + ((ymx+ymn)/2)*viewScale;
}

// ═══════════════════════════════════════════════════════════════════════
//  BACKEND — SYNTHESIZE
// ═══════════════════════════════════════════════════════════════════════

async function solve() {
  const pts = collectPoints();
  if (pts.length !== nPoints) { setStatus(`Need ${nPoints} points (have ${pts.length})`, 'error'); return; }

  const btn = document.getElementById('solve-btn');
  btn.disabled = true; btn.textContent = '⏳ Computing…';
  setStatus(`Synthesizing ${nPoints}-point problem…`);
  showProgress(true);

  try {
    const resp = await fetch(`${API}/synthesize`, {
      method: 'POST',
      headers: {'Content-Type':'application/json'},
      body: JSON.stringify({ points: pts })
    });
    if (!resp.ok) { const j=await resp.json(); throw new Error(j.error||resp.statusText); }
    const data = await resp.json();
    allResults    = data.mechanisms || [];
    activeMechIdx = 0;
    animPrevB     = null;
    trail         = [];
    buildMechList();
    setActiveMech(0);
    setStatus(`${allResults.length} mechanism(s) found.`);
    if (allResults.length > 0) fitViewToResult(allResults[0], pts);
  } catch(e) {
    setStatus(`Error: ${e.message}`, 'error');
    console.error(e);
  } finally {
    btn.disabled = false; btn.textContent = '▶ SYNTHESIZE';
    showProgress(false);
  }
}

function fitViewToResult(res, inputPts) {
  const allPts = [...(inputPts||userPoints), ...res.curve.filter(p => p.x !== null)];
  if (allPts.length === 0) return;
  let xmn=Infinity,xmx=-Infinity,ymn=Infinity,ymx=-Infinity;
  allPts.forEach(p => { xmn=Math.min(xmn,p.x); xmx=Math.max(xmx,p.x); ymn=Math.min(ymn,p.y); ymx=Math.max(ymx,p.y); });
  const wrap = document.getElementById('canvas-wrap');
  const pad = 70;
  const scx = (wrap.clientWidth  - 2*pad) / Math.max(1, xmx-xmn);
  const scy = (wrap.clientHeight - 2*pad) / Math.max(1, ymx-ymn);
  viewScale = Math.min(scx, scy) * 0.85;
  viewOX = wrap.clientWidth /2 - ((xmx+xmn)/2)*viewScale;
  viewOY = wrap.clientHeight/2 + ((ymx+ymn)/2)*viewScale;
}

// ═══════════════════════════════════════════════════════════════════════
//  MECHANISM LIST
// ═══════════════════════════════════════════════════════════════════════

function buildMechList() {
  const ul = document.getElementById('mech-list');
  ul.innerHTML = '';
  const cnt = document.getElementById('mech-count');
  if (cnt) cnt.textContent = allResults.length > 0 ? `(${allResults.length})` : '';

  allResults.forEach((r, i) => {
    const col = MECH_COLS[i % MECH_COLS.length];
    const li  = document.createElement('li');
    li.dataset.idx = i;
    li.onclick = () => setActiveMech(i);

    const swatch = document.createElement('span');
    swatch.style.cssText = `display:inline-block;width:8px;height:8px;border-radius:50%;background:${col};margin-right:6px;flex-shrink:0;`;

    const txt = document.createElement('span');
    txt.style.overflow = 'hidden';

    const lbl = document.createElement('div');
    lbl.style.cssText = 'font-size:11px;color:var(--text-pri);font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;';
    lbl.textContent = r.label || `Mech ${i+1}`;

    const sub = document.createElement('div');
    sub.style.cssText = 'font-size:10px;color:var(--text-sec);margin-top:2px;font-family:monospace;';
    const rmseStr = (r.rmse !== undefined) ? r.rmse.toExponential(3) : '—';
    const lk = r.links || {};
    sub.textContent = `RMSE ${rmseStr}  |  g=${(lk.g||0).toFixed(2)} a=${(lk.a||0).toFixed(2)} b=${(lk.b||0).toFixed(2)} c=${(lk.c||0).toFixed(2)}`;

    txt.appendChild(lbl); txt.appendChild(sub);
    li.style.cssText = 'display:flex;align-items:center;padding:8px 12px;cursor:pointer;border-left:3px solid transparent;transition:background 0.1s;';
    li.appendChild(swatch); li.appendChild(txt);
    ul.appendChild(li);
  });
}

function setActiveMech(idx) {
  if (idx < 0 || idx >= allResults.length) return;
  activeMechIdx = idx;

  document.querySelectorAll('#mech-list li').forEach((li, i) => {
    const active = i === idx;
    li.style.borderLeftColor = active ? MECH_COLS[i%MECH_COLS.length] : 'transparent';
    li.style.background      = active ? 'var(--surf2)' : '';
  });

  // Reset tuning and animation when switching mechanisms
  resetTuning();       // also calls rebuildDisplay()

  const r = allResults[idx];
  if (r) {
    const bounds = curveThetaBounds(displayMech || r.mech);
    animTheta = bounds[0];
    animPrevB = null;
    trail = [];
  }
  updateTelemetry(null);
  redraw();
}

// ═══════════════════════════════════════════════════════════════════════
//  ANIMATION — delta-time driven, exact kinematics, branch continuity
// ═══════════════════════════════════════════════════════════════════════

function togglePlay() {
  playing = !playing;
  document.getElementById('play-btn').textContent = playing ? '⏸ Pause' : '▶ Play';
  if (playing) lastFrameTime = null; // reset dt on resume
}

function resetAnim() {
  if (!displayMech) return;
  const bounds = curveThetaBounds(displayMech);
  animTheta = bounds[0];
  animPrevB = null;
  trail = [];
  animPose = null;
}

function updateSpeed(v) {
  // Map slider 1-200 → speed factor 0.05×-4×
  speedFactor = Math.pow(v / 50.0, 1.5);
  document.getElementById('speed-label').textContent = `${Math.round(speedFactor*100)}%`;
}

/**
 * Main animation/render loop — called via requestAnimationFrame.
 * Uses delta-time so speed is frame-rate independent.
 */
function animationFrame(timestamp) {
  // ── delta time ──────────────────────────────────────────────────────
  if (lastFrameTime === null) lastFrameTime = timestamp;
  const dt = Math.min((timestamp - lastFrameTime) / 1000.0, 0.05); // cap at 50ms
  lastFrameTime = timestamp;

  // ── advance theta ────────────────────────────────────────────────────
  if (playing && displayMech) {
    const omega = animOmega * speedFactor;   // radians/second
    animTheta += omega * dt;

    const bounds = curveThetaBounds(displayMech);
    if (animTheta > bounds[1]) {
      // Wrap: reset to start and reseed prevB
      animTheta = bounds[0];
      animPrevB = null;
    }

    // ── compute pose via exact local kinematics (no network latency) ──
    const pose = poseAt(displayMech, animTheta, animPrevB);
    if (pose.ok) {
      animPose  = pose;
      animPrevB = pose.B;   // carry B forward for branch continuity
      if (document.getElementById('tog-trail')?.checked) {
        trail.push({ x: pose.P.x, y: pose.P.y });
        if (trail.length > MAX_TRAIL) trail.shift();
      }
      updateTelemetry(pose);
    }
    // If pose not ok (dead-band), keep animPrevB — recover on next step
  }

  redraw();
  requestAnimationFrame(animationFrame);
}

// ═══════════════════════════════════════════════════════════════════════
//  MAIN REDRAW — rendering order mirrors Swing DrawCanvas.paintComponent
// ═══════════════════════════════════════════════════════════════════════

function redraw() {
  const wrap = document.getElementById('canvas-wrap');
  const W = wrap.clientWidth, H = wrap.clientHeight;
  ctx.clearRect(0, 0, W, H);

  // 1. Grid
  drawGrid(W, H);

  // 2. Construction lines (bisectors)
  if (document.getElementById('tog-construct')?.checked) drawConstruction();

  // 3. All inactive coupler curves (faint overlay)
  if (document.getElementById('tog-allcurves')?.checked) {
    allResults.forEach((r, i) => {
      if (i !== activeMechIdx) drawCouplerCurve(r.curve, MECH_COLS[i%MECH_COLS.length], 0.22);
    });
  }

  // 4. Active coupler curve (from displayCurve so it tracks tuning)
  if (displayMech) {
    drawCouplerCurve(displayCurve, MECH_COLS[activeMechIdx%MECH_COLS.length], 1.0);
  } else if (allResults[activeMechIdx]) {
    drawCouplerCurve(allResults[activeMechIdx].curve, MECH_COLS[activeMechIdx%MECH_COLS.length], 1.0);
  }

  // 5. Error markers (fitted positions vs precision points)
  if (document.getElementById('tog-errors')?.checked && allResults[activeMechIdx]) {
    drawFittedPoints(allResults[activeMechIdx]);
  }

  // 6. Precision points
  drawPrecisionPoints();

  // 7. Animation trail + mechanism
  if (animPose && animPose.ok) {
    if (document.getElementById('tog-trail')?.checked) drawTrail();

    // Rendering order: ground link → crank → coupler → follower → coupler triangle → joints
    drawMechanism(animPose);

    if (document.getElementById('tog-velocity')?.checked) drawVelocity();
  }

  // 8. Status hint
  drawStatusHint(W, H);
}

// ═══════════════════════════════════════════════════════════════════════
//  DRAWING FUNCTIONS
// ═══════════════════════════════════════════════════════════════════════

function drawGrid(W, H) {
  // Step in world units, snapped to nice numbers
  const rawStep = 80 / viewScale;
  let step = Math.pow(10, Math.floor(Math.log10(rawStep)));
  for (const ns of [1,2,5,10]) { if (step*ns >= rawStep) { step = step*ns; break; } }

  ctx.save();
  ctx.strokeStyle = '#0f111a'; ctx.lineWidth = 1;
  const x0w = wx_(0), x1w = wx_(W), y1w = wy_(H), y0w = wy_(0);
  for (let x = Math.floor(x0w/step)*step; x <= x1w; x += step) {
    ctx.beginPath(); ctx.moveTo(sx(x),0); ctx.lineTo(sx(x),H); ctx.stroke();
  }
  for (let y = Math.floor(y1w/step)*step; y <= y0w; y += step) {
    ctx.beginPath(); ctx.moveTo(0,sy(y)); ctx.lineTo(W,sy(y)); ctx.stroke();
  }
  // Axes
  ctx.strokeStyle = '#1a1e2e'; ctx.lineWidth = 1.2;
  ctx.beginPath(); ctx.moveTo(viewOX,0); ctx.lineTo(viewOX,H); ctx.stroke();
  ctx.beginPath(); ctx.moveTo(0,viewOY); ctx.lineTo(W,viewOY); ctx.stroke();
  // Tick labels
  ctx.font = '9px monospace'; ctx.fillStyle = '#323a50';
  for (let x = Math.floor(x0w/step)*step; x <= x1w; x += step) {
    if (Math.abs(x) > step*0.05) ctx.fillText(fmtNum(x), sx(x)+2, viewOY-3);
  }
  for (let y = Math.floor(y1w/step)*step; y <= y0w; y += step) {
    if (Math.abs(y) > step*0.05) ctx.fillText(fmtNum(y), viewOX+3, sy(y)-2);
  }
  ctx.restore();
}

function fmtNum(v) {
  if (Math.abs(v) < 1e-9) return '0';
  if (Math.abs(v) >= 10000 || (Math.abs(v) < 0.01 && v !== 0)) return v.toExponential(0);
  return v === Math.round(v) ? String(Math.round(v)) : v.toFixed(1);
}

function drawCouplerCurve(pts, color, alpha) {
  if (!pts || pts.length < 2) return;
  ctx.save();
  // Glow pass
  ctx.strokeStyle = color; ctx.lineWidth = 6; ctx.globalAlpha = alpha * 0.12;
  ctx.lineCap = 'round'; ctx.lineJoin = 'round';
  ctx.beginPath();
  let first = true;
  for (const p of pts) {
    if (p.x === null || p.x === undefined || !isFinite(p.x)) { first = true; continue; }
    if (first) { ctx.moveTo(sx(p.x),sy(p.y)); first = false; } else ctx.lineTo(sx(p.x),sy(p.y));
  }
  ctx.stroke();
  // Main pass
  ctx.strokeStyle = color; ctx.lineWidth = 2; ctx.globalAlpha = alpha;
  ctx.beginPath(); first = true;
  for (const p of pts) {
    if (p.x === null || p.x === undefined || !isFinite(p.x)) { first = true; continue; }
    if (first) { ctx.moveTo(sx(p.x),sy(p.y)); first = false; } else ctx.lineTo(sx(p.x),sy(p.y));
  }
  ctx.stroke();
  ctx.restore();
}

function drawTrail() {
  if (trail.length < 2) return;
  const col = MECH_COLS[activeMechIdx % MECH_COLS.length];
  ctx.save();
  ctx.strokeStyle = col; ctx.lineWidth = 1.5; ctx.globalAlpha = 0.3;
  ctx.lineCap = 'round'; ctx.lineJoin = 'round';
  ctx.beginPath();
  ctx.moveTo(sx(trail[0].x), sy(trail[0].y));
  for (let i = 1; i < trail.length; i++) {
    ctx.lineTo(sx(trail[i].x), sy(trail[i].y));
  }
  ctx.stroke();
  ctx.restore();
}

/**
 * Draw mechanism — order mirrors Swing drawLinkage():
 *   ground link (dashed) → links → coupler triangle → joints → coupler point P
 */
function drawMechanism(pose) {
  const col = MECH_COLS[activeMechIdx % MECH_COLS.length];
  const { A, B, P, O2, O4 } = pose;
  if (!O2 || !O4 || !A || !B || !P) return;

  // Ground link
  ctx.save();
  ctx.strokeStyle = '#2a3050'; ctx.lineWidth = 2;
  ctx.setLineDash([6,5]); ctx.globalAlpha = 0.7;
  drawLinePts(O2, O4);
  ctx.setLineDash([]); ctx.restore();

  // Crank  O2 → A
  drawNeonLink(O2, A, '#ff6600', 3);
  // Coupler A → B
  drawNeonLink(A,  B, col,       2.5);
  // Follower B → O4
  drawNeonLink(B,  O4,'#ff1493', 3);

  // Coupler triangle fill + sides
  if (document.getElementById('tog-triangle')?.checked) {
    ctx.save();
    ctx.fillStyle = col; ctx.globalAlpha = 0.06;
    ctx.beginPath();
    ctx.moveTo(sx(A.x),sy(A.y)); ctx.lineTo(sx(B.x),sy(B.y)); ctx.lineTo(sx(P.x),sy(P.y));
    ctx.closePath(); ctx.fill();
    ctx.strokeStyle = col; ctx.lineWidth = 1.2; ctx.globalAlpha = 0.45;
    ctx.beginPath(); ctx.moveTo(sx(A.x),sy(A.y)); ctx.lineTo(sx(P.x),sy(P.y)); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(sx(B.x),sy(B.y)); ctx.lineTo(sx(P.x),sy(P.y)); ctx.stroke();
    ctx.restore();
  }

  // Ground anchors
  drawGroundAnchor(O2, '#ff6600');
  drawGroundAnchor(O4, '#ff1493');

  // Joints
  drawJoint(O2, '#ff6600', 6);
  drawJoint(O4, '#ff1493', 6);
  drawJoint(A,  col,       5);
  drawJoint(B,  col,       5);

  // Coupler point P — prominent glowing tracer
  const pr = Math.max(6, viewScale * 0.07) + 5;
  const px_ = sx(P.x), py_ = sy(P.y);
  ctx.save();
  ctx.fillStyle = col; ctx.globalAlpha = 0.1;
  ctx.beginPath(); ctx.arc(px_,py_,pr+8,0,2*Math.PI); ctx.fill();
  ctx.globalAlpha = 0.22;
  ctx.beginPath(); ctx.arc(px_,py_,pr+3,0,2*Math.PI); ctx.fill();
  ctx.fillStyle = col; ctx.globalAlpha = 1;
  ctx.beginPath(); ctx.arc(px_,py_,pr,0,2*Math.PI); ctx.fill();
  ctx.strokeStyle='#fff'; ctx.lineWidth=1.5; ctx.globalAlpha=0.9;
  ctx.beginPath(); ctx.arc(px_,py_,pr,0,2*Math.PI); ctx.stroke();
  // Crosshair
  ctx.strokeStyle='rgba(255,255,255,0.4)'; ctx.lineWidth=0.8;
  ctx.beginPath(); ctx.moveTo(px_-pr-5,py_); ctx.lineTo(px_+pr+5,py_); ctx.stroke();
  ctx.beginPath(); ctx.moveTo(px_,py_-pr-5); ctx.lineTo(px_,py_+pr+5); ctx.stroke();
  ctx.restore();
}

function drawNeonLink(p1, p2, color, lw) {
  ctx.save();
  // Glow
  ctx.beginPath(); ctx.moveTo(sx(p1.x),sy(p1.y)); ctx.lineTo(sx(p2.x),sy(p2.y));
  ctx.strokeStyle=color; ctx.lineWidth=lw+6; ctx.globalAlpha=0.12; ctx.lineCap='round'; ctx.stroke();
  // Core
  ctx.beginPath(); ctx.moveTo(sx(p1.x),sy(p1.y)); ctx.lineTo(sx(p2.x),sy(p2.y));
  ctx.strokeStyle=color; ctx.lineWidth=lw; ctx.globalAlpha=1; ctx.stroke();
  ctx.restore();
}

function drawLinePts(p1, p2) {
  ctx.beginPath(); ctx.moveTo(sx(p1.x),sy(p1.y)); ctx.lineTo(sx(p2.x),sy(p2.y)); ctx.stroke();
}

function drawJoint(p, color, r) {
  const cx_=sx(p.x), cy_=sy(p.y);
  ctx.save();
  ctx.fillStyle=color; ctx.globalAlpha=0.2;
  ctx.beginPath(); ctx.arc(cx_,cy_,r+4,0,2*Math.PI); ctx.fill();
  ctx.fillStyle=color; ctx.globalAlpha=1;
  ctx.beginPath(); ctx.arc(cx_,cy_,r,0,2*Math.PI); ctx.fill();
  ctx.strokeStyle='rgba(0,0,0,0.7)'; ctx.lineWidth=1.5; ctx.stroke();
  ctx.restore();
}

function drawGroundAnchor(p, color) {
  const cx_=sx(p.x), cy_=sy(p.y);
  const hw = Math.max(10, viewScale*10);
  ctx.save();
  ctx.strokeStyle=color; ctx.globalAlpha=0.6; ctx.lineWidth=1.5;
  ctx.beginPath(); ctx.moveTo(cx_-hw,cy_+6); ctx.lineTo(cx_+hw,cy_+6); ctx.stroke();
  for (let i=-hw+3; i<=hw-3; i+=6) {
    ctx.beginPath(); ctx.moveTo(cx_+i,cy_+6); ctx.lineTo(cx_+i-4,cy_+12); ctx.stroke();
  }
  ctx.restore();
}

function drawPrecisionPoints() {
  userPoints.forEach((pt, i) => {
    const col = PT_COLS[i % PT_COLS.length];
    const cx_=sx(pt.x), cy_=sy(pt.y);
    ctx.save();
    ctx.fillStyle=col; ctx.globalAlpha=0.08;
    ctx.beginPath(); ctx.arc(cx_,cy_,16,0,2*Math.PI); ctx.fill();
    ctx.globalAlpha=0.18;
    ctx.beginPath(); ctx.arc(cx_,cy_,10,0,2*Math.PI); ctx.fill();
    ctx.fillStyle=col; ctx.globalAlpha=1;
    ctx.beginPath(); ctx.arc(cx_,cy_,6,0,2*Math.PI); ctx.fill();
    ctx.strokeStyle='#fff'; ctx.lineWidth=1.5; ctx.stroke();
    ctx.font='bold 12px sans-serif'; ctx.fillStyle=col; ctx.globalAlpha=1;
    ctx.fillText(`C${i+1}`, cx_+10, cy_-6);
    ctx.font='9px monospace'; ctx.globalAlpha=0.65;
    ctx.fillText(`(${pt.x.toFixed(1)}, ${pt.y.toFixed(1)})`, cx_+10, cy_+7);
    ctx.restore();
  });
}

function drawFittedPoints(r) {
  if (!r || !r.fitted) return;
  userPoints.forEach((pt, i) => {
    if (i >= r.fitted.length) return;
    const f = r.fitted[i];
    if (!f || f.x === null || f.x === undefined) return;
    ctx.save();
    ctx.beginPath(); ctx.moveTo(sx(pt.x),sy(pt.y)); ctx.lineTo(sx(f.x),sy(f.y));
    ctx.strokeStyle='#fff000'; ctx.globalAlpha=0.35; ctx.lineWidth=1;
    ctx.setLineDash([4,3]); ctx.stroke(); ctx.setLineDash([]);
    ctx.beginPath(); ctx.arc(sx(f.x),sy(f.y),4,0,2*Math.PI);
    ctx.fillStyle='#ff6600'; ctx.globalAlpha=1; ctx.fill();
    const err = Math.hypot(f.x-pt.x, f.y-pt.y);
    const ec = err<0.01 ? '#39ff14' : err<0.5 ? '#fff000' : '#ff3232';
    ctx.fillStyle=ec; ctx.globalAlpha=0.9; ctx.font='10px sans-serif';
    ctx.fillText(`e=${err.toExponential(3)}`, sx(pt.x)+9, sy(pt.y)+16);
    ctx.restore();
  });
}

function drawVelocity() {
  if (!animPose || !animPose.ok || !displayMech) return;
  // Numerical velocity: finite difference of P across tiny dtheta
  const dth = 1e-4;
  const pa = poseAt(displayMech, animTheta - dth, null);
  const pb = poseAt(displayMech, animTheta + dth, null);
  if (!pa.ok || !pb.ok) return;
  const vx = (pb.P.x - pa.P.x) / (2*dth);
  const vy = (pb.P.y - pa.P.y) / (2*dth);
  const spd = Math.hypot(vx, vy);
  if (spd < 1e-8) return;
  const scalenorm = estimateScaleNorm();
  const aLen = Math.min(spd * 0.3, scalenorm * 0.6);
  const nx = vx/spd, ny = vy/spd;
  const P = animPose.P;
  const x1=sx(P.x), y1=sy(P.y);
  const x2=sx(P.x + nx*aLen), y2=sy(P.y + ny*aLen);  // NOTE: y-axis flipped via sy()
  ctx.save();
  ctx.strokeStyle='#c8ff00'; ctx.lineWidth=2.5; ctx.lineCap='round'; ctx.globalAlpha=0.85;
  ctx.beginPath(); ctx.moveTo(x1,y1); ctx.lineTo(x2,y2); ctx.stroke();
  const ang = Math.atan2(y2-y1, x2-x1);
  ctx.fillStyle='#c8ff00';
  ctx.beginPath();
  ctx.moveTo(x2,y2);
  ctx.lineTo(x2-10*Math.cos(ang-0.44), y2-10*Math.sin(ang-0.44));
  ctx.lineTo(x2-10*Math.cos(ang+0.44), y2-10*Math.sin(ang+0.44));
  ctx.closePath(); ctx.fill();
  ctx.restore();
}

function drawConstruction() {
  if (userPoints.length < 2) return;
  ctx.save();
  ctx.strokeStyle='#303074'; ctx.lineWidth=0.8; ctx.setLineDash([5,6]);
  for (let i=0; i<userPoints.length-1; i++) {
    const a=userPoints[i], b=userPoints[i+1];
    const mx=(a.x+b.x)/2, my=(a.y+b.y)/2;
    const dx=b.x-a.x, dy=b.y-a.y;
    const len=Math.hypot(dx,dy)*0.5||1;
    const dh=Math.hypot(dx,dy)||1;
    const nx=-dy/dh, ny=dx/dh;
    ctx.beginPath();
    ctx.moveTo(sx(mx-nx*len*1.5), sy(my-ny*len*1.5));
    ctx.lineTo(sx(mx+nx*len*1.5), sy(my+ny*len*1.5));
    ctx.stroke();
  }
  ctx.setLineDash([]); ctx.restore();
}

function drawStatusHint(W, H) {
  if (userPoints.length >= nPoints || allResults.length > 0) return;
  setCanvasHint(`Place ${userPoints.length}/${nPoints} points  (click=add · right-click=remove · scroll=zoom · alt-drag=pan)`);
}

// ═══════════════════════════════════════════════════════════════════════
//  TELEMETRY
// ═══════════════════════════════════════════════════════════════════════

function updateTelemetry(pose) {
  const r = allResults[activeMechIdx];
  if (!r) return;

  document.getElementById('tel-rmse').textContent  = r.rmse   !== undefined ? r.rmse.toExponential(8)   : '—';
  document.getElementById('tel-maxerr').textContent = r.maxError !== undefined ? r.maxError.toExponential(6) : '—';
  document.getElementById('tel-theta').textContent  = (animTheta * 180/Math.PI).toFixed(2) + '°';

  if (pose && pose.P) {
    document.getElementById('tel-P').textContent = `(${pose.P.x.toFixed(4)}, ${pose.P.y.toFixed(4)})`;

    // Velocity magnitude
    if (displayMech) {
      const dth=1e-4;
      const pa=poseAt(displayMech, animTheta-dth, null);
      const pb=poseAt(displayMech, animTheta+dth, null);
      if (pa.ok && pb.ok) {
        const vx=(pb.P.x-pa.P.x)/(2*dth), vy=(pb.P.y-pa.P.y)/(2*dth);
        document.getElementById('tel-vel').textContent = Math.hypot(vx,vy).toFixed(4);
      }
    }
  }

  const lk = r.links || {};
  document.getElementById('tel-links').textContent =
    `${(lk.g||0).toFixed(2)} / ${(lk.a||0).toFixed(2)} / ${(lk.b||0).toFixed(2)} / ${(lk.c||0).toFixed(2)}`;
}

// ═══════════════════════════════════════════════════════════════════════
//  EXPORT / CLEAR / UTILITIES
// ═══════════════════════════════════════════════════════════════════════

function exportCSV() {
  const r = allResults[activeMechIdx];
  if (!r) { alert('No mechanism to export.'); return; }
  const curve = displayCurve.length > 0 ? displayCurve : r.curve;
  let csv = 'x,y\n';
  curve.forEach(p => { if (p.x !== null && isFinite(p.x)) csv += `${p.x},${p.y}\n`; });
  const blob = new Blob([csv], {type:'text/csv'});
  const url  = URL.createObjectURL(blob);
  const a    = document.createElement('a');
  a.href=url; a.download='coupler_curve.csv'; a.click();
  URL.revokeObjectURL(url);
}

function clearAll() {
  userPoints=[]; allResults=[]; trail=[]; animPose=null; animPrevB=null;
  animTheta=0; displayMech=null; displayCurve=[];
  resetTuning();
  document.getElementById('mech-list').innerHTML='';
  document.getElementById('mech-count').textContent='';
  updatePointInputs();
  setStatus('');
  setCanvasHint('Click canvas to place precision points');
  redraw();
}

function togglePanel(side) {
  const panel = document.getElementById(`${side}-panel`);
  const btn   = document.getElementById(`collapse-${side}`);
  panel.classList.toggle('collapsed');
  const collapsed = panel.classList.contains('collapsed');
  if (side==='left')  btn.textContent = collapsed ? '▶' : '◀';
  else                btn.textContent = collapsed ? '◀' : '▶';
  requestAnimationFrame(resizeCanvas);
}

function setStatus(msg, type) {
  const el = document.getElementById('solve-status');
  el.style.color = type==='error' ? 'var(--red)' : 'var(--text-dim)';
  el.textContent = msg;
}
function setCanvasHint(msg) { document.getElementById('status-bar').textContent = msg; }
function showProgress(show) { document.getElementById('progress-wrap').style.display = show?'block':'none'; }
function estimateScaleNorm() {
  const pts = userPoints;
  if (pts.length===0) return 100;
  let xmn=Infinity,xmx=-Infinity,ymn=Infinity,ymx=-Infinity;
  pts.forEach(p=>{xmn=Math.min(xmn,p.x);xmx=Math.max(xmx,p.x);ymn=Math.min(ymn,p.y);ymx=Math.max(ymx,p.y);});
  return Math.max(1e-3, Math.hypot(xmx-xmn, ymx-ymn));
}

// ═══════════════════════════════════════════════════════════════════════
//  INIT
// ═══════════════════════════════════════════════════════════════════════

window.addEventListener('load', () => {
  resizeCanvas();
  setMode(4);
  loadExample(EX4[0]);
  requestAnimationFrame(animationFrame);
});
