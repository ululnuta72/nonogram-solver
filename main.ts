// Nonogram solver: exact line propagation (bitset automaton DP) plus
// loopy belief propagation between row and column factors; confident
// cells are fixed in batches, with backtracking search as the finisher.
// All budgets are counted in work units, never the clock, so repeated
// executions produce identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function makeAutomaton(clues) {
  const blocks = clues.length;
  const offset = [];
  let total = 0;
  for (let b = 0; b <= blocks; b++) { offset.push(total); total += (b < blocks ? clues[b] : 0) + 1; }
  const emptyNext = new Int32Array(total).fill(-1);
  const fillNext = new Int32Array(total).fill(-1);
  const endOk = new Uint8Array(total);
  for (let b = 0; b <= blocks; b++) {
    const maxRun = b < blocks ? clues[b] : 0;
    for (let r = 0; r <= maxRun; r++) {
      const s = offset[b] + r;
      if (r === 0) emptyNext[s] = s;
      else if (r === clues[b] && b < blocks) emptyNext[s] = offset[b + 1];
      if (b < blocks && r < clues[b]) fillNext[s] = offset[b] + r + 1;
    }
  }
  endOk[offset[blocks]] = 1;
  if (blocks > 0) endOk[offset[blocks - 1] + clues[blocks - 1]] = 1;
  let fillable = 0n, r0 = 0n, endB = 0n, endOkMask = 0n;
  for (let b = 0; b <= blocks; b++) {
    const maxRun = b < blocks ? clues[b] : 0;
    for (let r = 0; r <= maxRun; r++) {
      const s = offset[b] + r;
      if (r === 0) r0 |= 1n << BigInt(s);
      if (b < blocks && r < clues[b]) fillable |= 1n << BigInt(s);
      if (b < blocks && r === clues[b]) endB |= 1n << BigInt(s);
    }
  }
  for (let s = 0; s < total; s++) if (endOk[s]) endOkMask |= 1n << BigInt(s);
  return { total, emptyNext, fillNext, endOk, fillable, r0, endB, endOkMask };
}

function solveLine(auto, cells, n, out, fwd, bwd) {
  fwd[0] = 1n;
  for (let i = 0; i < n; i++) {
    const m = fwd[i];
    let next = 0n;
    if (cells[i] !== 1) next |= (m & auto.r0) | ((m & auto.endB) << 1n);
    if (cells[i] !== 0) next |= (m & auto.fillable) << 1n;
    if (next === 0n) return false;
    fwd[i + 1] = next;
  }
  bwd[n] = fwd[n] & auto.endOkMask;
  if (bwd[n] === 0n) return false;
  for (let i = n - 1; i >= 0; i--) {
    let pred = 0n;
    if (cells[i] !== 1) pred |= (bwd[i + 1] & auto.r0) | ((bwd[i + 1] >> 1n) & auto.endB);
    if (cells[i] !== 0) pred |= (bwd[i + 1] >> 1n) & auto.fillable;
    bwd[i] = fwd[i] & pred;
  }
  for (let i = 0; i < n; i++) {
    out[i] = cells[i];
    if (cells[i] !== -1) continue;
    const both = bwd[i];
    const canFill = (((both & auto.fillable) << 1n) & bwd[i + 1]) !== 0n;
    const canEmpty = (((both & auto.r0) & bwd[i + 1]) | (((both & auto.endB) << 1n) & bwd[i + 1])) !== 0n;
    if (canFill && !canEmpty) out[i] = 1;
    else if (canEmpty && !canFill) out[i] = 0;
  }
  return true;
}

// Weighted line DP for belief propagation. L[i] is the prior log-odds
// for cell i being filled; fixed cells override. out[i] receives the
// posterior probability of filled, prior included.
function lineBP(auto, cells, L, n, F, B, out, W) {
  const S = auto.total;
  const emptyNext = auto.emptyNext, fillNext = auto.fillNext, endOk = auto.endOk;
  for (let i = 0; i < n; i++) W[i] = cells[i] === 0 ? 0 : Math.exp(Math.max(-30, Math.min(30, L[i])));
  F.fill(0, 0, (n + 1) * S); F[0] = 1;
  for (let i = 0; i < n; i++) {
    const w1 = W[i], w0 = cells[i] === 1 ? 0 : 1;
    const base = i * S, nb = (i + 1) * S;
    let sum = 0;
    for (let s = 0; s < S; s++) {
      const v = F[base + s]; if (!v) continue;
      if (w0) { const t = emptyNext[s]; if (t >= 0) F[nb + t] += v * w0; }
      if (w1) { const t = fillNext[s]; if (t >= 0) F[nb + t] += v * w1; }
    }
    for (let s = 0; s < S; s++) sum += F[nb + s];
    if (!sum) return false;
    const inv = 1 / sum;
    for (let s = 0; s < S; s++) F[nb + s] *= inv;
  }
  B.fill(0, 0, (n + 1) * S);
  for (let s = 0; s < S; s++) if (endOk[s]) B[n * S + s] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const w1 = W[i], w0 = cells[i] === 1 ? 0 : 1;
    const base = i * S, nb = (i + 1) * S;
    let sum = 0;
    for (let s = 0; s < S; s++) {
      let v = 0;
      if (w0) { const t = emptyNext[s]; if (t >= 0) v += w0 * B[nb + t]; }
      if (w1) { const t = fillNext[s]; if (t >= 0) v += w1 * B[nb + t]; }
      B[base + s] = v; sum += v;
    }
    if (!sum) return false;
    const inv = 1 / sum;
    for (let s = 0; s < S; s++) B[base + s] *= inv;
  }
  for (let i = 0; i < n; i++) {
    if (cells[i] !== -1) { out[i] = cells[i]; continue; }
    const base = i * S, nb = (i + 1) * S, w1 = W[i];
    let p1 = 0, p0 = 0;
    for (let s = 0; s < S; s++) {
      const f = F[base + s]; if (!f) continue;
      const tf = fillNext[s]; if (tf >= 0) p1 += f * w1 * B[nb + tf];
      const te = emptyNext[s]; if (te >= 0) p0 += f * B[nb + te];
    }
    out[i] = (p1 + p0) ? p1 / (p1 + p0) : 0.5;
  }
  return true;
}

class Puzzle {
  constructor(w, h, rowClues, colClues) {
    this.w = w; this.h = h;
    this.rowAutos = rowClues.map(makeAutomaton);
    this.colAutos = colClues.map(makeAutomaton);
    this.grid = new Int8Array(w * h).fill(-1);
    const maxN = Math.max(w, h);
    const maxS = Math.max(...this.rowAutos.map((a) => a.total), ...this.colAutos.map((a) => a.total));
    this.fwd = new Array(maxN + 1).fill(0n);
    this.bwd = new Array(maxN + 1).fill(0n);
    this.F = new Float64Array((maxN + 1) * maxS);
    this.B = new Float64Array((maxN + 1) * maxS);
    this.lineBuf = new Int8Array(maxN);
    this.outBuf = new Int8Array(maxN);
    this.priorBuf = new Float64Array(maxN);
    this.postBuf = new Float64Array(maxN);
    this.wBuf = new Float64Array(maxN);
    this.threshold = 4;
    this.batchCap = 24;
    this.bpPerIter = 3;
    this.damping = 0.5;
    this.bpRounds = 0;
    this.mr = new Float64Array(w * h);
    this.mc = new Float64Array(w * h);
    this.nodes = 0;
    this.nodeBudget = 4000;
  }
  propagate() {
    const { w, h, grid } = this;
    const rowDirty = new Uint8Array(h).fill(1);
    const colDirty = new Uint8Array(w).fill(1);
    let rowsLeft = h, colsLeft = w;
    while (rowsLeft || colsLeft) {
      for (let i = 0; i < h; i++) {
        if (!rowDirty[i]) continue;
        rowDirty[i] = 0; rowsLeft--;
        for (let j = 0; j < w; j++) this.lineBuf[j] = grid[i * w + j];
        if (!solveLine(this.rowAutos[i], this.lineBuf, w, this.outBuf, this.fwd, this.bwd)) return false;
        for (let j = 0; j < w; j++) {
          if (this.outBuf[j] !== -1 && grid[i * w + j] === -1) {
            grid[i * w + j] = this.outBuf[j];
            if (!colDirty[j]) { colDirty[j] = 1; colsLeft++; }
          }
        }
      }
      for (let j = 0; j < w; j++) {
        if (!colDirty[j]) continue;
        colDirty[j] = 0; colsLeft--;
        for (let i = 0; i < h; i++) this.lineBuf[i] = grid[i * w + j];
        if (!solveLine(this.colAutos[j], this.lineBuf, h, this.outBuf, this.fwd, this.bwd)) return false;
        for (let i = 0; i < h; i++) {
          if (this.outBuf[i] !== -1 && grid[i * w + j] === -1) {
            grid[i * w + j] = this.outBuf[i];
            if (!rowDirty[i]) { rowDirty[i] = 1; rowsLeft++; }
          }
        }
      }
    }
    return true;
  }
  unknownCount() {
    let c = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === -1) c++;
    return c;
  }
  // Run belief-propagation rounds; returns false on contradiction.
  runBP(rounds) {
    const { w, h, grid } = this;
    const damp = this.damping;
    for (let r = 0; r < rounds; r++) {
      this.bpRounds++;
      let maxChange = 0;
      for (let i = 0; i < h; i++) {
        let hasUnknown = false;
        for (let j = 0; j < w; j++) { const v = grid[i * w + j]; this.lineBuf[j] = v; this.priorBuf[j] = this.mc[i * w + j]; if (v === -1) hasUnknown = true; }
        if (!hasUnknown) continue;
        if (!lineBP(this.rowAutos[i], this.lineBuf, this.priorBuf, w, this.F, this.B, this.postBuf, this.wBuf)) return false;
        for (let j = 0; j < w; j++) {
          if (grid[i * w + j] !== -1) continue;
          const p = Math.min(0.999999, Math.max(0.000001, this.postBuf[j]));
          const ext = Math.log(p / (1 - p)) - this.mc[i * w + j];
          const nv = (1 - damp) * this.mr[i * w + j] + damp * ext;
          maxChange = Math.max(maxChange, Math.abs(nv - this.mr[i * w + j]));
          this.mr[i * w + j] = nv;
        }
      }
      for (let j = 0; j < w; j++) {
        let hasUnknown = false;
        for (let i = 0; i < h; i++) { const v = grid[i * w + j]; this.lineBuf[i] = v; this.priorBuf[i] = this.mr[i * w + j]; if (v === -1) hasUnknown = true; }
        if (!hasUnknown) continue;
        if (!lineBP(this.colAutos[j], this.lineBuf, this.priorBuf, h, this.F, this.B, this.postBuf, this.wBuf)) return false;
        for (let i = 0; i < h; i++) {
          if (grid[i * w + j] !== -1) continue;
          const p = Math.min(0.999999, Math.max(0.000001, this.postBuf[i]));
          const ext = Math.log(p / (1 - p)) - this.mr[i * w + j];
          const nv = (1 - damp) * this.mc[i * w + j] + damp * ext;
          maxChange = Math.max(maxChange, Math.abs(nv - this.mc[i * w + j]));
          this.mc[i * w + j] = nv;
        }
      }
      if (maxChange < 0.005) break;
    }
    return true;
  }
  belief(k) { return this.mr[k] + this.mc[k]; }
  search() {
    if (++this.nodes > this.nodeBudget) return null;
    if (!this.propagate()) return null;
    let u = this.unknownCount();
    if (!u) return this;
    // Decimate: BP rounds, then fix the most strongly-believed cells
    // in a small batch. If a batch contradicts, undo it and fall
    // through to branching on the most confident cell instead.
    for (let round = 0; round < 200 && u > 0; round++) {
      if (!this.runBP(this.bpPerIter)) return null;
      const cand = [];
      for (let k = 0; k < this.grid.length; k++) {
        if (this.grid[k] !== -1) continue;
        const l = this.belief(k);
        if (Math.abs(l) >= this.threshold) cand.push([Math.abs(l), k, l >= 0 ? 1 : 0]);
      }
      if (!cand.length) break;
      cand.sort((a, b) => b[0] - a[0]);
      const snapshot = Int8Array.from(this.grid);
      let fixCount = Math.min(cand.length, this.batchCap);
      while (fixCount < cand.length && cand[fixCount][0] >= 7 && fixCount < 240) fixCount++;
      for (const [, k, v] of cand.slice(0, fixCount)) this.grid[k] = v;
      if (!this.propagate()) { this.grid.set(snapshot); break; }
      u = this.unknownCount();
      if (!u) return this;
    }
    u = this.unknownCount();
    if (!u) return this;
    if (this.nodes > this.nodeBudget) return null;
    // Branch on the most confident remaining cell.
    let bestK = -1, bestConf = -1, bestVal = 1;
    for (let k = 0; k < this.grid.length; k++) {
      if (this.grid[k] !== -1) continue;
      const l = this.belief(k);
      if (Math.abs(l) > bestConf) { bestConf = Math.abs(l); bestK = k; bestVal = l >= 0 ? 1 : 0; }
    }
    if (bestK < 0) return this;
    const snapshot = Int8Array.from(this.grid);
    const mrSnap = Float64Array.from(this.mr);
    const mcSnap = Float64Array.from(this.mc);
    for (const value of [bestVal, 1 - bestVal]) {
      this.grid.set(snapshot);
      this.mr.set(mrSnap);
      this.mc.set(mcSnap);
      this.grid[bestK] = value;
      const solved = this.search();
      if (solved) return solved;
      if (this.nodes > this.nodeBudget) return null;
    }
    this.grid.set(snapshot);
    return null;
  }
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n').map((l) => l.trim());
  const [w, h] = lines[0].split(/\s+/).map(Number);
  const clue = (line) => (line === '0' || line === '' ? [] : line.split(/\s+/).map(Number));
  return new Puzzle(w, h, lines.slice(1, 1 + h).map(clue), lines.slice(1 + h, 1 + h + w).map(clue));
}

const ids = readdirSync(I).sort();
for (const id of ids) {
  const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const puzzle = parsePuzzle(text);
  const attempts = [
    { threshold: 3.5, batchCap: 100000, bpPerIter: 6, damping: 0.5, nodeBudget: 40 },
    { threshold: 4, batchCap: 24, bpPerIter: 2, damping: 0.5, nodeBudget: 260 },
    { threshold: 5.5, batchCap: 12, bpPerIter: 3, damping: 0.35, nodeBudget: 260 },
    { threshold: 3, batchCap: 48, bpPerIter: 2, damping: 0.65, nodeBudget: 260 },
    { threshold: 6.5, batchCap: 6, bpPerIter: 5, damping: 0.5, nodeBudget: 200 },
  ];
  let solved = null;
  for (const cfg of attempts) {
    puzzle.grid.fill(-1);
    puzzle.mr.fill(0);
    puzzle.mc.fill(0);
    puzzle.nodes = 0;
    puzzle.threshold = cfg.threshold;
    puzzle.batchCap = cfg.batchCap;
    puzzle.bpPerIter = cfg.bpPerIter;
    puzzle.damping = cfg.damping;
    puzzle.nodeBudget = cfg.nodeBudget;
    solved = puzzle.search();
    if (solved) break;
    if (puzzle.bpRounds > 900) break;
  }
  const grid = solved ? solved.grid : puzzle.grid;
  const rows = [];
  for (let i = 0; i < puzzle.h; i++) {
    let row = '';
    for (let j = 0; j < puzzle.w; j++) {
      const v = grid[i * puzzle.w + j];
      row += v === 1 ? '#' : v === 0 ? '.' : (puzzle.belief(i * puzzle.w + j) >= 0 ? '#' : '.');
    }
    rows.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
