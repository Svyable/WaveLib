// SPDX-License-Identifier: 0BSD
// Small bounded demonstrations. Inputs are integers or dyadic fractions.
export function design(depth, state, cube) {
  const n = 2 ** depth, path = [];
  let lo = 0, hi = n;
  for (let step = 1; step <= depth; step++) {
    const mid = (lo + hi) / 2;
    const answer = state >= mid;
    const question = cube ? "bit " + (depth - step) : "> " + (mid - 1);
    path.push({lo, hi, mid, question, answer});
    if (answer) lo = mid;
    else hi = mid;
  }
  return {n, path, found: lo, fixed: cube ? depth : n - 1};
}

export function sparse(n, s) {
  const m = Math.min(n, 2 * s);
  const x = Array(n).fill(0), y = Array(n).fill(0);
  // Signed binomial row of order m-1, split across two supports.
  let w = 1;
  for (let i = 0; i < m; i++) {
    if (i < s) x[i] = w;
    else y[i] = -w;
    w = -w * (m - i - 1) / (i + 1);
  }
  const gaps = Array.from({length:m}, (_,k) =>
    x.reduce((a,b,i) => a + (b - y[i]) * i ** k, 0));
  return {m, x, y, gaps};
}

export function haar(depth, tau, saturation) {
  const n = 2 ** depth;
  const x = Array.from({length:n}, (_,i) => {
    if (!saturation) return (i < n / 2 ? 3 : -2) + (i % 2 ? -1 : 1) + (i === 1 ? 4 : 0);
    let a = 0;
    for (let k = 0; k < depth; k++) a += ((i >> k) & 1) ? -tau : tau;
    return a;
  });
  let kept = 0, row = x;
  const levels = [];
  while (row.length > 1) {
    const next = [], details = [];
    for (let i = 0; i < row.length; i += 2) {
      const d = (row[i] - row[i+1]) / 2;
      next.push((row[i] + row[i+1]) / 2);
      details.push(Math.abs(d) > tau ? d : 0);
      if (Math.abs(d) > tau) kept++;
    }
    levels.push(details);
    row = next;
  }
  for (const ds of levels.reverse()) row = row.flatMap((a,i) => [a + ds[i], a - ds[i]]);
  const mse = x.reduce((s,a,i) => s + (a - row[i]) ** 2, 0) / n;
  return {x, y:row, mse, bound:depth * tau ** 2, kept};
}

export function decision(cuts, task) {
  const target = [[0,0,1,1], [0,1,0,1], [0,1,2,3]][task];
  const report = [0];
  for (const cut of cuts) report.push(report.at(-1) + Number(cut));
  const chosen = [...new Set(report)].map(r => {
    const labels = target.filter((_,i) => report[i] === r);
    const count = a => labels.filter(b => b === a).length;
    return labels.reduce((a,b) => count(a) >= count(b) ? a : b);
  });
  const guess = report.map(r => chosen[r]);
  const score = target.filter((t,i) => guess[i] === t).length;
  const j = guess.findIndex((a,i) => target[i] !== a);
  const conflict = j < 0 ? [] : [report.findIndex((r,i) =>
    r === report[j] && target[i] !== target[j]), j];
  return {target, report, guess, score, conflict};
}

export function feedback(a, g) {
  const x = [], y = [];
  let z = 0;
  for (let i = 0; i < 16; i++) {
    const u = a < 0 && i % 2 ? -0.5 : 0.5;
    x.push(u);
    y.push(g * z);
    z = a * z + u;
  }
  return {x, y, z, safe: g * 0.5 <= 1 - Math.abs(a),
    limit: 2 * (1 - Math.abs(a)), peak: Math.max(...y.map(Math.abs))};
}
