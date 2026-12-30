// SPDX-License-Identifier: 0BSD
// All comparisons, sums and certificates use millionths and squared millionths.
const U = 1000000n;
function scalar(token) {
  if (!/^(?:[0-9]{1,7}(?:\.[0-9]{1,6})?|\.[0-9]{1,6})$/.test(token))
    throw Error("Use nonnegative decimals with up to seven integer and six fractional digits.");
  const [whole, part = ""] = token.split(".");
  return BigInt(whole || 0)*U + BigInt(part.padEnd(6,"0"));
}
function vector(text) {
  const parts = text.trim().split(/[,\s]+/);
  if (parts.length > 128 || !parts[0]) throw Error("Enter between 1 and 128 bins.");
  if (/,[\s]*,/.test(text)) throw Error("Fill the missing entry between commas.");
  return parts.map(scalar);
}
export function ratio(a, b = 1n) {
  if (b <= 0n) throw Error("A positive denominator is required.");
  let x = a < 0n ? -a : a, y = b;
  while (y) [x, y] = [y, x%y];
  return b === x ? String(a/x) : String(a/x) + "/" + String(b/x);
}
export function model(caps, errors) {
  const a = vector(caps), e = vector(errors);
  if (a.length !== e.length) throw Error("Give one error cap per amplitude cap.");
  const rows = a.map((A,k) => {
    const E = e[k], R = E < A ? E : A;
    return {k,A,E,R,saving:A*A - R*R};
  });
  const sorted = key => [...rows].sort((x,y) =>
    x[key] === y[key] ? x.k - y.k : x[key] > y[key] ? -1 : 1).map(x => x.k);
  const order = sorted("saving"), largest = sorted("A");
  const denominator = BigInt(rows.length)*U*U;
  function report(budget, mask=order.slice(0,budget)) {
    if (!Number.isInteger(budget) || budget<0 || budget>rows.length)
      throw Error("Read budget is outside the array.");
    const selected = new Set(mask);
    if (mask.length !== selected.size || selected.size > budget ||
      mask.some(k => !Number.isInteger(k) || k < 0 || k >= rows.length))
      throw Error("Select distinct bins within budget.");
    const radius = rows.map(r => selected.has(r.k) ? r.R : r.A);
    const sum = radius.reduce((a,r) => a+r*r,0n);
    const limit = budget ? rows[order[budget-1]].saving : rows[order[0]].saving;
    const optimal = rows.every(r => selected.has(r.k) ? r.saving>=limit : r.saving<=limit)
      && (selected.size === budget || limit === 0n);
    return {mask:[...mask],radius,sum,risk:ratio(sum,denominator),optimal,cutoff:ratio(limit,U*U)};
  }
  return {rows,order,largest,report,denominator};
}
export const amplitude = v => ratio(v,U);
export const squared = v => ratio(v,U*U);
