// Regenerate the binary64 reference vectors with Node.js. Keep signed zeros
// and arbitrary bit patterns intact across the JSON boundary.
import { writeFileSync } from 'node:fs';

const buffer = Buffer.alloc(8);
function bits(n) {
  buffer.writeDoubleBE(n);
  return buffer.toString('hex');
}

const max = Number.MAX_SAFE_INTEGER;
const tiny = Number.MIN_VALUE;
const huge = Number.MAX_VALUE;
const pairs = [
  [7, 4], [-7, 4], [7, -4], [-7, -4], [6, 4], [10, 4],
  [-8, 4], [8, -4], [-8, -4], [-0, 3], [0, -3],
  [0, 0], [1, -0], [-1, 0], [0.5, 1], [1, 0.75], [-5.75, -1.5],
  [0.3, 0.1], [1, 0.1], [-1, 0.1], [5.5, 2], [6.25, -2.5],
  [NaN, 1], [1, NaN], [Infinity, 1], [-Infinity, -2], [Infinity, Infinity],
  [-0, Infinity], [1, -Infinity], [-2.5, Infinity], [-Infinity, 0],
  [max - 1, 3], [max, 3], [max + 1, 3], [max + 3, 3], [-max, max],
  [max, max + 1], [max + 1, max], [-max - 1, -max], [huge, max],
  [tiny, huge], [-tiny, tiny], [huge, tiny], [-huge, 3 * tiny],
  [5 * tiny, 3 * tiny], [2 ** -1022, 2 ** -1022 - tiny],
  [huge, 2 ** 1023], [huge, -huge], [huge, 0.1], [tiny, -0],
];

// For positive binary64 values, adjacent bit patterns give the neighbours
// of each boundary. Include a subnormal divisor and a double that overflows.
for (const d of [0.75, 3 * tiny, 0.75 * huge]) {
  for (const boundary of [d, 2 * d]) {
    buffer.writeDoubleBE(boundary);
    const word = buffer.readBigUInt64BE();
    for (const offset of [-1n, 0n, 1n]) {
      if (boundary === Infinity && offset > 0n) continue;
      buffer.writeBigUInt64BE(word + offset);
      const x = buffer.readDoubleBE();
      pairs.push([x, d], [-x, d], [x, -d], [-x, -d]);
    }
  }
}
for (const x of [0, -0, Infinity, -Infinity, NaN]) pairs.push([x, 0.75]);

let seed = 6800n;
function random() {
  seed = BigInt.asUintN(64, seed * 6364136223846793005n + 1442695040888963407n);
  buffer.writeBigUInt64BE(seed);
  return buffer.readDoubleBE();
}
for (let i = 0; i < 128; i++) pairs.push([random(), random()]);
const rows = pairs.map(([x, y]) => JSON.stringify([bits(x), bits(y), bits(x % y)]));
writeFileSync(new URL('numeric_remainder.json', import.meta.url), '[\n' + rows.join(',\n') + '\n]\n');
