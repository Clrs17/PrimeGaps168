// Regenerate all 60 exact E branch certificates into numerics/replayed/geometry.
// Run with Node.js 22.14.0 from any working directory.
const fs = require('fs');
const path = require('path');

const ROOT = path.resolve(__dirname, '../..');
const NUM = path.join(ROOT, 'numerics');
const OUT = path.join(NUM, 'replayed', 'geometry');
const gen = new Function(fs.readFileSync(path.join(NUM, 'geometry/gen.js'), 'utf8'))();
const emit = new Function(fs.readFileSync(path.join(NUM, 'geometry/emit.js'), 'utf8'))();
const wide = JSON.parse(fs.readFileSync(path.join(NUM, 'results/target168_wide_classes.json'), 'utf8'));
const duals = JSON.parse(fs.readFileSync(path.join(NUM, 'results/target168_gateaudit_high_closed_duals.json'), 'utf8'));
const closed = JSON.parse(fs.readFileSync(path.join(NUM, 'results/target168_gateaudit_high_closed.json'), 'utf8'));
const expected = new Map();
for (const entry of closed.report) {
  for (const row of entry.rows) expected.set(`${entry.T}.${row.k}`, row);
}
fs.mkdirSync(OUT, { recursive: true });
let chambers = 0, simplices = 0, rejected = 0;
for (let k = 3; k <= 9; k++) {
  const parents = gen.leaves(k, wide[String(k)], false);
  for (let rowIndex = 0; rowIndex < 12; rowIndex++) {
    const reference = expected.get(`${gen.ROWS[rowIndex][0].toString()}.${k}`);
    if (!reference) continue;
    const branch = gen.branch(rowIndex, k, wide[String(k)], duals, parents, false);
    const tally = branch.tally;
    if (!reference || tally.used !== reference.used || tally.wall !== reference.wall ||
        tally.pairs !== reference.pairs || tally.rejected !== reference.rejected ||
        tally.simplices !== reference.simplices) {
      throw new Error(`Branch tally mismatch at ${branch.T}.${k}`);
    }
    const tag = `K${rowIndex + 6}N${k}`;
    const provisional = emit.emitBranch(branch, tag, 16000000);
    const heartbeat = Math.max(16000000, Math.min(64000000, 200 * Buffer.byteLength(provisional)));
    const text = emit.emitBranch(branch, tag, heartbeat);
    fs.writeFileSync(path.join(OUT, `Target168ExtE${tag}.lean`), text);
    fs.writeFileSync(path.join(OUT, `${tag}.json`), JSON.stringify(branch, null, 1) + '\n');
    chambers += tally.used;
    simplices += tally.simplices;
    rejected += tally.rejected;
    console.log(tag, JSON.stringify(tally));
  }
}
if (chambers !== 344 || simplices !== 1166 || rejected !== 1993) {
  throw new Error('Total certificate count mismatch');
}
console.log(JSON.stringify({ branches: 60, chambers, simplices, rejected }));
