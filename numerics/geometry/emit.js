// Lean emitter for package E certificates: turns the generator output of one
// (row, N) branch into a Lean module. All statements are re-checked by Lean.
function listInt(xs) { return '[' + xs.join(', ') + ']'; }
function listListInt(xs) { return '[' + xs.map(listInt).join(', ') + ']'; }
function listListListInt(xs) { return '[' + xs.map(listListInt).join(', ') + ']'; }
function faceLit(f) {
  if (f.isWall) return '⟨true, ' + f.q + ', 0, 0, [], []⟩';
  return '⟨false, 0, ' + f.b + ', ' + f.j + ', [' + f.m1.join(', ') + '], [' + f.m2.join(', ') + ']⟩';
}
function cellLit(c) {
  return '⟨' + c.d + ', ' + c.e + ', ' + listListInt(c.Z) + ', ' + listListInt(c.L) + ', [' +
    c.faces.map(faceLit).join(', ') + ']⟩';
}
function chamberLit(ch) {
  return '⟨' + listListInt(ch.H) + ', [' + ch.cells.map(cellLit).join(', ') + ']⟩';
}
function fullMultipliers(H, dual) {
  const p = new Array(H.length).fill('0');
  for (const [i, w] of dual) p[i] = String(w);
  return p;
}
function emitBranch(b, tag, hb) {
  const N = b.N;
  const n = N - 1;
  const chambers = b.nodes.filter(x => x.kind === 'chamber');
  const rejected = b.nodes.filter(x => x.kind === 'rejected');
  const L = [];
  L.push('import Target168ExtEBridge');
  L.push('');
  L.push('/-! Private certificate of package E for the high row k=' + b.row + ' (T=' + b.T + '), N=' + N + '.');
  L.push('Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;');
  L.push('every statement below is checked by the Lean kernel. -/');
  L.push('open MeasureTheory Filter Metric');
  L.push('open scoped Classical Topology NNReal ENNReal');
  L.push('namespace PrimeGap37.ExtE');
  L.push('open PrimeGap37.GateAuditSpectrum');
  L.push('noncomputable section');
  L.push('open Finset');
  L.push('');
  L.push('set_option maxHeartbeats ' + hb);
  L.push('');
  L.push('/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/');
  L.push('def ' + tag + 'Chambers : List ChamberData := [' + chambers.map(chamberLit).join(', ') + ']');
  L.push('');
  L.push('theorem ' + tag + '_ok : chambersOK ' + N + ' ' + tag + 'Chambers = true := by decide');
  L.push('');
  L.push('theorem ' + tag + '_cell (c : Fin ' + tag + 'Chambers.length) :');
  L.push('    chamberB ' + N + ' (' + tag + 'Chambers.getD c.val ⟨[], []⟩) = true :=');
  L.push('  chambersOK_cell ' + tag + '_ok c');
  L.push('');
  L.push('/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its');
  L.push('own top simplices, on the actual walls of that chamber. -/');
  L.push('theorem ' + tag + '_cover (c : Fin ' + tag + 'Chambers.length)');
  L.push('    (a : Fin (' + tag + 'Chambers.getD c.val ⟨[], []⟩).cells.length) :');
  L.push('    ∀ᵐ z : cube ' + n + ', openRoom (wallsOf (rowsOf ' + N + ' (' + tag + 'Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →');
  L.push('      ∃ b, z ∈ shell ((cellOf (' + tag + 'Chambers.getD c.val ⟨[], []⟩) (' + tag + '_cell c) b).v) :=');
  L.push('  chambers_cover ' + tag + 'Chambers ' + tag + '_ok c a');
  L.push('');
  L.push('/-- The missing partial-rank branches of this (k,N) branch. -/');
  L.push('def ' + tag + 'RejH : List (List (List Int)) := ' + listListListInt(rejected.map(x => x.H)));
  L.push('def ' + tag + 'RejP : List (List Int) := ' + listListInt(rejected.map(x => fullMultipliers(x.H, x.dual))));
  L.push('');
  L.push('theorem ' + tag + '_rej_ok : allFin ' + rejected.length + ' (fun r =>');
  L.push('    dualB ' + N + ' (' + tag + 'RejH.getD r.val []) (' + tag + 'RejP.getD r.val [])) = true := by decide');
  L.push('');
  L.push('/-- Every missing partial-rank branch of this (k,N) is empty. -/');
  L.push('theorem ' + tag + '_rejected (r : Fin ' + rejected.length + ') (z : cube ' + N + ') (hz : ∀ j, 0 ≤ z j) :');
  L.push('    ¬ openRoom (wallsOf (rowsOf ' + N + ' (' + tag + 'RejH.getD r.val []))) z :=');
  L.push('  rejected_empty (allFin_true ' + tag + '_rej_ok r) z hz');
  L.push('');
  L.push('#print axioms ' + tag + '_ok');
  L.push('#print axioms ' + tag + '_cover');
  L.push('#print axioms ' + tag + '_rej_ok');
  L.push('#print axioms ' + tag + '_rejected');
  L.push('end');
  L.push('end PrimeGap37.ExtE');
  L.push('');
  return L.join('\n');
}
return { emitBranch };
