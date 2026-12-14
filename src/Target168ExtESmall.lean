import Target168ExtEBridge
set_option Elab.async false
set_option maxRecDepth 50000

section


/-! Private certificate of package E for the high row k=15 (T=535000), N=8.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K15N8Chambers : List ChamberData := []

theorem K15N8_ok : chambersOK 8 K15N8Chambers = true := by decide +kernel

theorem K15N8_cell (c : Fin K15N8Chambers.length) :
    chamberB 8 (K15N8Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K15N8_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K15N8_cover (c : Fin K15N8Chambers.length)
    (a : Fin (K15N8Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 7, openRoom (wallsOf (rowsOf 8 (K15N8Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K15N8Chambers.getD c.val ⟨[], []⟩) (K15N8_cell c) b).v) :=
  chambers_cover K15N8Chambers K15N8_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K15N8RejH : List (List (List Int)) := [[[881240, -118760, -118760, -118760, -118760, -118760, -118760, -118760], [-1, 1, 0, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0, 0, 0], [0, 0, 0, -1, 1, 0, 0, 0], [0, 0, 0, 0, -1, 1, 0, 0], [0, 0, 0, 0, 0, -1, 1, 0], [0, 0, 0, 0, 0, 0, -1, 1], [440620, 440620, 440620, -559380, -559380, -559380, -559380, 440620], [440620, 440620, 440620, 440620, 440620, -559380, -559380, -559380]]]
def K15N8RejP : List (List Int) := [[0, 22031000000, 44062000000, 66093000000, 60155000000, 54217000000, 26248000000, 0, 27969, 22031]]

theorem K15N8_rej_ok : allFin 1 (fun r =>
    dualB 8 (K15N8RejH.getD r.val []) (K15N8RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K15N8_rejected (r : Fin 1) (z : cube 8) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 8 (K15N8RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K15N8_rej_ok r) z hz

#print axioms K15N8_ok
#print axioms K15N8_cover
#print axioms K15N8_rej_ok
#print axioms K15N8_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K15N8 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=9 (T=531000), N=6.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K9N6Chambers : List ChamberData := []

theorem K9N6_ok : chambersOK 6 K9N6Chambers = true := by decide +kernel

theorem K9N6_cell (c : Fin K9N6Chambers.length) :
    chamberB 6 (K9N6Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K9N6_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K9N6_cover (c : Fin K9N6Chambers.length)
    (a : Fin (K9N6Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K9N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K9N6Chambers.getD c.val ⟨[], []⟩) (K9N6_cell c) b).v) :=
  chambers_cover K9N6Chambers K9N6_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K9N6RejH : List (List (List Int)) := [[[848960, -151040, -151040, -151040, -151040, -151040], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [424480, -575520, -575520, -575520, -575520, 424480], [424480, 424480, 424480, 424480, 424480, -575520]], [[848960, -151040, -151040, -151040, -151040, -151040], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [-575520, -575520, -575520, -575520, 424480, 424480], [424480, 424480, -575520, -575520, -575520, 424480], [424480, 424480, 424480, -575520, 424480, -575520]], [[848960, -151040, -151040, -151040, -151040, -151040], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [424480, 424480, -575520, -575520, -575520, 424480], [424480, 424480, 424480, 424480, -575520, -575520]], [[848960, -151040, -151040, -151040, -151040, -151040], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [424480, -575520, -575520, 424480, 424480, -575520], [424480, 424480, 424480, 424480, -575520, -575520]]]
def K9N6RejP : List (List Int) := [[2347, 2122400000, 1591800000, 1061200000, 530600000, 0, 306, 0], [7959, 6250000000, 4541000000, 2832000000, 0, 0, 1709, 0, 1123], [1416, 1326500000, 1237000000, 854500000, 472000000, 89500000, 293, 0], [4541, 5306000000, 2653000000, 0, 765000000, 1530000000, 3418, 0]]

theorem K9N6_rej_ok : allFin 4 (fun r =>
    dualB 6 (K9N6RejH.getD r.val []) (K9N6RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K9N6_rejected (r : Fin 4) (z : cube 6) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 6 (K9N6RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K9N6_rej_ok r) z hz

#print axioms K9N6_ok
#print axioms K9N6_cover
#print axioms K9N6_rej_ok
#print axioms K9N6_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K9N6 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=7 (T=530350), N=6.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K7N6Chambers : List ChamberData := []

theorem K7N6_ok : chambersOK 6 K7N6Chambers = true := by decide +kernel

theorem K7N6_cell (c : Fin K7N6Chambers.length) :
    chamberB 6 (K7N6Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K7N6_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K7N6_cover (c : Fin K7N6Chambers.length)
    (a : Fin (K7N6Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K7N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K7N6Chambers.getD c.val ⟨[], []⟩) (K7N6_cell c) b).v) :=
  chambers_cover K7N6Chambers K7N6_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K7N6RejH : List (List (List Int)) := [[[843680, -156320, -156320, -156320, -156320, -156320], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [421840, -578160, -578160, -578160, -578160, 421840], [421840, 421840, 421840, 421840, 421840, -578160]], [[843680, -156320, -156320, -156320, -156320, -156320], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [-578160, -578160, -578160, -578160, 421840, 421840], [421840, 421840, -578160, -578160, -578160, 421840], [421840, 421840, 421840, -578160, 421840, -578160]], [[843680, -156320, -156320, -156320, -156320, -156320], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [421840, 421840, -578160, -578160, -578160, 421840], [421840, 421840, 421840, 421840, -578160, -578160]], [[843680, -156320, -156320, -156320, -156320, -156320], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [421840, -578160, -578160, 421840, 421840, -578160], [421840, 421840, 421840, 421840, -578160, -578160]]]
def K7N6RejP : List (List Int) := [[4727, 4218400000, 3163800000, 2109200000, 1054600000, 0, 546, 0], [15819, 12500000000, 9181000000, 5862000000, 0, 0, 3319, 0, 2543], [2931, 2636500000, 2342000000, 1659500000, 977000000, 294500000, 388, 0], [9181, 10546000000, 5273000000, 0, 1365000000, 2730000000, 6638, 0]]

theorem K7N6_rej_ok : allFin 4 (fun r =>
    dualB 6 (K7N6RejH.getD r.val []) (K7N6RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K7N6_rejected (r : Fin 4) (z : cube 6) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 6 (K7N6RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K7N6_rej_ok r) z hz

#print axioms K7N6_ok
#print axioms K7N6_cover
#print axioms K7N6_rej_ok
#print axioms K7N6_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K7N6 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=6 (T=530000), N=6.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K6N6Chambers : List ChamberData := []

theorem K6N6_ok : chambersOK 6 K6N6Chambers = true := by decide +kernel

theorem K6N6_cell (c : Fin K6N6Chambers.length) :
    chamberB 6 (K6N6Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K6N6_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K6N6_cover (c : Fin K6N6Chambers.length)
    (a : Fin (K6N6Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K6N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K6N6Chambers.getD c.val ⟨[], []⟩) (K6N6_cell c) b).v) :=
  chambers_cover K6N6Chambers K6N6_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K6N6RejH : List (List (List Int)) := [[[840900, -159100, -159100, -159100, -159100, -159100], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [420450, -579550, -579550, -579550, -579550, 420450], [420450, 420450, 420450, 420450, 420450, -579550]], [[840900, -159100, -159100, -159100, -159100, -159100], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [-579550, -579550, -579550, -579550, 420450, 420450], [420450, 420450, -579550, -579550, -579550, 420450], [420450, 420450, 420450, -579550, 420450, -579550]], [[840900, -159100, -159100, -159100, -159100, -159100], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [420450, 420450, -579550, -579550, -579550, 420450], [420450, 420450, 420450, 420450, -579550, -579550]], [[840900, -159100, -159100, -159100, -159100, -159100], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [420450, -579550, -579550, 420450, 420450, -579550], [420450, 420450, 420450, 420450, -579550, -579550]]]
def K6N6RejP : List (List Int) := [[7591, 6727200000, 5045400000, 3363600000, 1681800000, 0, 818, 0], [25227, 20000000000, 14773000000, 9546000000, 0, 0, 5227, 0, 4319], [4773, 4204500000, 3636000000, 2613500000, 1591000000, 568500000, 454, 0], [14773, 16818000000, 8409000000, 0, 2045000000, 4090000000, 10454, 0]]

theorem K6N6_rej_ok : allFin 4 (fun r =>
    dualB 6 (K6N6RejH.getD r.val []) (K6N6RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K6N6_rejected (r : Fin 4) (z : cube 6) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 6 (K6N6RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K6N6_rej_ok r) z hz

#print axioms K6N6_ok
#print axioms K6N6_cover
#print axioms K6N6_rej_ok
#print axioms K6N6_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K6N6 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=8 (T=530700), N=6.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K8N6Chambers : List ChamberData := []

theorem K8N6_ok : chambersOK 6 K8N6Chambers = true := by decide +kernel

theorem K8N6_cell (c : Fin K8N6Chambers.length) :
    chamberB 6 (K8N6Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K8N6_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K8N6_cover (c : Fin K8N6Chambers.length)
    (a : Fin (K8N6Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 5, openRoom (wallsOf (rowsOf 6 (K8N6Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K8N6Chambers.getD c.val ⟨[], []⟩) (K8N6_cell c) b).v) :=
  chambers_cover K8N6Chambers K8N6_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K8N6RejH : List (List (List Int)) := [[[846520, -153480, -153480, -153480, -153480, -153480], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [423260, -576740, -576740, -576740, -576740, 423260], [423260, 423260, 423260, 423260, 423260, -576740]], [[846520, -153480, -153480, -153480, -153480, -153480], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [-576740, -576740, -576740, -576740, 423260, 423260], [423260, 423260, -576740, -576740, -576740, 423260], [423260, 423260, 423260, -576740, 423260, -576740]], [[846520, -153480, -153480, -153480, -153480, -153480], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [423260, 423260, -576740, -576740, -576740, 423260], [423260, 423260, 423260, 423260, -576740, -576740]], [[846520, -153480, -153480, -153480, -153480, -153480], [-1, 1, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0], [0, 0, -1, 1, 0, 0], [0, 0, 0, -1, 1, 0], [0, 0, 0, 0, -1, 1], [423260, -576740, -576740, 423260, 423260, -576740], [423260, 423260, 423260, 423260, -576740, -576740]]]
def K8N6RejP : List (List Int) := [[18837, 16930400000, 12697800000, 8465200000, 4232600000, 0, 2326, 0], [63489, 50000000000, 36511000000, 23022000000, 0, 0, 13489, 0, 9533], [11511, 10581500000, 9652000000, 6744500000, 3837000000, 929500000, 1978, 0], [36511, 42326000000, 21163000000, 0, 5815000000, 11630000000, 26978, 0]]

theorem K8N6_rej_ok : allFin 4 (fun r =>
    dualB 6 (K8N6RejH.getD r.val []) (K8N6RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K8N6_rejected (r : Fin 4) (z : cube 6) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 6 (K8N6RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K8N6_rej_ok r) z hz

#print axioms K8N6_ok
#print axioms K8N6_cover
#print axioms K8N6_rej_ok
#print axioms K8N6_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K8N6 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=16 (T=536000), N=3.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K16N3Chambers : List ChamberData := [⟨[[889200, -110800, -110800], [-1, 1, 0], [0, -1, 1], [444600, 444600, -555400], [821420, -178580, -178580], [792000, -208000, -208000]], [⟨30000, 209392740000, [[10000, 10000, 10000], [8331, 8331, 13338], [6240, 10422, 13338]], [[836692740000, 836692740000, -1045207260000], [874800000000, -2129400000000, 1254600000000], [-1502100000000, 1502100000000, 0]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 1, 0, 0, [], []⟩]⟩, ⟨15000, 20557800000, [[5000, 5000, 5000], [3120, 5940, 5940], [3120, 5211, 6669]], [[129907800000, -34117200000, -34117200000], [-109350000000, 266175000000, -156825000000], [0, -211500000000, 211500000000]], [⟨true, 5, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[889200, -110800, -110800], [-1, 1, 0], [0, -1, 1], [444600, 444600, -555400], [821420, -178580, -178580], [-792000, 208000, 208000], [-208000, 792000, -208000]], [⟨100000, 997043800000, [[17858, 41071, 41071], [17858, 37682, 44460], [20800, 34740, 44460]], [[13080132000000, 13080132000000, -16339868000000], [-39921012000000, -6031012000000, 23388988000000], [27837923800000, -6052076200000, -6052076200000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨100000, 1429812000000, [[17858, 41071, 41071], [20800, 39600, 39600], [20800, 34740, 44460]], [[-38491200000000, 10108800000000, 10108800000000], [39921012000000, 6031012000000, -23388988000000], [0, -14710000000000, 14710000000000]], [⟨true, 5, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[889200, -110800, -110800], [-1, 1, 0], [0, -1, 1], [444600, 444600, -555400], [-821420, 178580, 178580], [-178580, 821420, -178580], [-792000, 208000, 208000], [-208000, 792000, -208000]], [⟨100000, 2297064200000, [[11080, 44460, 44460], [17858, 41071, 41071], [17858, 37682, 44460]], [[-27837923800000, 6052076200000, 6052076200000], [30134988000000, 30134988000000, -37645012000000], [0, -33890000000000, 33890000000000]], [⟨true, 4, 0, 0, [], []⟩, ⟨true, 3, 0, 0, [], []⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩]

theorem K16N3_ok : chambersOK 3 K16N3Chambers = true := by decide +kernel

theorem K16N3_cell (c : Fin K16N3Chambers.length) :
    chamberB 3 (K16N3Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K16N3_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K16N3_cover (c : Fin K16N3Chambers.length)
    (a : Fin (K16N3Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K16N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K16N3Chambers.getD c.val ⟨[], []⟩) (K16N3_cell c) b).v) :=
  chambers_cover K16N3Chambers K16N3_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K16N3RejH : List (List (List Int)) := [[[889200, -110800, -110800], [-1, 1, 0], [0, -1, 1], [444600, 444600, -555400], [821420, -178580, -178580], [208000, -792000, 208000], [-208000, -208000, 792000]], [[889200, -110800, -110800], [-1, 1, 0], [0, -1, 1], [444600, 444600, -555400], [821420, -178580, -178580], [208000, 208000, -792000]], [[889200, -110800, -110800], [-1, 1, 0], [0, -1, 1], [444600, 444600, -555400], [-821420, 178580, 178580], [-178580, 821420, -178580], [792000, -208000, -208000]], [[889200, -110800, -110800], [-1, 1, 0], [0, -1, 1], [444600, 444600, -555400], [-821420, 178580, 178580], [-178580, 821420, -178580], [208000, -792000, 208000], [-208000, -208000, 792000]], [[889200, -110800, -110800], [-1, 1, 0], [0, -1, 1], [444600, 444600, -555400], [-821420, 178580, 178580], [-178580, 821420, -178580], [208000, 208000, -792000]], [[889200, -110800, -110800], [-1, 1, 0], [0, -1, 1], [444600, 444600, -555400], [178580, -821420, 178580], [-178580, -178580, 821420]], [[889200, -110800, -110800], [-1, 1, 0], [0, -1, 1], [444600, 444600, -555400], [178580, 178580, -821420]]]
def K16N3RejP : List (List Int) := [[697, 1183000000, 0, 486, 0, 1669, 0], [0, 208000, 416000, 0, 0, 1], [1471, 0, 0, 0, 4860, 0, 3389], [8441, 0, 0, 3389, 11830, 0, 3389, 0], [20271, 0, 3389000000, 0, 23660, 0, 6778], [9912, 13301000000, 0, 3389, 16690, 0], [0, 178580, 357160, 0, 1]]

theorem K16N3_rej_ok : allFin 7 (fun r =>
    dualB 3 (K16N3RejH.getD r.val []) (K16N3RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K16N3_rejected (r : Fin 7) (z : cube 3) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 3 (K16N3RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K16N3_rej_ok r) z hz

#print axioms K16N3_ok
#print axioms K16N3_cover
#print axioms K16N3_rej_ok
#print axioms K16N3_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K16N3 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=15 (T=535000), N=3.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K15N3Chambers : List ChamberData := [⟨[[881240, -118760, -118760], [-1, 1, 0], [0, -1, 1], [440620, 440620, -559380], [813640, -186360, -186360], [792000, -208000, -208000]], [⟨300000, 207667290600000, [[100000, 100000, 100000], [83907, 83907, 132186], [62400, 105414, 132186]], [[852877290600000, 852877290600000, -1082752709400000], [803160000000000, -2093580000000000, 1290420000000000], [-1448370000000000, 1448370000000000, 0]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 1, 0, 0, [], []⟩]⟩, ⟨150000, 18874260000000, [[50000, 50000, 50000], [31200, 59400, 59400], [31200, 52707, 66093]], [[119269260000000, -31323240000000, -31323240000000], [-100395000000000, 261697500000000, -161302500000000], [0, -211500000000000, 211500000000000]], [⟨true, 5, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[881240, -118760, -118760], [-1, 1, 0], [0, -1, 1], [440620, 440620, -559380], [813640, -186360, -186360], [-792000, 208000, 208000], [-208000, 792000, -208000]], [⟨50000, 91429000000, [[9318, 20341, 20341], [9318, 18651, 22031], [10400, 17569, 22031]], [[1191877100000, 1191877100000, -1513122900000], [-4538077100000, -313077100000, 2391922900000], [3437629000000, -787371000000, -787371000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨50000, 120697100000, [[9318, 20341, 20341], [10400, 19800, 19800], [10400, 17569, 22031]], [[-4417380000000, 1160120000000, 1160120000000], [4538077100000, 313077100000, -2391922900000], [0, -1352500000000, 1352500000000]], [⟨true, 5, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[881240, -118760, -118760], [-1, 1, 0], [0, -1, 1], [440620, 440620, -559380], [-813640, 186360, 186360], [-186360, 813640, -186360], [-792000, 208000, 208000], [-208000, 792000, -208000]], [⟨50000, 285610000000, [[5938, 22031, 22031], [9318, 20341, 20341], [9318, 18651, 22031]], [[-3437629000000, 787371000000, 787371000000], [3723239000000, 3723239000000, -4726761000000], [0, -4225000000000, 4225000000000]], [⟨true, 4, 0, 0, [], []⟩, ⟨true, 3, 0, 0, [], []⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩]

theorem K15N3_ok : chambersOK 3 K15N3Chambers = true := by decide +kernel

theorem K15N3_cell (c : Fin K15N3Chambers.length) :
    chamberB 3 (K15N3Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K15N3_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K15N3_cover (c : Fin K15N3Chambers.length)
    (a : Fin (K15N3Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K15N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K15N3Chambers.getD c.val ⟨[], []⟩) (K15N3_cell c) b).v) :=
  chambers_cover K15N3Chambers K15N3_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K15N3RejH : List (List (List Int)) := [[[881240, -118760, -118760], [-1, 1, 0], [0, -1, 1], [440620, 440620, -559380], [813640, -186360, -186360], [208000, -792000, 208000], [-208000, -208000, 792000]], [[881240, -118760, -118760], [-1, 1, 0], [0, -1, 1], [440620, 440620, -559380], [813640, -186360, -186360], [208000, 208000, -792000]], [[881240, -118760, -118760], [-1, 1, 0], [0, -1, 1], [440620, 440620, -559380], [-813640, 186360, 186360], [-186360, 813640, -186360], [792000, -208000, -208000]], [[881240, -118760, -118760], [-1, 1, 0], [0, -1, 1], [440620, 440620, -559380], [-813640, 186360, 186360], [-186360, 813640, -186360], [208000, -792000, 208000], [-208000, -208000, 792000]], [[881240, -118760, -118760], [-1, 1, 0], [0, -1, 1], [440620, 440620, -559380], [-813640, 186360, 186360], [-186360, 813640, -186360], [208000, 208000, -792000]], [[881240, -118760, -118760], [-1, 1, 0], [0, -1, 1], [440620, 440620, -559380], [186360, -813640, 186360], [-186360, -186360, 813640]], [[881240, -118760, -118760], [-1, 1, 0], [0, -1, 1], [440620, 440620, -559380], [186360, 186360, -813640]]]
def K15N3RejP : List (List Int) := [[0, 17569000000, 0, 10400, 0, 27969, 0], [0, 208000, 416000, 0, 0, 1], [541, 0, 0, 0, 2231, 0, 1690], [8251, 0, 0, 3380, 11631, 0, 3380, 0], [0, 0, 2329500000, 0, 7300, 0, 4659], [0, 3106000000, 0, 3106, 9323, 0], [0, 186360, 372720, 0, 1]]

theorem K15N3_rej_ok : allFin 7 (fun r =>
    dualB 3 (K15N3RejH.getD r.val []) (K15N3RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K15N3_rejected (r : Fin 7) (z : cube 3) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 3 (K15N3RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K15N3_rej_ok r) z hz

#print axioms K15N3_ok
#print axioms K15N3_cover
#print axioms K15N3_rej_ok
#print axioms K15N3_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K15N3 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=17 (T=537000), N=3.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K17N3Chambers : List ChamberData := [⟨[[897160, -102840, -102840], [-1, 1, 0], [0, -1, 1], [448580, 448580, -551420], [828600, -171400, -171400], [792000, -208000, -208000]], [⟨300000, 210690498600000, [[100000, 100000, 100000], [82713, 82713, 134574], [62400, 103026, 134574]], [[820080498600000, 820080498600000, -1008089501400000], [946440000000000, -2165220000000000, 1218780000000000], [-1555830000000000, 1555830000000000, 0]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 1, 0, 0, [], []⟩]⟩, ⟨150000, 22241340000000, [[50000, 50000, 50000], [31200, 59400, 59400], [31200, 51513, 67287]], [[140546340000000, -36911160000000, -36911160000000], [-118305000000000, 270652500000000, -152347500000000], [0, -211500000000000, 211500000000000]], [⟨true, 5, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[897160, -102840, -102840], [-1, 1, 0], [0, -1, 1], [448580, 448580, -551420], [828600, -171400, -171400], [-792000, 208000, 208000], [-208000, 792000, -208000]], [⟨50000, 156831000000, [[8570, 20715, 20715], [8570, 19001, 22429], [10400, 17171, 22429]], [[2052253500000, 2052253500000, -2522746500000], [-5445973500000, -1160973500000, 3414026500000], [3550551000000, -734449000000, -734449000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨50000, 240553500000, [[8570, 20715, 20715], [10400, 19800, 19800], [10400, 17171, 22429]], [[-5205420000000, 1367080000000, 1367080000000], [5445973500000, 1160973500000, -3414026500000], [0, -2287500000000, 2287500000000]], [⟨true, 5, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[897160, -102840, -102840], [-1, 1, 0], [0, -1, 1], [448580, 448580, -551420], [-828600, 171400, 171400], [-171400, 828600, -171400], [-792000, 208000, 208000], [-208000, 792000, -208000]], [⟨50000, 293779600000, [[5142, 22429, 22429], [8570, 20715, 20715], [8570, 19001, 22429]], [[-3550551000000, 734449000000, 734449000000], [3844330600000, 3844330600000, -4725669400000], [0, -4285000000000, 4285000000000]], [⟨true, 4, 0, 0, [], []⟩, ⟨true, 3, 0, 0, [], []⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩]

theorem K17N3_ok : chambersOK 3 K17N3Chambers = true := by decide +kernel

theorem K17N3_cell (c : Fin K17N3Chambers.length) :
    chamberB 3 (K17N3Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K17N3_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K17N3_cover (c : Fin K17N3Chambers.length)
    (a : Fin (K17N3Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K17N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K17N3Chambers.getD c.val ⟨[], []⟩) (K17N3_cell c) b).v) :=
  chambers_cover K17N3Chambers K17N3_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K17N3RejH : List (List (List Int)) := [[[897160, -102840, -102840], [-1, 1, 0], [0, -1, 1], [448580, 448580, -551420], [828600, -171400, -171400], [208000, -792000, 208000], [-208000, -208000, 792000]], [[897160, -102840, -102840], [-1, 1, 0], [0, -1, 1], [448580, 448580, -551420], [828600, -171400, -171400], [208000, 208000, -792000]], [[897160, -102840, -102840], [-1, 1, 0], [0, -1, 1], [448580, 448580, -551420], [-828600, 171400, 171400], [-171400, 828600, -171400], [792000, -208000, -208000]], [[897160, -102840, -102840], [-1, 1, 0], [0, -1, 1], [448580, 448580, -551420], [-828600, 171400, 171400], [-171400, 828600, -171400], [208000, -792000, 208000], [-208000, -208000, 792000]], [[897160, -102840, -102840], [-1, 1, 0], [0, -1, 1], [448580, 448580, -551420], [-828600, 171400, 171400], [-171400, 828600, -171400], [208000, 208000, -792000]], [[897160, -102840, -102840], [-1, 1, 0], [0, -1, 1], [448580, 448580, -551420], [171400, -828600, 171400], [-171400, -171400, 828600]], [[897160, -102840, -102840], [-1, 1, 0], [0, -1, 1], [448580, 448580, -551420], [171400, 171400, -828600]]]
def K17N3RejP : List (List Int) := [[6771, 12029000000, 0, 5258, 0, 17287, 0], [0, 208000, 416000, 0, 0, 1], [915, 0, 0, 0, 2629, 0, 1714], [8601, 0, 0, 3428, 12029, 0, 3428, 0], [10315, 0, 1714000000, 0, 12029, 0, 3428], [10431, 13859000000, 0, 3428, 17287, 0], [0, 171400, 342800, 0, 1]]

theorem K17N3_rej_ok : allFin 7 (fun r =>
    dualB 3 (K17N3RejH.getD r.val []) (K17N3RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K17N3_rejected (r : Fin 7) (z : cube 3) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 3 (K17N3RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K17N3_rej_ok r) z hz

#print axioms K17N3_ok
#print axioms K17N3_cover
#print axioms K17N3_rej_ok
#print axioms K17N3_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K17N3 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=7 (T=530350), N=3.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K7N3Chambers : List ChamberData := [⟨[[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [778360, -221640, -221640], [792000, -208000, -208000], [715680, -284320, -284320]], [⟨75000, 177732450000, [[25000, 25000, 25000], [21681, 21681, 31638], [21324, 22038, 31638]], [[847107450000, 847107450000, -1161017550000], [18000000000000, -19338750000000, 1338750000000], [-18669375000000, 18669375000000, 0]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 1, 0, 0, [], []⟩]⟩, ⟨37500, 165420000000, [[12500, 12500, 12500], [10662, 13419, 13419], [10662, 11019, 15819]], [[2415420000000, -959580000000, -959580000000], [-2250000000000, 2417343750000, -167343750000], [0, -1292343750000, 1292343750000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [778360, -221640, -221640], [792000, -208000, -208000], [-715680, 284320, 284320], [-284320, 715680, -284320]], [⟨50000, 255891100000, [[11082, 19459, 19459], [11082, 17826, 21092], [14216, 14692, 21092]], [[3305116400000, 3305116400000, -4529883600000], [-6226880000000, -2144380000000, 5690620000000], [3177654700000, -904845300000, -904845300000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨50000, 501440000000, [[11082, 19459, 19459], [14216, 17892, 17892], [14216, 14692, 21092]], [[-5725440000000, 2274560000000, 2274560000000], [6226880000000, 2144380000000, -5690620000000], [0, -3917500000000, 3917500000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [-778360, 221640, 221640], [-221640, 778360, -221640], [792000, -208000, -208000], [-715680, 284320, 284320], [-284320, 715680, -284320]], [⟨50000, 55685300000, [[11082, 19459, 19459], [11082, 17826, 21092], [10400, 18508, 21092]], [[719237200000, 719237200000, -985762800000], [2514102800000, -1568397200000, 136602800000], [-3177654700000, 904845300000, 904845300000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨50000, 44057200000, [[11082, 19459, 19459], [10400, 19800, 19800], [10400, 18508, 21092]], [[2558160000000, -671840000000, -671840000000], [-2514102800000, 1568397200000, -136602800000], [0, -852500000000, 852500000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [-778360, 221640, 221640], [-221640, 778360, -221640], [-792000, 208000, 208000], [-208000, 792000, -208000], [-715680, 284320, 284320], [-284320, 715680, -284320]], [⟨12500, 2608225000, [[1954, 5273, 5273], [2600, 4950, 4950], [2600, 4627, 5273]], [[-39971250000, 10497500000, 10497500000], [42579475000, 42579475000, -58358025000], [0, -50468750000, 50468750000]], [⟨true, 6, 0, 0, [], []⟩, ⟨true, 3, 0, 0, [], []⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩]

theorem K7N3_ok : chambersOK 3 K7N3Chambers = true := by decide +kernel

theorem K7N3_cell (c : Fin K7N3Chambers.length) :
    chamberB 3 (K7N3Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K7N3_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K7N3_cover (c : Fin K7N3Chambers.length)
    (a : Fin (K7N3Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K7N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K7N3Chambers.getD c.val ⟨[], []⟩) (K7N3_cell c) b).v) :=
  chambers_cover K7N3Chambers K7N3_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K7N3RejH : List (List (List Int)) := [[[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [778360, -221640, -221640], [792000, -208000, -208000], [284320, -715680, 284320], [-284320, -284320, 715680]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [778360, -221640, -221640], [792000, -208000, -208000], [284320, 284320, -715680]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [778360, -221640, -221640], [-792000, 208000, 208000], [-208000, 792000, -208000]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [778360, -221640, -221640], [208000, -792000, 208000], [-208000, -208000, 792000]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [778360, -221640, -221640], [208000, 208000, -792000]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [-778360, 221640, 221640], [-221640, 778360, -221640], [792000, -208000, -208000], [715680, -284320, -284320]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [-778360, 221640, 221640], [-221640, 778360, -221640], [792000, -208000, -208000], [284320, -715680, 284320], [-284320, -284320, 715680]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [-778360, 221640, 221640], [-221640, 778360, -221640], [792000, -208000, -208000], [284320, 284320, -715680]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [-778360, 221640, 221640], [-221640, 778360, -221640], [-792000, 208000, 208000], [-208000, 792000, -208000], [715680, -284320, -284320]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [-778360, 221640, 221640], [-221640, 778360, -221640], [-792000, 208000, 208000], [-208000, 792000, -208000], [284320, -715680, 284320], [-284320, -284320, 715680]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [-778360, 221640, 221640], [-221640, 778360, -221640], [-792000, 208000, 208000], [-208000, 792000, -208000], [284320, 284320, -715680]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [-778360, 221640, 221640], [-221640, 778360, -221640], [208000, -792000, 208000], [-208000, -208000, 792000]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [-778360, 221640, 221640], [-221640, 778360, -221640], [208000, 208000, -792000]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [221640, -778360, 221640], [-221640, -221640, 778360]], [[843680, -156320, -156320], [-1, 1, 0], [0, -1, 1], [421840, 421840, -578160], [221640, 221640, -778360]]]
def K7N3RejP : List (List Int) := [[0, 1805000000, 0, 1567, 238, 0, 3372, 0], [0, 284320, 568640, 0, 0, 0, 1], [0, 0, 341000000, 0, 9400, 9059, 682], [0, 9059000000, 0, 0, 9400, 8718, 341], [0, 208000, 416000, 0, 0, 1], [0, 0, 1567000000, 0, 6810, 3134, 0, 8377], [0, 0, 0, 341, 2146, 0, 1805, 341, 0], [0, 0, 341000000, 0, 5584, 0, 5243, 682], [0, 0, 0, 0, 0, 0, 3173, 477, 3650], [1073, 0, 0, 646, 0, 0, 1719, 0, 646, 0], [1396, 0, 323000000, 0, 0, 0, 1719, 0, 646], [3713, 0, 0, 1633, 5346, 0, 1633, 0], [9059, 0, 1633000000, 0, 10692, 0, 3266], [0, 1847000000, 0, 1847, 4818, 0], [0, 221640, 443280, 0, 1]]

theorem K7N3_rej_ok : allFin 15 (fun r =>
    dualB 3 (K7N3RejH.getD r.val []) (K7N3RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K7N3_rejected (r : Fin 15) (z : cube 3) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 3 (K7N3RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K7N3_rej_ok r) z hz

#print axioms K7N3_ok
#print axioms K7N3_cover
#print axioms K7N3_rej_ok
#print axioms K7N3_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K7N3 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=9 (T=531000), N=3.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K9N3Chambers : List ChamberData := [⟨[[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [783500, -216500, -216500], [792000, -208000, -208000], [722960, -277040, -277040]], [⟨37500, 51526350000, [[12500, 12500, 12500], [10791, 10791, 15918], [10389, 11193, 15918]], [[239963850000, 239963850000, -325348650000], [2214843750000, -2591718750000, 376875000000], [-2403281250000, 2403281250000, 0]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 1, 0, 0, [], []⟩]⟩, ⟨75000, 1496171250000, [[25000, 25000, 25000], [20778, 27111, 27111], [20778, 22386, 31836]], [[19214921250000, -7363203750000, -7363203750000], [-17718750000000, 20733750000000, -3015000000000], [0, -11874375000000, 11874375000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [783500, -216500, -216500], [792000, -208000, -208000], [-722960, 277040, 277040], [-277040, 722960, -277040]], [⟨100000, 1981474200000, [[21650, 39175, 39175], [21650, 35902, 42448], [27704, 29848, 42448]], [[25698019200000, 25698019200000, -34841980800000], [-49360500000000, -16630500000000, 43909500000000], [25643955000000, -7086045000000, -7086045000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨100000, 3814020000000, [[21650, 39175, 39175], [27704, 36148, 36148], [27704, 29848, 42448]], [[-45546480000000, 17453520000000, 17453520000000], [49360500000000, 16630500000000, -43909500000000], [0, -30270000000000, 30270000000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [-783500, 216500, 216500], [-216500, 783500, -216500], [792000, -208000, -208000], [-722960, 277040, 277040], [-277040, 722960, -277040]], [⟨100000, 278205000000, [[21650, 39175, 39175], [21650, 35902, 42448], [20800, 36752, 42448]], [[3608080000000, 3608080000000, -4891920000000], [22314080000000, -10415920000000, -1915920000000], [-25643955000000, 7086045000000, 7086045000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨100000, 242080000000, [[21650, 39175, 39175], [20800, 39600, 39600], [20800, 36752, 42448]], [[22556160000000, -5923840000000, -5923840000000], [-22314080000000, 10415920000000, 1915920000000], [0, -4250000000000, 4250000000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [-783500, 216500, 216500], [-216500, 783500, -216500], [-792000, 208000, 208000], [-208000, 792000, -208000], [-722960, 277040, 277040], [-277040, 722960, -277040]], [⟨6250, 396050000, [[944, 2653, 2653], [1300, 2475, 2475], [1300, 2297, 2653]], [[-5506875000, 1446250000, 1446250000], [5902925000, 5902925000, -8003325000], [0, -6953125000, 6953125000]], [⟨true, 6, 0, 0, [], []⟩, ⟨true, 3, 0, 0, [], []⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩]

theorem K9N3_ok : chambersOK 3 K9N3Chambers = true := by decide +kernel

theorem K9N3_cell (c : Fin K9N3Chambers.length) :
    chamberB 3 (K9N3Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K9N3_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K9N3_cover (c : Fin K9N3Chambers.length)
    (a : Fin (K9N3Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K9N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K9N3Chambers.getD c.val ⟨[], []⟩) (K9N3_cell c) b).v) :=
  chambers_cover K9N3Chambers K9N3_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K9N3RejH : List (List (List Int)) := [[[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [783500, -216500, -216500], [792000, -208000, -208000], [277040, -722960, 277040], [-277040, -277040, 722960]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [783500, -216500, -216500], [792000, -208000, -208000], [277040, 277040, -722960]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [783500, -216500, -216500], [-792000, 208000, 208000], [-208000, 792000, -208000]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [783500, -216500, -216500], [208000, -792000, 208000], [-208000, -208000, 792000]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [783500, -216500, -216500], [208000, 208000, -792000]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [-783500, 216500, 216500], [-216500, 783500, -216500], [792000, -208000, -208000], [722960, -277040, -277040]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [-783500, 216500, 216500], [-216500, 783500, -216500], [792000, -208000, -208000], [277040, -722960, 277040], [-277040, -277040, 722960]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [-783500, 216500, 216500], [-216500, 783500, -216500], [792000, -208000, -208000], [277040, 277040, -722960]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [-783500, 216500, 216500], [-216500, 783500, -216500], [-792000, 208000, 208000], [-208000, 792000, -208000], [722960, -277040, -277040]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [-783500, 216500, 216500], [-216500, 783500, -216500], [-792000, 208000, 208000], [-208000, 792000, -208000], [277040, -722960, 277040], [-277040, -277040, 722960]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [-783500, 216500, 216500], [-216500, 783500, -216500], [-792000, 208000, 208000], [-208000, 792000, -208000], [277040, 277040, -722960]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [-783500, 216500, 216500], [-216500, 783500, -216500], [208000, -792000, 208000], [-208000, -208000, 792000]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [-783500, 216500, 216500], [-216500, 783500, -216500], [208000, 208000, -792000]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [216500, -783500, 216500], [-216500, -216500, 783500]], [[848960, -151040, -151040], [-1, 1, 0], [0, -1, 1], [424480, 424480, -575520], [216500, 216500, -783500]]]
def K9N3RejP : List (List Int) := [[0, 4099000000, 0, 3027, 1072, 0, 7126, 0], [0, 277040, 554080, 0, 0, 0, 1], [0, 0, 17000000, 0, 752, 735, 34], [0, 735000000, 0, 0, 752, 718, 17], [0, 208000, 416000, 0, 0, 1], [0, 0, 3027000000, 0, 14498, 6054, 0, 17525], [0, 0, 0, 425, 4524, 0, 4099, 425, 0], [0, 0, 425000000, 0, 11896, 0, 11471, 850], [0, 0, 0, 0, 0, 0, 6437, 863, 7300], [1131, 0, 0, 712, 0, 0, 1843, 0, 712, 0], [1487, 0, 356000000, 0, 0, 0, 1843, 0, 712], [2517, 0, 0, 1091, 3608, 0, 1091, 0], [6125, 0, 1091000000, 0, 7216, 0, 2182], [0, 10825000000, 0, 10825, 28776, 0], [0, 216500, 433000, 0, 1]]

theorem K9N3_rej_ok : allFin 15 (fun r =>
    dualB 3 (K9N3RejH.getD r.val []) (K9N3RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K9N3_rejected (r : Fin 15) (z : cube 3) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 3 (K9N3RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K9N3_rej_ok r) z hz

#print axioms K9N3_ok
#print axioms K9N3_cover
#print axioms K9N3_rej_ok
#print axioms K9N3_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K9N3 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=13 (T=533000), N=3.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K13N3Chambers : List ChamberData := [⟨[[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [798600, -201400, -201400], [792000, -208000, -208000], [744060, -255940, -255940]], [⟨300000, 74414158200000, [[100000, 100000, 100000], [85113, 85113, 129774], [76782, 93444, 129774]], [[324344158200000, 324344158200000, -425445841800000], [1089900000000000, -1589760000000000, 499860000000000], [-1339830000000000, 1339830000000000, 0]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 1, 0, 0, [], []⟩]⟩, ⟨300000, 126526491000000, [[100000, 100000, 100000], [76782, 111609, 111609], [76782, 93444, 129774]], [[1216426491000000, -418423509000000, -418423509000000], [-1089900000000000, 1589760000000000, -499860000000000], [0, -1044810000000000, 1044810000000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [798600, -201400, -201400], [792000, -208000, -208000], [-744060, 255940, 255940], [-255940, 744060, -255940]], [⟨50000, 219205650000, [[10400, 19800, 19800], [10400, 17971, 21629], [12797, 15574, 21629]], [[2592235650000, 2592235650000, -3400264350000], [-5994450000000, -1421950000000, 4570550000000], [3621420000000, -951080000000, -951080000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 5, 0, 0, [], []⟩]⟩, ⟨100000, 2902767000000, [[20800, 39600, 39600], [25594, 37203, 37203], [25594, 31148, 43258]], [[-45052833000000, 15497167000000, 15497167000000], [47955600000000, 11375600000000, -36564400000000], [0, -23970000000000, 23970000000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [798600, -201400, -201400], [-792000, 208000, 208000], [-208000, 792000, -208000], [-744060, 255940, 255940], [-255940, 744060, -255940]], [⟨50000, 27456000000, [[10070, 19965, 19965], [10070, 18301, 21629], [10400, 17971, 21629]], [[356878500000, 356878500000, -468121500000], [-3651598500000, 508401500000, 1333401500000], [3322176000000, -837824000000, -837824000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨50000, 30178500000, [[10070, 19965, 19965], [10400, 19800, 19800], [10400, 17971, 21629]], [[-3621420000000, 951080000000, 951080000000], [3651598500000, -508401500000, -1333401500000], [0, -412500000000, 412500000000]], [⟨true, 5, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [-798600, 201400, 201400], [-201400, 798600, -201400], [-792000, 208000, 208000], [-208000, 792000, -208000], [-744060, 255940, 255940], [-255940, 744060, -255940]], [⟨50000, 276889600000, [[6742, 21629, 21629], [10070, 19965, 19965], [10070, 18301, 21629]], [[-3322176000000, 837824000000, 837824000000], [3599065600000, 3599065600000, -4720934400000], [0, -4160000000000, 4160000000000]], [⟨true, 4, 0, 0, [], []⟩, ⟨true, 3, 0, 0, [], []⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩]

theorem K13N3_ok : chambersOK 3 K13N3Chambers = true := by decide +kernel

theorem K13N3_cell (c : Fin K13N3Chambers.length) :
    chamberB 3 (K13N3Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K13N3_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K13N3_cover (c : Fin K13N3Chambers.length)
    (a : Fin (K13N3Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K13N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K13N3Chambers.getD c.val ⟨[], []⟩) (K13N3_cell c) b).v) :=
  chambers_cover K13N3Chambers K13N3_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K13N3RejH : List (List (List Int)) := [[[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [798600, -201400, -201400], [792000, -208000, -208000], [255940, -744060, 255940], [-255940, -255940, 744060]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [798600, -201400, -201400], [792000, -208000, -208000], [255940, 255940, -744060]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [798600, -201400, -201400], [-792000, 208000, 208000], [-208000, 792000, -208000], [744060, -255940, -255940]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [798600, -201400, -201400], [-792000, 208000, 208000], [-208000, 792000, -208000], [255940, -744060, 255940], [-255940, -255940, 744060]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [798600, -201400, -201400], [-792000, 208000, 208000], [-208000, 792000, -208000], [255940, 255940, -744060]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [798600, -201400, -201400], [208000, -792000, 208000], [-208000, -208000, 792000]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [798600, -201400, -201400], [208000, 208000, -792000]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [-798600, 201400, 201400], [-201400, 798600, -201400], [792000, -208000, -208000]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [-798600, 201400, 201400], [-201400, 798600, -201400], [-792000, 208000, 208000], [-208000, 792000, -208000], [744060, -255940, -255940]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [-798600, 201400, 201400], [-201400, 798600, -201400], [-792000, 208000, 208000], [-208000, 792000, -208000], [255940, -744060, 255940], [-255940, -255940, 744060]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [-798600, 201400, 201400], [-201400, 798600, -201400], [-792000, 208000, 208000], [-208000, 792000, -208000], [255940, 255940, -744060]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [-798600, 201400, 201400], [-201400, 798600, -201400], [208000, -792000, 208000], [-208000, -208000, 792000]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [-798600, 201400, 201400], [-201400, 798600, -201400], [208000, 208000, -792000]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [201400, -798600, 201400], [-201400, -201400, 798600]], [[865160, -134840, -134840], [-1, 1, 0], [0, -1, 1], [432580, 432580, -567420], [201400, 201400, -798600]]]
def K13N3RejP : List (List Int) := [[0, 5504000000, 0, 2727, 2777, 0, 8231, 0], [0, 255940, 511880, 0, 0, 0, 1], [0, 0, 0, 0, 799, 909, 0, 110], [0, 0, 0, 2397, 0, 2397, 5174, 7571, 0], [0, 0, 165000000, 0, 7003, 7168, 0, 330], [0, 17971000000, 0, 10400, 0, 28371, 0], [0, 208000, 416000, 0, 0, 1], [165, 0, 0, 0, 1829, 0, 1664], [0, 0, 0, 0, 0, 2397, 27133, 0, 29530], [2587, 0, 0, 1829, 0, 0, 4416, 0, 1829, 0], [7003, 0, 1829000000, 0, 0, 0, 8832, 0, 3658], [7901, 0, 0, 3328, 11229, 0, 3328, 0], [0, 0, 503500000, 0, 1460, 0, 1007], [0, 10070000000, 0, 10070, 28371, 0], [0, 201400, 402800, 0, 1]]

theorem K13N3_rej_ok : allFin 15 (fun r =>
    dualB 3 (K13N3RejH.getD r.val []) (K13N3RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K13N3_rejected (r : Fin 15) (z : cube 3) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 3 (K13N3RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K13N3_rej_ok r) z hz

#print axioms K13N3_ok
#print axioms K13N3_cover
#print axioms K13N3_rej_ok
#print axioms K13N3_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K13N3 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=6 (T=530000), N=3.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K6N3Chambers : List ChamberData := [⟨[[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [776070, -223930, -223930], [792000, -208000, -208000], [712100, -287900, -287900]], [⟨120000, 282258000000, [[40000, 40000, 40000], [34773, 34773, 50454], [34548, 34998, 50454]], [[1362258000000, 1362258000000, -1877742000000], [74188800000000, -76348800000000, 2160000000000], [-75268800000000, 75268800000000, 0]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 1, 0, 0, [], []⟩]⟩, ⟨60000, 631995840000, [[20000, 20000, 20000], [17274, 21363, 21363], [17274, 17499, 25227]], [[9905595840000, -4004804160000, -4004804160000], [-9273600000000, 9543600000000, -270000000000], [0, -4906800000000, 4906800000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [776070, -223930, -223930], [792000, -208000, -208000], [-712100, 287900, 287900], [-287900, 712100, -287900]], [⟨200000, 16588700400000, [[44786, 77607, 77607], [44786, 71124, 84090], [57580, 58330, 84090]], [[215169492000000, 215169492000000, -296590508000000], [-399831264000000, -140511264000000, 371248736000000], [201250472400000, -58069527600000, -58069527600000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨200000, 32957344000000, [[44786, 77607, 77607], [57580, 71210, 71210], [57580, 58330, 84090]], [[-366873920000000, 148326080000000, 148326080000000], [399831264000000, 140511264000000, -371248736000000], [0, -255880000000000, 255880000000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [-776070, 223930, 223930], [-223930, 776070, -223930], [792000, -208000, -208000], [-712100, 287900, 287900], [-287900, 712100, -287900]], [⟨200000, 4130967600000, [[44786, 77607, 77607], [44786, 71124, 84090], [41600, 74310, 84090]], [[53582148000000, 53582148000000, -73857852000000], [151799292000000, -107520708000000, 19919292000000], [-201250472400000, 58069527600000, 58069527600000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨200000, 3115908000000, [[44786, 77607, 77607], [41600, 79200, 79200], [41600, 74310, 84090]], [[154915200000000, -40684800000000, -40684800000000], [-151799292000000, 107520708000000, -19919292000000], [0, -63720000000000, 63720000000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [-776070, 223930, 223930], [-223930, 776070, -223930], [-792000, 208000, 208000], [-208000, 792000, -208000], [-712100, 287900, 287900], [-287900, 712100, -287900]], [⟨20000, 9564840000, [[3182, 8409, 8409], [4160, 7920, 7920], [4160, 7431, 8409]], [[-154915200000, 40684800000, 40684800000], [164480040000, 164480040000, -226719960000], [0, -195600000000, 195600000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨true, 3, 0, 0, [], []⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩]

theorem K6N3_ok : chambersOK 3 K6N3Chambers = true := by decide +kernel

theorem K6N3_cell (c : Fin K6N3Chambers.length) :
    chamberB 3 (K6N3Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K6N3_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K6N3_cover (c : Fin K6N3Chambers.length)
    (a : Fin (K6N3Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K6N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K6N3Chambers.getD c.val ⟨[], []⟩) (K6N3_cell c) b).v) :=
  chambers_cover K6N3Chambers K6N3_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K6N3RejH : List (List (List Int)) := [[[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [776070, -223930, -223930], [792000, -208000, -208000], [287900, -712100, 287900], [-287900, -287900, 712100]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [776070, -223930, -223930], [792000, -208000, -208000], [287900, 287900, -712100]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [776070, -223930, -223930], [-792000, 208000, 208000], [-208000, 792000, -208000]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [776070, -223930, -223930], [208000, -792000, 208000], [-208000, -208000, 792000]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [776070, -223930, -223930], [208000, 208000, -792000]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [-776070, 223930, 223930], [-223930, 776070, -223930], [792000, -208000, -208000], [712100, -287900, -287900]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [-776070, 223930, 223930], [-223930, 776070, -223930], [792000, -208000, -208000], [287900, -712100, 287900], [-287900, -287900, 712100]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [-776070, 223930, 223930], [-223930, 776070, -223930], [792000, -208000, -208000], [287900, 287900, -712100]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [-776070, 223930, 223930], [-223930, 776070, -223930], [-792000, 208000, 208000], [-208000, 792000, -208000], [712100, -287900, -287900]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [-776070, 223930, 223930], [-223930, 776070, -223930], [-792000, 208000, 208000], [-208000, 792000, -208000], [287900, -712100, 287900], [-287900, -287900, 712100]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [-776070, 223930, 223930], [-223930, 776070, -223930], [-792000, 208000, 208000], [-208000, 792000, -208000], [287900, 287900, -712100]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [-776070, 223930, 223930], [-223930, 776070, -223930], [208000, -792000, 208000], [-208000, -208000, 792000]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [-776070, 223930, 223930], [-223930, 776070, -223930], [208000, 208000, -792000]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [223930, -776070, 223930], [-223930, -223930, 776070]], [[840900, -159100, -159100], [-1, 1, 0], [0, -1, 1], [420450, 420450, -579550], [223930, 223930, -776070]]]
def K6N3RejP : List (List Int) := [[0, 6772000000, 0, 6397, 375, 0, 13169, 0], [0, 287900, 575800, 0, 0, 0, 1], [0, 0, 1593000000, 0, 37600, 36007, 3186], [0, 36007000000, 0, 0, 37600, 34414, 1593], [0, 208000, 416000, 0, 0, 1], [0, 0, 6397000000, 0, 26424, 12794, 0, 32821], [0, 0, 0, 1593, 8365, 0, 6772, 1593, 0], [0, 0, 1593000000, 0, 21620, 0, 20027, 3186], [0, 0, 0, 0, 0, 0, 5041, 799, 5840], [1673, 0, 0, 978, 0, 0, 2651, 0, 978, 0], [2162, 0, 489000000, 0, 0, 0, 2651, 0, 978], [14762, 0, 0, 6483, 21245, 0, 6483, 0], [36007, 0, 6483000000, 0, 42490, 0, 12966], [0, 22393000000, 0, 22393, 57955, 0], [0, 223930, 447860, 0, 1]]

theorem K6N3_rej_ok : allFin 15 (fun r =>
    dualB 3 (K6N3RejH.getD r.val []) (K6N3RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K6N3_rejected (r : Fin 15) (z : cube 3) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 3 (K6N3RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K6N3_rej_ok r) z hz

#print axioms K6N3_ok
#print axioms K6N3_cover
#print axioms K6N3_rej_ok
#print axioms K6N3_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K6N3 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=14 (T=534000), N=3.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K14N3Chambers : List ChamberData := [⟨[[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [806140, -193860, -193860], [792000, -208000, -208000], [754840, -245160, -245160]], [⟨300000, 101872672200000, [[100000, 100000, 100000], [84507, 84507, 130986], [73548, 95466, 130986]], [[430642672200000, 430642672200000, -555667327800000], [1065600000000000, -1723140000000000, 657540000000000], [-1394370000000000, 1394370000000000, 0]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 1, 0, 0, [], []⟩]⟩, ⟨150000, 17617032000000, [[50000, 50000, 50000], [36774, 56613, 56613], [36774, 47733, 65493]], [[150817032000000, -48982968000000, -48982968000000], [-133200000000000, 215392500000000, -82192500000000], [0, -148792500000000, 148792500000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [806140, -193860, -193860], [792000, -208000, -208000], [-754840, 245160, 245160], [-245160, 754840, -245160]], [⟨50000, 188679900000, [[10400, 19800, 19800], [10400, 17769, 21831], [12258, 15911, 21831]], [[2028099900000, 2028099900000, -2616900100000], [-5860800000000, -783300000000, 3861700000000], [4021380000000, -1056120000000, -1056120000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 5, 0, 0, [], []⟩]⟩, ⟨50000, 274984000000, [[10400, 19800, 19800], [12258, 18871, 18871], [12258, 15911, 21831]], [[-5585816000000, 1814184000000, 1814184000000], [5860800000000, 783300000000, -3861700000000], [0, -2322500000000, 2322500000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [806140, -193860, -193860], [-792000, 208000, 208000], [-208000, 792000, -208000], [-754840, 245160, 245160], [-245160, 754840, -245160]], [⟨100000, 474397000000, [[19386, 40307, 40307], [19386, 36952, 43662], [20800, 35538, 43662]], [[6173806800000, 6173806800000, -7966193200000], [-32745406800000, 804593200000, 14944593200000], [27045997000000, -6504003000000, -6504003000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨100000, 574366800000, [[19386, 40307, 40307], [20800, 39600, 39600], [20800, 35538, 43662]], [[-32171040000000, 8448960000000, 8448960000000], [32745406800000, -804593200000, -14944593200000], [0, -7070000000000, 7070000000000]], [⟨true, 5, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [-806140, 193860, 193860], [-193860, 806140, -193860], [-792000, 208000, 208000], [-208000, 792000, -208000], [-754840, 245160, 245160], [-245160, 754840, -245160]], [⟨100000, 2251205000000, [[12676, 43662, 43662], [19386, 40307, 40307], [19386, 36952, 43662]], [[-27045997000000, 6504003000000, 6504003000000], [29297202000000, 29297202000000, -37802798000000], [0, -33550000000000, 33550000000000]], [⟨true, 4, 0, 0, [], []⟩, ⟨true, 3, 0, 0, [], []⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩]

theorem K14N3_ok : chambersOK 3 K14N3Chambers = true := by decide +kernel

theorem K14N3_cell (c : Fin K14N3Chambers.length) :
    chamberB 3 (K14N3Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K14N3_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K14N3_cover (c : Fin K14N3Chambers.length)
    (a : Fin (K14N3Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K14N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K14N3Chambers.getD c.val ⟨[], []⟩) (K14N3_cell c) b).v) :=
  chambers_cover K14N3Chambers K14N3_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K14N3RejH : List (List (List Int)) := [[[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [806140, -193860, -193860], [792000, -208000, -208000], [245160, -754840, 245160], [-245160, -245160, 754840]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [806140, -193860, -193860], [792000, -208000, -208000], [245160, 245160, -754840]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [806140, -193860, -193860], [-792000, 208000, 208000], [-208000, 792000, -208000], [754840, -245160, -245160]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [806140, -193860, -193860], [-792000, 208000, 208000], [-208000, 792000, -208000], [245160, -754840, 245160], [-245160, -245160, 754840]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [806140, -193860, -193860], [-792000, 208000, 208000], [-208000, 792000, -208000], [245160, 245160, -754840]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [806140, -193860, -193860], [208000, -792000, 208000], [-208000, -208000, 792000]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [806140, -193860, -193860], [208000, 208000, -792000]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [-806140, 193860, 193860], [-193860, 806140, -193860], [792000, -208000, -208000]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [-806140, 193860, 193860], [-193860, 806140, -193860], [-792000, 208000, 208000], [-208000, 792000, -208000], [754840, -245160, -245160]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [-806140, 193860, 193860], [-193860, 806140, -193860], [-792000, 208000, 208000], [-208000, 792000, -208000], [245160, -754840, 245160], [-245160, -245160, 754840]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [-806140, 193860, 193860], [-193860, 806140, -193860], [-792000, 208000, 208000], [-208000, 792000, -208000], [245160, 245160, -754840]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [-806140, 193860, 193860], [-193860, 806140, -193860], [208000, -792000, 208000], [-208000, -208000, 792000]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [-806140, 193860, 193860], [-193860, 806140, -193860], [208000, 208000, -792000]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [193860, -806140, 193860], [-193860, -193860, 806140]], [[873240, -126760, -126760], [-1, 1, 0], [0, -1, 1], [436620, 436620, -563380], [193860, 193860, -806140]]]
def K14N3RejP : List (List Int) := [[0, 6218000000, 0, 2565, 3653, 0, 8783, 0], [0, 245160, 490320, 0, 0, 0, 1], [0, 0, 0, 0, 1858, 2565, 0, 707], [0, 0, 0, 1858, 0, 1858, 5511, 7369, 0], [0, 0, 707000000, 0, 15084, 15791, 0, 1414], [0, 17769000000, 0, 10400, 0, 28169, 0], [0, 208000, 416000, 0, 0, 1], [707, 0, 0, 0, 4062, 0, 3355], [0, 0, 0, 0, 0, 1858, 28049, 0, 29907], [0, 0, 0, 10400, 0, 0, 15911, 0, 10400, 0], [0, 0, 2600000000, 0, 0, 0, 6371, 0, 5200], [8076, 0, 0, 3355, 11431, 0, 3355, 0], [0, 0, 4846500000, 0, 14600, 0, 9693], [0, 9693000000, 0, 9693, 28169, 0], [0, 193860, 387720, 0, 1]]

theorem K14N3_rej_ok : allFin 15 (fun r =>
    dualB 3 (K14N3RejH.getD r.val []) (K14N3RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K14N3_rejected (r : Fin 15) (z : cube 3) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 3 (K14N3RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K14N3_rej_ok r) z hz

#print axioms K14N3_ok
#print axioms K14N3_cover
#print axioms K14N3_rej_ok
#print axioms K14N3_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K14N3 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=8 (T=530700), N=3.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K8N3Chambers : List ChamberData := [⟨[[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [781020, -218980, -218980], [792000, -208000, -208000], [719520, -280480, -280480]], [⟨300000, 19157077800000, [[100000, 100000, 100000], [86511, 86511, 126978], [84144, 88878, 126978]], [[90167077800000, 90167077800000, -122862922200000], [1143000000000000, -1285020000000000, 142020000000000], [-1214010000000000, 1214010000000000, 0]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 1, 0, 0, [], []⟩]⟩, ⟨150000, 11327130000000, [[50000, 50000, 50000], [42072, 53964, 53964], [42072, 44439, 63489]], [[154202130000000, -60110370000000, -60110370000000], [-142875000000000, 160627500000000, -17752500000000], [0, -89190000000000, 89190000000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [781020, -218980, -218980], [792000, -208000, -208000], [-719520, 280480, 280480], [-280480, 719520, -280480]], [⟨100000, 2014125000000, [[21898, 39051, 39051], [21898, 35776, 42326], [28048, 29626, 42326]], [[26030490000000, 26030490000000, -35469510000000], [-49594770000000, -16844770000000, 44655230000000], [25578405000000, -7171595000000, -7171595000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨100000, 3905250000000, [[21898, 39051, 39051], [28048, 35976, 35976], [28048, 29626, 42326]], [[-45689520000000, 17810480000000, 17810480000000], [49594770000000, 16844770000000, -44655230000000], [0, -30750000000000, 30750000000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [-781020, 218980, 218980], [-218980, 781020, -218980], [792000, -208000, -208000], [-719520, 280480, 280480], [-280480, 719520, -280480]], [⟨100000, 359595000000, [[21898, 39051, 39051], [21898, 35776, 42326], [20800, 36874, 42326]], [[4647394800000, 4647394800000, -6332605200000], [21290605200000, -11459394800000, -479394800000], [-25578405000000, 7171595000000, 7171595000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨100000, 299314800000, [[21898, 39051, 39051], [20800, 39600, 39600], [20800, 36874, 42326]], [[21589920000000, -5670080000000, -5670080000000], [-21290605200000, 11459394800000, 479394800000], [0, -5490000000000, 5490000000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [-781020, 218980, 218980], [-218980, 781020, -218980], [-792000, 208000, 208000], [-208000, 792000, -208000], [-719520, 280480, 280480], [-280480, 719520, -280480]], [⟨50000, 185776900000, [[7674, 21163, 21163], [10400, 19800, 19800], [10400, 18437, 21163]], [[-2698740000000, 708760000000, 708760000000], [2884516900000, 2884516900000, -3930483100000], [0, -3407500000000, 3407500000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨true, 3, 0, 0, [], []⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩]

theorem K8N3_ok : chambersOK 3 K8N3Chambers = true := by decide +kernel

theorem K8N3_cell (c : Fin K8N3Chambers.length) :
    chamberB 3 (K8N3Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K8N3_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K8N3_cover (c : Fin K8N3Chambers.length)
    (a : Fin (K8N3Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K8N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K8N3Chambers.getD c.val ⟨[], []⟩) (K8N3_cell c) b).v) :=
  chambers_cover K8N3Chambers K8N3_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K8N3RejH : List (List (List Int)) := [[[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [781020, -218980, -218980], [792000, -208000, -208000], [280480, -719520, 280480], [-280480, -280480, 719520]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [781020, -218980, -218980], [792000, -208000, -208000], [280480, 280480, -719520]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [781020, -218980, -218980], [-792000, 208000, 208000], [-208000, 792000, -208000]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [781020, -218980, -218980], [208000, -792000, 208000], [-208000, -208000, 792000]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [781020, -218980, -218980], [208000, 208000, -792000]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [-781020, 218980, 218980], [-218980, 781020, -218980], [792000, -208000, -208000], [719520, -280480, -280480]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [-781020, 218980, 218980], [-218980, 781020, -218980], [792000, -208000, -208000], [280480, -719520, 280480], [-280480, -280480, 719520]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [-781020, 218980, 218980], [-218980, 781020, -218980], [792000, -208000, -208000], [280480, 280480, -719520]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [-781020, 218980, 218980], [-218980, 781020, -218980], [-792000, 208000, 208000], [-208000, 792000, -208000], [719520, -280480, -280480]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [-781020, 218980, 218980], [-218980, 781020, -218980], [-792000, 208000, 208000], [-208000, 792000, -208000], [280480, -719520, 280480], [-280480, -280480, 719520]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [-781020, 218980, 218980], [-218980, 781020, -218980], [-792000, 208000, 208000], [-208000, 792000, -208000], [280480, 280480, -719520]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [-781020, 218980, 218980], [-218980, 781020, -218980], [208000, -792000, 208000], [-208000, -208000, 792000]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [-781020, 218980, 218980], [-218980, 781020, -218980], [208000, 208000, -792000]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [218980, -781020, 218980], [-218980, -218980, 781020]], [[846520, -153480, -153480], [-1, 1, 0], [0, -1, 1], [423260, 423260, -576740], [218980, 218980, -781020]]]
def K8N3RejP : List (List Int) := [[0, 1288000000, 0, 1025, 263, 0, 2313, 0], [0, 280480, 560960, 0, 0, 0, 1], [0, 0, 549000000, 0, 18800, 18251, 1098], [0, 18251000000, 0, 0, 18800, 17702, 549], [0, 208000, 416000, 0, 0, 1], [0, 0, 3075000000, 0, 14078, 6150, 0, 17153], [0, 0, 0, 183, 1471, 0, 1288, 183, 0], [0, 0, 549000000, 0, 11552, 0, 11003, 1098], [0, 0, 0, 0, 0, 0, 3197, 453, 3650], [4413, 0, 0, 2726, 0, 0, 7139, 0, 2726, 0], [5776, 0, 1363000000, 0, 0, 0, 7139, 0, 2726], [7488, 0, 0, 3275, 10763, 0, 3275, 0], [18251, 0, 3275000000, 0, 21526, 0, 6550], [0, 10949000000, 0, 10949, 28837, 0], [0, 218980, 437960, 0, 1]]

theorem K8N3_rej_ok : allFin 15 (fun r =>
    dualB 3 (K8N3RejH.getD r.val []) (K8N3RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K8N3_rejected (r : Fin 15) (z : cube 3) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 3 (K8N3RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K8N3_rej_ok r) z hz

#print axioms K8N3_ok
#print axioms K8N3_cover
#print axioms K8N3_rej_ok
#print axioms K8N3_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K8N3 {← IO.monoMsNow}\n"

section


/-! Private certificate of package E for the high row k=12 (T=532500), N=3.
Data generated with the conventions of research/dhl37/target168_gateaudit_high_closed.py;
every statement below is checked by the Lean kernel. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
open Finset

set_option maxHeartbeats 500000000

/-- The retained chambers of this (k,N) branch, with their exact integer walls. -/
def K12N3Chambers : List ChamberData := [⟨[[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [794590, -205410, -205410], [792000, -208000, -208000], [738440, -261560, -261560]], [⟨600000, 486327243600000, [[200000, 200000, 200000], [170829, 170829, 258342], [156936, 184722, 258342]], [[2153487243600000, 2153487243600000, -2847992756400000], [8834400000000000, -12168720000000000, 3334320000000000], [-10501560000000000, 10501560000000000, 0]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 1, 0, 0, [], []⟩]⟩, ⟨300000, 118888938000000, [[100000, 100000, 100000], [78468, 110766, 110766], [78468, 92361, 129171]], [[1223188938000000, -433261062000000, -433261062000000], [-1104300000000000, 1521090000000000, -416790000000000], [0, -968940000000000, 968940000000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [794590, -205410, -205410], [792000, -208000, -208000], [-738440, 261560, 261560], [-261560, 738440, -261560]], [⟨100000, 1851569200000, [[20800, 39600, 39600], [20800, 36143, 43057], [26156, 30787, 43057]], [[23061329200000, 23061329200000, -30498670800000], [-48589200000000, -14019200000000, 39540800000000], [27379440000000, -7190560000000, -7190560000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 5, 0, 0, [], []⟩]⟩, ⟨100000, 3285906000000, [[20800, 39600, 39600], [26156, 36922, 36922], [26156, 30787, 43057]], [[-45303294000000, 16046706000000, 16046706000000], [48589200000000, 14019200000000, -39540800000000], [0, -26780000000000, 26780000000000]], [⟨true, 6, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [794590, -205410, -205410], [-792000, 208000, 208000], [-208000, 792000, -208000], [-738440, 261560, 261560], [-261560, 738440, -261560]], [⟨200000, 689458000000, [[41082, 79459, 79459], [41082, 72804, 86114], [41600, 72286, 86114]], [[8921410400000, 8921410400000, -11798589600000], [-219751810400000, 46448189600000, 67168189600000], [211519858000000, -54680142000000, -54680142000000]], [⟨true, 3, 0, 0, [], []⟩, ⟨false, 0, 1, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 4, 0, 0, [], []⟩]⟩, ⟨200000, 716290400000, [[41082, 79459, 79459], [41600, 79200, 79200], [41600, 72286, 86114]], [[-219035520000000, 57524480000000, 57524480000000], [219751810400000, -46448189600000, -67168189600000], [0, -10360000000000, 10360000000000]], [⟨true, 5, 0, 0, [], []⟩, ⟨false, 0, 0, 1, [0, 0, 2], [0, 0, 2]⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩, ⟨[[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [-794590, 205410, 205410], [-205410, 794590, -205410], [-792000, 208000, 208000], [-208000, 792000, -208000], [-738440, 261560, 261560], [-261560, 738440, -261560]], [⟨200000, 17715610000000, [[27772, 86114, 86114], [41082, 79459, 79459], [41082, 72804, 86114]], [[-211519858000000, 54680142000000, 54680142000000], [229235468000000, 229235468000000, -303164532000000], [0, -266200000000000, 266200000000000]], [⟨true, 4, 0, 0, [], []⟩, ⟨true, 3, 0, 0, [], []⟩, ⟨true, 2, 0, 0, [], []⟩]⟩]⟩]

theorem K12N3_ok : chambersOK 3 K12N3Chambers = true := by decide +kernel

theorem K12N3_cell (c : Fin K12N3Chambers.length) :
    chamberB 3 (K12N3Chambers.getD c.val ⟨[], []⟩) = true :=
  chambersOK_cell K12N3_ok c

/-- Every retained chamber of this (k,N) branch is covered almost everywhere by its
own top simplices, on the actual walls of that chamber. -/
theorem K12N3_cover (c : Fin K12N3Chambers.length)
    (a : Fin (K12N3Chambers.getD c.val ⟨[], []⟩).cells.length) :
    ∀ᵐ z : cube 2, openRoom (wallsOf (rowsOf 3 (K12N3Chambers.getD c.val ⟨[], []⟩).H)) (finish z) →
      ∃ b, z ∈ shell ((cellOf (K12N3Chambers.getD c.val ⟨[], []⟩) (K12N3_cell c) b).v) :=
  chambers_cover K12N3Chambers K12N3_ok c a

/-- The missing partial-rank branches of this (k,N) branch. -/
def K12N3RejH : List (List (List Int)) := [[[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [794590, -205410, -205410], [792000, -208000, -208000], [261560, -738440, 261560], [-261560, -261560, 738440]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [794590, -205410, -205410], [792000, -208000, -208000], [261560, 261560, -738440]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [794590, -205410, -205410], [-792000, 208000, 208000], [-208000, 792000, -208000], [738440, -261560, -261560]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [794590, -205410, -205410], [-792000, 208000, 208000], [-208000, 792000, -208000], [261560, -738440, 261560], [-261560, -261560, 738440]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [794590, -205410, -205410], [-792000, 208000, 208000], [-208000, 792000, -208000], [261560, 261560, -738440]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [794590, -205410, -205410], [208000, -792000, 208000], [-208000, -208000, 792000]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [794590, -205410, -205410], [208000, 208000, -792000]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [-794590, 205410, 205410], [-205410, 794590, -205410], [792000, -208000, -208000]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [-794590, 205410, 205410], [-205410, 794590, -205410], [-792000, 208000, 208000], [-208000, 792000, -208000], [738440, -261560, -261560]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [-794590, 205410, 205410], [-205410, 794590, -205410], [-792000, 208000, 208000], [-208000, 792000, -208000], [261560, -738440, 261560], [-261560, -261560, 738440]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [-794590, 205410, 205410], [-205410, 794590, -205410], [-792000, 208000, 208000], [-208000, 792000, -208000], [261560, 261560, -738440]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [-794590, 205410, 205410], [-205410, 794590, -205410], [208000, -792000, 208000], [-208000, -208000, 792000]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [-794590, 205410, 205410], [-205410, 794590, -205410], [208000, 208000, -792000]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [205410, -794590, 205410], [-205410, -205410, 794590]], [[861140, -138860, -138860], [-1, 1, 0], [0, -1, 1], [430570, 430570, -569430], [205410, 205410, -794590]]]
def K12N3RejP : List (List Int) := [[0, 10246000000, 0, 5615, 4631, 0, 15861, 0], [0, 261560, 523120, 0, 0, 0, 1], [0, 0, 0, 0, 5356, 5615, 0, 259], [0, 0, 0, 5356, 0, 5356, 9987, 15343, 0], [0, 0, 259000000, 0, 26888, 27147, 0, 518], [0, 15602000000, 0, 259, 15343, 15861, 0], [0, 208000, 416000, 0, 0, 1], [259, 0, 0, 0, 6914, 0, 6655], [0, 0, 0, 0, 0, 5356, 53303, 0, 58659], [9987, 0, 0, 6914, 0, 0, 16901, 0, 6914, 0], [13444, 0, 3457000000, 0, 0, 0, 16901, 0, 6914], [15602, 0, 0, 6655, 22257, 0, 6655, 0], [37859, 0, 6655000000, 0, 44514, 0, 13310], [0, 6847000000, 0, 6847, 18981, 0], [0, 205410, 410820, 0, 1]]

theorem K12N3_rej_ok : allFin 15 (fun r =>
    dualB 3 (K12N3RejH.getD r.val []) (K12N3RejP.getD r.val [])) = true := by decide +kernel

/-- Every missing partial-rank branch of this (k,N) is empty. -/
theorem K12N3_rejected (r : Fin 15) (z : cube 3) (hz : ∀ j, 0 ≤ z j) :
    ¬ openRoom (wallsOf (rowsOf 3 (K12N3RejH.getD r.val []))) z :=
  rejected_empty (allFin_true K12N3_rej_ok r) z hz

#print axioms K12N3_ok
#print axioms K12N3_cover
#print axioms K12N3_rej_ok
#print axioms K12N3_rejected
end
end PrimeGap37.ExtE

end
run_cmd do IO.FS.writeFile ".tools/target168-ext-E/logs/Small.stage" s!"K12N3 {← IO.monoMsNow}\n"
