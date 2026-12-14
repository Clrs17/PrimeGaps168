import Mathlib

 

noncomputable section

namespace PrimeGap37.SwitchFive

 

 
def SortedTimes (t : Fin 5 → ℝ) : Prop :=
  t 0 ≤ t 1 ∧ t 1 ≤ t 2 ∧ t 2 ≤ t 3 ∧ t 3 ≤ t 4

 
def SumOne (t : Fin 5 → ℝ) : Prop := ∑ i : Fin 5, t i = 1

 
def FiveRegion (a : ℝ) (t : Fin 5 → ℝ) : Prop :=
  SortedTimes t ∧ SumOne t ∧ t 3 + t 4 < a

 
def FiveClosed (a : ℝ) (t : Fin 5 → ℝ) : Prop :=
  SortedTimes t ∧ SumOne t ∧ t 3 + t 4 ≤ a

 
def gapLinear (d : Fin 4 → ℝ) : ℝ := 2 * d 0 + 4 * d 1 + 6 * d 2 + 3 * d 3

 
def GapRegion (a : ℝ) (d : Fin 4 → ℝ) : Prop :=
  (∀ j : Fin 4, 0 ≤ d j) ∧ gapLinear d < 5 * a - 2

 
def GapClosed (a : ℝ) (d : Fin 4 → ℝ) : Prop :=
  (∀ j : Fin 4, 0 ≤ d j) ∧ gapLinear d ≤ 5 * a - 2

 

 
def cumGap (d : Fin 4 → ℝ) (i : Fin 5) : ℝ :=
  if i.val = 0 then 0
  else if i.val = 1 then d 0
  else if i.val = 2 then d 0 + d 1
  else if i.val = 3 then d 0 + d 1 + d 2
  else d 0 + d 1 + d 2 + d 3

 
def gapToTimes (d : Fin 4 → ℝ) : Fin 5 → ℝ :=
  fun i => (1 - 4 * d 0 - 3 * d 1 - 2 * d 2 - d 3) / 5 + cumGap d i

 
def timesToGap (t : Fin 5 → ℝ) : Fin 4 → ℝ :=
  fun j => if j.val = 0 then t 1 - t 0
  else if j.val = 1 then t 2 - t 1
  else if j.val = 2 then t 3 - t 2
  else t 4 - t 3

 
theorem gapToTimes_sum (d : Fin 4 → ℝ) : SumOne (gapToTimes d) := by
  unfold SumOne
  simp only [Fin.sum_univ_five]
  simp [gapToTimes, cumGap]
  ring

 
theorem timesToGap_gapToTimes (d : Fin 4 → ℝ) : timesToGap (gapToTimes d) = d := by
  ext j
  fin_cases j <;> simp [timesToGap, gapToTimes, cumGap]

 
theorem gapToTimes_timesToGap (t : Fin 5 → ℝ) (h : SumOne t) :
    gapToTimes (timesToGap t) = t := by
  have h' : t 0 + t 1 + t 2 + t 3 + t 4 = 1 := by
    unfold SumOne at h
    simpa [Fin.sum_univ_five] using h
  ext i
  fin_cases i <;> simp [gapToTimes, cumGap, timesToGap] <;> linarith

 

 
theorem sorted_iff_gaps (t : Fin 5 → ℝ) :
    SortedTimes t ↔ ∀ j : Fin 4, 0 ≤ timesToGap t j := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ j
    fin_cases j <;> simp [timesToGap] <;> linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [timesToGap] at h0 h1 h2 h3
    unfold SortedTimes
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

 
theorem gapToTimes_sorted (d : Fin 4 → ℝ) :
    SortedTimes (gapToTimes d) ↔ ∀ j : Fin 4, 0 ≤ d j := by
  rw [sorted_iff_gaps, timesToGap_gapToTimes]

 
theorem maxPair_iff (a : ℝ) (d : Fin 4 → ℝ) :
    gapToTimes d 3 + gapToTimes d 4 < a ↔ gapLinear d < 5 * a - 2 := by
  simp [gapToTimes, cumGap, gapLinear]
  constructor <;> intro h <;> linarith

 
theorem maxPair_iff_closed (a : ℝ) (d : Fin 4 → ℝ) :
    gapToTimes d 3 + gapToTimes d 4 ≤ a ↔ gapLinear d ≤ 5 * a - 2 := by
  simp [gapToTimes, cumGap, gapLinear]
  constructor <;> intro h <;> linarith

 
theorem maxPair_times_iff (a : ℝ) (t : Fin 5 → ℝ) (h : SumOne t) :
    t 3 + t 4 < a ↔ gapLinear (timesToGap t) < 5 * a - 2 := by
  have h' : t 0 + t 1 + t 2 + t 3 + t 4 = 1 := by
    unfold SumOne at h
    simpa [Fin.sum_univ_five] using h
  simp [gapLinear, timesToGap]
  constructor <;> intro hh <;> linarith

 
theorem fiveRegion_gapToTimes (a : ℝ) (d : Fin 4 → ℝ) :
    FiveRegion a (gapToTimes d) ↔ GapRegion a d := by
  unfold FiveRegion GapRegion
  simp only [gapToTimes_sorted, maxPair_iff, gapToTimes_sum]
  tauto

 
theorem fiveClosed_gapToTimes (a : ℝ) (d : Fin 4 → ℝ) :
    FiveClosed a (gapToTimes d) ↔ GapClosed a d := by
  unfold FiveClosed GapClosed
  simp only [gapToTimes_sorted, maxPair_iff_closed, gapToTimes_sum]
  tauto

 
theorem fiveRegion_iff (a : ℝ) (t : Fin 5 → ℝ) (h : SumOne t) :
    FiveRegion a t ↔ GapRegion a (timesToGap t) := by
  unfold FiveRegion GapRegion
  simp only [sorted_iff_gaps, maxPair_times_iff a t h]
  tauto

 

 
theorem times_gt (a : ℝ) (t : Fin 5 → ℝ) (h : FiveRegion a t) (i : Fin 5) :
    1 - 2 * a < t i := by
  obtain ⟨hs, hsum, hmax⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hsum' : t 0 + t 1 + t 2 + t 3 + t 4 = 1 := by
    unfold SumOne at hsum
    simpa [Fin.sum_univ_five] using hsum
  have h0 : 1 - 2 * a < t 0 := by linarith
  fin_cases i <;> dsimp <;> linarith

 
theorem times_ge (a : ℝ) (t : Fin 5 → ℝ) (h : FiveClosed a t) (i : Fin 5) :
    1 - 2 * a ≤ t i := by
  obtain ⟨hs, hsum, hmax⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hsum' : t 0 + t 1 + t 2 + t 3 + t 4 = 1 := by
    unfold SumOne at hsum
    simpa [Fin.sum_univ_five] using hsum
  have h0 : 1 - 2 * a ≤ t 0 := by linarith
  fin_cases i <;> dsimp <;> linarith

 

 
def gapMat : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => -((4 : ℝ) - (j.val : ℝ)) / 5 + (if j.val < i.val then 1 else 0)

 
theorem gapMat_det : gapMat.det = 1 / 5 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, gapMat, Fin.succAbove]
  ring

 
theorem gapMat_det_abs : |gapMat.det| = 1 / 5 := by
  rw [gapMat_det]
  norm_num

 
theorem gapToTimes_eq_mat (d : Fin 4 → ℝ) (i : Fin 4) :
    gapToTimes d i.castSucc = 1 / 5 + (gapMat.mulVec d) i := by
  fin_cases i <;>
    simp [gapToTimes, cumGap, gapMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

 

 
def vertex (a : ℝ) (i : Fin 5) (j : Fin 4) : ℝ :=
  if i.val = 0 then 0
  else if i.val = 1 then (if j.val = 0 then (5 * a - 2) / 2 else 0)
  else if i.val = 2 then (if j.val = 1 then (5 * a - 2) / 4 else 0)
  else if i.val = 3 then (if j.val = 2 then (5 * a - 2) / 6 else 0)
  else (if j.val = 3 then (5 * a - 2) / 3 else 0)

 
theorem vertex_zero (a : ℝ) (j : Fin 4) : vertex a 0 j = 0 := by
  simp [vertex]

 
theorem vertex_mem (a : ℝ) (ha : 0 < 5 * a - 2) (i : Fin 5) : GapClosed a (vertex a i) := by
  unfold GapClosed
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases i <;> fin_cases j <;> simp [vertex] <;> linarith
  · fin_cases i <;> simp [gapLinear, vertex] <;> linarith

 
theorem vertex_linear (a : ℝ) (i : Fin 5) :
    gapLinear (vertex a i) = if i = 0 then 0 else 5 * a - 2 := by
  fin_cases i <;> simp [gapLinear, vertex] <;> ring

 

 
def bary (a : ℝ) (d : Fin 4 → ℝ) (i : Fin 5) : ℝ :=
  if i.val = 0 then 1 - gapLinear d / (5 * a - 2)
  else if i.val = 1 then 2 * d 0 / (5 * a - 2)
  else if i.val = 2 then 4 * d 1 / (5 * a - 2)
  else if i.val = 3 then 6 * d 2 / (5 * a - 2)
  else 3 * d 3 / (5 * a - 2)

 
theorem bary_nonneg (a : ℝ) (ha : 0 < 5 * a - 2) (d : Fin 4 → ℝ)
    (hd : GapClosed a d) (i : Fin 5) : 0 ≤ bary a d i := by
  obtain ⟨h0, hl⟩ := hd
  have hd0 : 0 ≤ d 0 := h0 0
  have hd1 : 0 ≤ d 1 := h0 1
  have hd2 : 0 ≤ d 2 := h0 2
  have hd3 : 0 ≤ d 3 := h0 3
  have hdiv : gapLinear d / (5 * a - 2) ≤ 1 := (div_le_one ha).mpr hl
  fin_cases i
  · simp [bary]
    linarith
  · simp [bary]
    exact div_nonneg (by linarith) ha.le
  · simp [bary]
    exact div_nonneg (by linarith) ha.le
  · simp [bary]
    exact div_nonneg (by linarith) ha.le
  · simp [bary]
    exact div_nonneg (by linarith) ha.le

 
theorem bary_sum (a : ℝ) (ha : 5 * a - 2 ≠ 0) (d : Fin 4 → ℝ) :
    ∑ i : Fin 5, bary a d i = 1 := by
  simp only [Fin.sum_univ_five]
  simp [bary, gapLinear]
  field_simp
  ring

 
theorem bary_decomp (a : ℝ) (ha : 5 * a - 2 ≠ 0) (d : Fin 4 → ℝ) (j : Fin 4) :
    ∑ i : Fin 5, bary a d i * vertex a i j = d j := by
  fin_cases j <;> simp only [Fin.sum_univ_five] <;>
    simp [bary, vertex, gapLinear] <;> field_simp

 

 
def vertexB (a : ℝ) (i : Fin 5) : ℝ :=
  if i.val = 0 then 0
  else if i.val = 1 then (5 * a - 2) / 2
  else if i.val = 2 then (5 * a - 2) / 4
  else if i.val = 3 then (5 * a - 2) / 6
  else (5 * a - 2) / 3

 
def vertexLow (a : ℝ) (i : Fin 5) : ℝ := (1 - (5 - (i.val : ℝ)) * vertexB a i) / 5

 
def vertexTimes (a : ℝ) (i : Fin 5) (r : Fin 5) : ℝ :=
  if r.val < i.val then vertexLow a i else vertexLow a i + vertexB a i

 
theorem gapToTimes_vertex (a : ℝ) (i : Fin 5) : gapToTimes (vertex a i) = vertexTimes a i := by
  ext r
  fin_cases i <;> fin_cases r <;>
    simp [gapToTimes, cumGap, vertex, vertexTimes, vertexLow, vertexB] <;> norm_num

 
theorem vertexTimes_origin (a : ℝ) (r : Fin 5) : vertexTimes a 0 r = 1 / 5 := by
  simp [vertexTimes, vertexLow, vertexB]

 
theorem vertex_times_ge (a : ℝ) (ha : 0 < 5 * a - 2) (i r : Fin 5) :
    1 - 2 * a ≤ vertexTimes a i r := by
  have hmem : FiveClosed a (vertexTimes a i) := by
    rw [← gapToTimes_vertex]
    exact (fiveClosed_gapToTimes a (vertex a i)).mpr (vertex_mem a ha i)
  exact times_ge a (vertexTimes a i) hmem r

 

 
def a₁ : ℝ := 2039 / 5000

 
def a₂ : ℝ := 33 / 80

 
theorem params :
    0 < 5 * a₁ - 2 ∧ 0 < 5 * a₂ - 2 ∧ 0 < 1 - 2 * a₁ ∧ 0 < 1 - 2 * a₂ := by
  norm_num [a₁, a₂]

 
theorem params_rad : 87 / 500 < 1 - 2 * a₁ ∧ 87 / 500 < 1 - 2 * a₂ := by
  norm_num [a₁, a₂]

#print axioms gapToTimes_sum
#print axioms timesToGap_gapToTimes
#print axioms gapToTimes_timesToGap
#print axioms sorted_iff_gaps
#print axioms gapToTimes_sorted
#print axioms maxPair_iff
#print axioms maxPair_iff_closed
#print axioms maxPair_times_iff
#print axioms fiveRegion_gapToTimes
#print axioms fiveClosed_gapToTimes
#print axioms fiveRegion_iff
#print axioms times_gt
#print axioms times_ge
#print axioms gapMat_det
#print axioms gapMat_det_abs
#print axioms gapToTimes_eq_mat
#print axioms vertex_zero
#print axioms vertex_mem
#print axioms vertex_linear
#print axioms bary_nonneg
#print axioms bary_sum
#print axioms bary_decomp
#print axioms gapToTimes_vertex
#print axioms vertexTimes_origin
#print axioms vertex_times_ge
#print axioms params
#print axioms params_rad

end PrimeGap37.SwitchFive
