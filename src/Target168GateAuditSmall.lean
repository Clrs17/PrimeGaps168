import Target168GateAuditSymmetry
section


/-! target168_gateaudit_price.md §7. A large atom kills every
three-colour and external-tag contribution in the actual diagonal law. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

variable {k : ℕ} {z : cube n} {p : Fin n}

theorem above_gap (hk : k < 18) : a k < 1-a k ∧ zeta k < 1-a k := by
  have h := RoughLabel.index_valid hk
  change RoughSchedule.ok _ (a k) (u k) (RoughLabel.I k) at h
  unfold zeta
  constructor <;> linarith [h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.2.2.2.1]

theorem total_mono (hk : k < 18) (hs : support k z) {D E : SetN n} (h : D ⊆ E) :
    total z D ≤ total z E :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (margins hk).low.1.le.trans (hs.1 i))

theorem total_compl (hm : ∑ i, z i = 1) (D : SetN n) :
    total z D + total z Dᶜ = 1 := (sum_add_sum_compl D z).trans hm

theorem small_compl (hk : k < 18) (hm : ∑ i, z i = 1) (hs : support k z)
    (D : SetN n) : small k z D ↔ ¬small k z Dᶜ := by
  have hc := total_compl hm D
  have h := hs.2 D (mem_powerset.mpr (subset_univ D))
  unfold small at *
  constructor
  · intro h₁ h₂
    linarith [(above_gap hk).1]
  intro h₂
  exact h.resolve_right (by linarith)

theorem large_not_small (hk : k < 18) (hs : support k z) (hp : 1-a k < z p)
    {D : SetN n} (h : p ∈ D) : ¬small k z D := by
  have h' := total_mono hk hs (singleton_subset_iff.mpr h)
  rw [total,sum_singleton] at h'
  exact not_lt.mpr (((above_gap hk).1.trans hp).le.trans h')

theorem small_of_away (hk : k < 18) (hm : ∑ i, z i = 1) (hs : support k z)
    (hp : 1-a k < z p) {D : SetN n} (h : p ∉ D) : small k z D :=
  (small_compl hk hm hs D).mpr (large_not_small hk hs hp (mem_compl.mpr h))

theorem large_no_mark (hk : k < 18) (hs : support k z) (hp : 1-a k < z p)
    {D : SetN n} (h : p ∈ D) : mark k z D = 0 := by
  have hm : ¬minimalThree k z D := by
    rintro ⟨hc,hv⟩
    obtain ⟨i,hi,hne⟩ := exists_mem_ne (by omega : 1 < D.card) p
    exact large_not_small hk hs hp (mem_erase.mpr ⟨hne.symm,h⟩) (hv i hi)
  have hr : ¬removable k z D := by
    rintro ⟨i,_,hl,he⟩
    have hne : p ≠ i := by intro hv; rw [←hv] at hl; linarith [(above_gap hk).2]
    exact large_not_small hk hs hp (mem_erase.mpr ⟨hne,h⟩) he
  simp [mark,hm,hr]

theorem large_no_colour (hk : k < 18) (hs : support k z) (hp : 1-a k < z p) :
    three k z univ = 0 := by
  unfold three
  apply sum_eq_zero
  intro U _
  apply sum_eq_zero
  intro V _
  change colour k z U V ((univ \ U) \ V) = 0
  rw [colour,ite_eq_right]
  rintro ⟨_,_,_,hU,hV,hW,_⟩
  have hu : p ∉ U := fun h => large_not_small hk hs hp h hU
  have hv : p ∉ V := fun h => large_not_small hk hs hp h hV
  exact (large_not_small hk hs hp
    (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hu⟩,hv⟩) hW).elim

theorem large_full (hk : k < 18) (hm : ∑ i, z i = 1) (hs : support k z)
    (hp : 1-a k < z p) :
    full k z univ = ∑ D ∈ (univ.erase p).powerset, inversion k z D := by
  rw [full,large_no_colour hk hs hp,add_zero]
  conv_lhs => rw [←insert_erase (mem_univ p),sum_powerset_insert (notMem_erase p univ)]
  have h : (∑ D ∈ (univ.erase p).powerset, if small k z (insert p D)
      then inversion k z (insert p D) else mark k z (insert p D)) = 0 := by
    refine sum_eq_zero (fun D _ => ?_)
    rw [ite_eq_right (large_not_small hk hs hp (mem_insert_self p D)),
      large_no_mark hk hs hp (mem_insert_self p D)]
  rw [h,add_zero]
  refine sum_congr rfl (fun D hD => ?_)
  exact ite_eq_left (small_of_away hk hm hs hp
    (notMem_mono (mem_powerset.mp hD) (notMem_erase p univ)))

#print axioms above_gap
#print axioms total_mono
#print axioms total_compl
#print axioms small_compl
#print axioms large_not_small
#print axioms small_of_away
#print axioms large_no_mark
#print axioms large_no_colour
#print axioms large_full
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §7. Exact Möbius cancellation in the
large-coordinate branch, and the ordered two-atom identity. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

variable {k : ℕ} {z : cube n} {p : Fin n}

theorem inv_pair (k : ℕ) (z : cube n) {D : SetN n} (hp : p ∉ D) :
    inversion k z D + inversion k z (insert p D) =
    RoughLabel.single k (z p) * (-1:ℝ)^D.card := by
  rw [inversion,inversion,card_insert_of_notMem hp,sum_insert hp,pow_succ]
  ring

theorem inv_insert (k : ℕ) (z : cube n) {D : SetN n} (hp : p ∉ D) :
    (∑ E ∈ (insert p D).powerset, inversion k z E) =
      RoughLabel.single k (z p) * ∑ E ∈ D.powerset, (-1:ℝ)^E.card := by
  rw [sum_powerset_insert hp,←sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ hE => inv_pair _ _ (notMem_mono (mem_powerset.mp hE) hp)

theorem inv_many (k : ℕ) (z : cube n) {D : SetN n} (hd : 2 ≤ D.card) :
    (∑ E ∈ D.powerset, inversion k z E) = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < D.card)
  have he : (D.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
  have hz : (∑ E ∈ (D.erase i).powerset, (-1:ℝ)^E.card) = 0 := by
    exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty he
  rw [←insert_erase hi,inv_insert _ _ (notMem_erase i D),hz,mul_zero]

theorem full_many (hk : k < 18) (hm : ∑ i, z i = 1) (hs : support k z)
    (hp : 1-a k < z p) (hn : 3 ≤ n) : full k z univ = 0 := by
  rw [large_full hk hm hs hp]
  apply inv_many
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem full_pair (hk : k < 18) {v : cube 2} (hm : ∑ i, v i = 1) (hs : support k v)
    (hp : 1-a k < v 1) : full k v univ = RoughLabel.single k (v 0) := by
  have he : (univ : SetN 2).erase 1 = insert 0 ∅ := by decide
  rw [large_full hk hm hs hp,he,inv_insert _ _ (notMem_empty _)]
  simp

theorem kk_actual {y : cube n} (h : densityKK k y ≠ 0) :
    1 ≤ k ∧ k < 18 ∧ support k (finish y) := by
  by_contra hc
  exact (kk_support h).1 (by rw [markA,ite_eq_right hc])

theorem all_small {y : cube n} (h : densityKK k y ≠ 0) (hn : 2 ≤ n) :
    ∀ i, finish y i < a k := by
  intro i
  have hh := kk_actual h
  have hd := hh.2.2.2 {i} (mem_powerset.mpr (subset_univ _))
  simp only [small,total,sum_singleton] at hd
  apply hd.resolve_right
  intro hp
  exact (kk_support h).1
    (by rw [markA,ite_eq_left hh,full_many hh.2.1 (finish_sum y) hh.2.2 hp (by omega)])

theorem sorted_pair {y : cube 1} (h : densityKK k y ≠ 0) (hm : y ∈ ascending 1) :
    lam k ≤ finish y 0 ∧ finish y 0 < a k ∧
      markA k (finish y) = RoughLabel.single k (finish y 0) := by
  have hh := kk_actual h
  have hd := hh.2.2.2 {1} (mem_powerset.mpr (subset_univ _))
  simp only [small,total,sum_singleton] at hd
  have he := finish_sum y
  rw [Fin.sum_univ_two] at he
  have hl : finish y 0 ≤ finish y 1 := hm (show (0 : Fin 2) ≤ 1 by decide)
  have hp : 1-a k < finish y 1 := hd.resolve_left (by linarith [(above_gap hh.2.1).1])
  refine ⟨hh.2.2.1 0,by linarith,?_⟩
  rw [markA,ite_eq_left hh,full_pair hh.2.1 (finish_sum y) hh.2.2 hp]

theorem low_no_two (hk : k ≤ 5) : value 1 (.inner k k) = 0 := by
  refine le_antisymm ((sorted_price k 1).trans ?_) ?_
  · have h : Set.EqOn (densityKK k) (fun _ => 0) (standard 1 ∩ ascending 1) := by
      intro y hy
      by_contra hn
      have e := (sorted_pair hn hy.2).2.2
      rw [RoughLabel.single,ite_eq_left hk] at e
      exact (kk_support hn).1 e
    rw [sheet,setIntegral_congr_fun
      ((SwitchFiveIntegral.measurableSet_simplex 1).inter (ascending_measurable 1)) h,integral_zero]
  rw [value_sheet]
  exact div_nonneg (sheet_nonneg _ _) (by positivity)

#print axioms inv_pair
#print axioms inv_insert
#print axioms inv_many
#print axioms full_many
#print axioms full_pair
#print axioms kk_actual
#print axioms all_small
#print axioms sorted_pair
#print axioms low_no_two
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §8. The three small-set chambers
for the low rows of the original rough certificate. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

variable {k : ℕ} {z : cube n}
abbrev Mask (n : ℕ) := SetN n → Bool
def singletonMask (n : ℕ) : Mask n := fun D => decide (D.card ≤ 1)
def pairMask (n : ℕ) : Mask n := fun D => decide (D.card ≤ 2)
def triangleMask (p : Fin n) : Mask n :=
  fun D => decide (D.card ≤ 1 ∨ D.card = 2 ∧ p ∉ D)
def fits (k : ℕ) (z : cube n) (M : Mask n) := ∀ D, small k z D ↔ M D = true

set_option maxHeartbeats 800000 in
theorem low_parameters (hk : k ≤ 5) :
    a k < 3*lam k ∧ a k + 2*(a k-lam k) < 1 := by
  interval_cases k <;> norm_num [a,lam,RoughSchedule.read,RoughSchedule.grid]

theorem singleton_small (hk : k < 18) (ha : ∀ i, z i < a k)
    {D : SetN n} (h : D.card ≤ 1) : small k z D := by
  rcases eq_or_lt_of_le h with he | he
  · obtain ⟨i,rfl⟩ := card_eq_one.mp he
    rw [small,total,sum_singleton]
    exact ha i
  have h0 := card_eq_zero.mp (by omega : D.card = 0)
  rw [h0,small,total,sum_empty]
  exact (margins hk).a0.1

theorem triples_large (hk : k ≤ 5) (hs : support k z) {D : SetN n} (h : 3 ≤ D.card) :
    ¬small k z D := by
  have hp := (margins (by omega : k < 18)).low.1
  have hp' : (3:ℝ) ≤ D.card := by exact_mod_cast h
  exact not_lt.mpr (((low_parameters hk).1.le.trans
    (mul_le_mul_of_nonneg_right hp' hp.le)).trans (lower_mass hs D))

theorem three_fits {v : cube 3} (hk : k ≤ 5) (hm : ∑ i, v i = 1)
    (hs : support k v) (ha : ∀ i, v i < a k) : fits k v (singletonMask 3) := by
  intro D
  simp only [singletonMask,decide_eq_true_eq]
  refine ⟨fun h => ?_,singleton_small (by omega) ha⟩
  by_contra! he
  have hc : Dᶜ.card ≤ 1 := by rw [card_compl,Fintype.card_fin]; omega
  exact (small_compl (by omega) hm hs D).mp h (singleton_small (by omega) ha hc)

theorem five_fits {v : cube 5} (hk : k ≤ 5) (hm : ∑ i, v i = 1)
    (hs : support k v) : fits k v (pairMask 5) := by
  intro D
  simp only [pairMask,decide_eq_true_eq]
  constructor
  · intro h
    by_contra! he
    exact triples_large hk hs (by omega : 3 ≤ D.card) h
  intro he
  apply (small_compl (by omega) hm hs D).mpr
  exact triples_large hk hs (by rw [card_compl,Fintype.card_fin]; omega)

theorem pair_large_top {v : cube 4} (hk : k ≤ 5) (hm : ∑ i, v i = 1)
    (hs : support k v) {p : Fin 4} (hp : ∀ i, v i ≤ v p)
    {D : SetN 4} (hd : D.card = 2) (h : p ∈ D) : ¬small k v D := by
  have hb : (1:ℝ)*lam k ≤ total v (D.erase p) := by
    simpa only [card_erase_of_mem h,hd,Nat.reduceSub,Nat.cast_one] using lower_mass hs (D.erase p)
  have he : v p + total v (D.erase p) = total v D := add_sum_erase _ v h
  have hc : total v Dᶜ ≤ 2 * v p := by
    have hcc : Dᶜ.card = 2 := by rw [card_compl,Fintype.card_fin,hd]
    have ht := sum_le_sum (s:=Dᶜ) (fun i _ => hp i)
    simpa only [total,sum_const,nsmul_eq_mul,hcc,Nat.cast_ofNat] using ht
  intro hl
  unfold small at hl
  linarith [total_compl hm D,(low_parameters hk).2]

theorem four_fits {v : cube 4} (hk : k ≤ 5) (hm : ∑ i, v i = 1)
    (hs : support k v) (ha : ∀ i, v i < a k) {p : Fin 4} (hp : ∀ i, v i ≤ v p) :
    fits k v (triangleMask p) := by
  intro D
  simp only [triangleMask,decide_eq_true_eq]
  constructor
  · intro h
    by_cases hd : D.card ≤ 1
    · exact Or.inl hd
    have hd' : D.card = 2 := by
      by_contra he
      exact triples_large hk hs (by omega : 3 ≤ D.card) h
    exact Or.inr ⟨hd',fun hi => pair_large_top hk hm hs hp hd' hi h⟩
  rintro (hd | ⟨hd,hd'⟩)
  · exact singleton_small (by omega) ha hd
  exact (small_compl (by omega) hm hs D).mpr
    (pair_large_top hk hm hs hp (by rw [card_compl,Fintype.card_fin,hd]) (mem_compl.mpr hd'))

#print axioms low_parameters
#print axioms singleton_small
#print axioms triples_large
#print axioms three_fits
#print axioms five_fits
#print axioms pair_large_top
#print axioms four_fits
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §8. Compute all three low masks
from the same set and ordered-colour conventions as the real law.
Only integer and finite data occur in the kernel decisions below. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

def tripleFlag (M : Mask n) (D : SetN n) : Bool :=
  decide (M D ≠ true ∧ D.card = 3 ∧ ∀ i ∈ D, M (D.erase i) = true)
def tripleUnit (M : Mask n) (D : SetN n) : ℤ := if tripleFlag M D then 1 else 0
def inversionUnit (M : Mask n) (D : SetN n) : ℤ := if M D then (-1:ℤ)^D.card else 0
def rgbUnit (M : Mask n) (U V W : SetN n) : ℤ :=
  if U.Nonempty ∧ V.Nonempty ∧ W.Nonempty ∧ M U = true ∧ M V = true ∧ M W = true
  then 1 else 0
def lowC (M : Mask n) := ∑ D ∈ (univ : SetN n).powerset, inversionUnit M D
def lowR (M : Mask n) :=
  ∑ U ∈ (univ : SetN n).powerset, ∑ V ∈ (univ \ U).powerset,
    rgbUnit M U V ((univ \ U) \ V)
def lowU (M : Mask n) := ∑ D ∈ (univ : SetN n).powerset, tripleUnit M D
def lowL (M : Mask n) (i : Fin n) :=
  ∑ D ∈ (univ : SetN n).powerset, if i ∈ D then tripleUnit M D else 0

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem digits_three :
    lowC (singletonMask 3) = -2 ∧ lowR (singletonMask 3) = 6 ∧
    lowU (singletonMask 3) = 0 ∧ ∀ i, lowL (singletonMask 3) i = 0 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem digits_four :
    ∀ p : Fin 4, lowC (triangleMask p) = 0 ∧ lowR (triangleMask p) = 18 ∧
    lowU (triangleMask p) = 1 ∧ ∀ i, lowL (triangleMask p) i = if i = p then 0 else 1 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem digits_five :
    lowC (pairMask 5) = 6 ∧ lowR (pairMask 5) = 90 ∧
    lowU (pairMask 5) = 10 ∧ ∀ i, lowL (pairMask 5) i = 6 := by
  decide +kernel

#print axioms digits_three
#print axioms digits_four
#print axioms digits_five
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §8. Recover the real low A from
the integer mask counts. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

variable {k : ℕ} {z : cube n} {M : Mask n}
def lowA (k : ℕ) := (alphaBeta[k-1]!).1 / (100:ℝ)
def lowB (k : ℕ) := (alphaBeta[k-1]!).2 / (100:ℝ) / (5*a k-2)

theorem decode_three (hk : k ≤ 5) (h : fits k z M) :
    three k z univ = (lowR M:ℝ)/3 := by
  unfold three lowR
  rw [Int.cast_sum,sum_div]
  refine sum_congr rfl (fun U _ => ?_)
  rw [Int.cast_sum,sum_div]
  refine sum_congr rfl (fun V _ => ?_)
  let W := (univ \ U) \ V
  have ha : admissible k z U V W ↔
      U.Nonempty ∧ V.Nonempty ∧ W.Nonempty ∧ M U = true ∧ M V = true ∧ M W = true := by
    unfold fits at h
    simp only [admissible,h,hk,true_or,and_true]
  change colour k z U V W = (rgbUnit M U V W:ℝ)/3
  rw [colour,rgbUnit,ite_eq_left hk,propext ha]
  split <;> norm_num

theorem low_inversion (hk : k ≤ 5) (z : cube n) (D : SetN n) :
    inversion k z D = (-1:ℝ)^D.card := by
  simp [inversion,RoughLabel.single,hk]

theorem decode_point (hk : k ≤ 5) (h : fits k z M) (D : SetN n) :
    (if small k z D then inversion k z D else mark k z D) =
    (inversionUnit M D:ℝ) + (tripleUnit M D:ℝ)*lowCharge k z D := by
  have hm : minimalThree k z D ↔ D.card = 3 ∧ ∀ i ∈ D, M (D.erase i) = true := by
    unfold fits at h
    simp only [minimalThree,h]
  rw [low_inversion hk,mark,ite_eq_left hk,inversionUnit,tripleUnit,tripleFlag]
  simp only [decide_eq_true_eq,hm,h D]
  by_cases hx : M D = true
  · simp [hx]
  by_cases hv : D.card = 3 ∧ ∀ i ∈ D, M (D.erase i) = true
  · simp [hx,hv]
  simp [hx,hv]

theorem decode_linear (M : Mask n) (z : cube n) :
    (∑ D ∈ (univ : SetN n).powerset, (tripleUnit M D:ℝ) * total z D) =
    ∑ i, (lowL M i:ℝ)*z i := by
  have he (D : SetN n) : (tripleUnit M D:ℝ)*total z D =
      ∑ i, (((if i ∈ D then tripleUnit M D else 0):ℤ):ℝ)*z i := by
    simp only [total,mul_sum,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul]
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [lowL,Int.cast_sum,sum_mul]

theorem decode_full (hk : k ≤ 5) (h : fits k z M) :
    full k z univ = (lowC M:ℝ) + (lowR M:ℝ)/3 +
      (lowU M:ℝ)*(lowA k - 6 - lowB k*(3/5)) + lowB k*∑ i, (lowL M i:ℝ)*z i := by
  have he (D : SetN n) : (tripleUnit M D:ℝ)*lowCharge k z D =
      (tripleUnit M D:ℝ)*(lowA k - 6 - lowB k*(3/5)) +
      lowB k*((tripleUnit M D:ℝ)*total z D) := by
    unfold lowCharge lowA lowB
    ring
  rw [full,decode_three hk h]
  simp only [decode_point hk h,he,sum_add_distrib,←sum_mul,←mul_sum,decode_linear,lowC,lowU,Int.cast_sum]
  ring

#print axioms decode_three
#print axioms low_inversion
#print axioms decode_point
#print axioms decode_linear
#print axioms decode_full
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §8. Exact diagonal values on the
true nonzero four- and five-prime support, and no three-prime charge. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

variable {k : ℕ}
def lowFour (k : ℕ) (p : Fin 4) (z : cube 4) :=
  lowA k + lowB k * (1-z p-3/5)
def lowFive (k : ℕ) := 10 * lowA k - 24

theorem low_full_three (hk : k ≤ 5) {v : cube 3} (hv : fits k v (singletonMask 3)) :
    full k v univ = 0 := by
  obtain ⟨hC,hR,hU,hL⟩ := digits_three
  rw [decode_full hk hv,hC,hR,hU]
  simp_rw [hL]
  norm_num

theorem low_full_four (hk : k ≤ 5) {v : cube 4} {p : Fin 4} (hm : ∑ i, v i = 1)
    (hv : fits k v (triangleMask p)) : full k v univ = lowFour k p v := by
  obtain ⟨hC,hR,hU,hL⟩ := digits_four p
  have he : (∑ i, (lowL (triangleMask p) i:ℝ)*v i) = 1-v p := by
    have h (i : Fin 4) : (lowL (triangleMask p) i:ℝ)*v i =
        v i - (if i = p then v p else 0) := by
      by_cases hi : i = p
      · subst i
        simp [hL]
      simp [hL,hi]
    simp [h,sum_sub_distrib,hm]
  rw [decode_full hk hv,hC,hR,hU,he,lowFour]
  push_cast
  ring

theorem low_full_five (hk : k ≤ 5) {v : cube 5} (hm : ∑ i, v i = 1)
    (hv : fits k v (pairMask 5)) : full k v univ = lowFive k := by
  obtain ⟨hC,hR,hU,hL⟩ := digits_five
  rw [decode_full hk hv,hC,hR,hU,lowFive]
  simp_rw [hL,←mul_sum,hm]
  push_cast
  ring

theorem low_no_three (hk : k ≤ 5) : value 2 (.inner k k) = 0 := by
  have he (y : cube 2) : densityKK k y = 0 := by
    by_contra hn
    have hh := kk_actual hn
    have hv := three_fits hk (finish_sum y) hh.2.2 (all_small hn (by decide))
    exact (kk_support hn).1 (by rw [markA,ite_eq_left hh,low_full_three hk hv])
  rw [value_sheet,sheet]
  simp only [he,integral_zero,zero_div]

theorem low_order_four (hk : k ≤ 5) {y : cube 3} (hn : densityKK k y ≠ 0)
    {p : Fin 4} (hp : ∀ i, finish y i ≤ finish y p) :
    markA k (finish y) = lowFour k p (finish y) ∧ fits k (finish y) (triangleMask p) := by
  have hh := kk_actual hn
  have hv := four_fits hk (finish_sum y) hh.2.2 (all_small hn (by decide)) hp
  rw [markA,ite_eq_left hh]
  exact ⟨low_full_four hk (finish_sum y) hv,hv⟩

theorem low_order_five (hk : k ≤ 5) {y : cube 4} (hn : densityKK k y ≠ 0) :
    markA k (finish y) = lowFive k ∧ fits k (finish y) (pairMask 5) := by
  have hh := kk_actual hn
  have hv := five_fits hk (finish_sum y) hh.2.2
  rw [markA,ite_eq_left hh]
  exact ⟨low_full_five hk (finish_sum y) hv,hv⟩

#print axioms low_full_three
#print axioms low_full_four
#print axioms low_full_five
#print axioms low_no_three
#print axioms low_order_four
#print axioms low_order_five
end
end PrimeGap37.GateAuditSpectrum

end
