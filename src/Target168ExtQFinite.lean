import Target168RoughLabel
import Target168GateAuditLabels

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtQ

open RoughInner (wt mass)
open RoughLabel (a u I lam zeta edge single small inversion removable minimalThree
  lowCharge mark admissible colour three full support A)

/-- The two-complementary-non-small-groups event, before any choice of a
first witness. -/
def middle (k x m : ℕ) : Prop :=
  ∃ U ⊆ m.primeFactors, a k ≤ mass x U ∧ a k ≤ mass x (m.primeFactors \ U)

def rough (k x m : ℕ) : Prop := ∀ p ∈ m.primeFactors, lam k ≤ wt x p

def inversionColumn (k x : ℕ) (F : Finset ℕ) : ℝ :=
  ∑ D ∈ F.powerset, if small k x D then inversion k x D else 0

def markColumn (k x : ℕ) (F : Finset ℕ) : ℝ :=
  ∑ D ∈ F.powerset, if small k x D then 0 else mark k x D

def middleFactor (k x m : ℕ) : ℝ := if middle k x m then 1 else 0

def inversionRemainder (k x m : ℕ) : ℝ :=
  inversionColumn k x m.primeFactors - middleFactor k x m * inversionColumn k x m.primeFactors

def markRemainder (k x m : ℕ) : ℝ :=
  markColumn k x m.primeFactors - middleFactor k x m * markColumn k x m.primeFactors

def threeRemainder (k x m : ℕ) : ℝ :=
  three k x m.primeFactors - middleFactor k x m * three k x m.primeFactors

/-- Each column has the same prime-first branch and retains the squarefree
and rough indicators on composite integers. -/
def inversionNet (k x m : ℕ) : ℝ :=
  if m.Prime then 1 else if Squarefree m ∧ rough k x m then inversionRemainder k x m else 0

def markNet (k x m : ℕ) : ℝ :=
  if m.Prime then 0 else if Squarefree m ∧ rough k x m then markRemainder k x m else 0

def threeNet (k x m : ℕ) : ℝ :=
  if m.Prime then 0 else if Squarefree m ∧ rough k x m then threeRemainder k x m else 0

/-- The expansion on the whole rough domain.  Squarefreeness remains an
explicit indicator; repeated prime factors are not counted by this formula. -/
def expanded (k x m : ℕ) : ℝ :=
  if m.Prime then 1 else
    if Squarefree m ∧ rough k x m then
      full k x m.primeFactors - middleFactor k x m * full k x m.primeFactors
    else 0

def factorProduct (D : Finset ℕ) : ℕ := ∏ p ∈ D, p

variable {k x m p : ℕ} {D F : Finset ℕ}

theorem a_bounds (hk : k < 18) : 0.4 ≤ a k ∧ a k ≤ 0.44858 := by
  obtain ⟨_, _, h₁, h₂, _⟩ := RoughLabel.index_valid hk
  change 0.4 ≤ a k at h₁
  change a k ≤ 0.44858 at h₂
  exact ⟨h₁, h₂⟩

theorem zeta_bounds (hk : k < 18) :
    zeta k ≤ 1-a k-I k ∧ zeta k < 2*(1-2*a k) ∧ zeta k < 1 := by
  obtain ⟨hH, _, ha, _, _, hI₂, hI, _, hζ, _⟩ := RoughLabel.index_valid hk
  change 1-a k-I k-0.00002 < 2*(1-2*a k) at hζ
  have ha' : a k < 1 := by
    have := (a_bounds hk).2
    linarith
  have hIpos : 0 < I k := by
    change 0.5+7*(RoughSchedule.read (RoughSchedule.grid[k]!).1-0.5)+0.0005 ≤ 2*I k at hI₂
    change 0.524960 ≤ RoughSchedule.read (RoughSchedule.grid[k]!).1 at hH
    linarith
  have ha0 : 0 < a k := by
    have := (a_bounds hk).1
    linarith
  exact ⟨by unfold zeta; linarith, hζ, by unfold zeta; linarith⟩

theorem full_split (k x : ℕ) (F : Finset ℕ) :
    full k x F = inversionColumn k x F + markColumn k x F + three k x F := by
  rw [full, inversionColumn, markColumn, ←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro D _
  by_cases h : small k x D <;> simp [h]

theorem remainder_split (k x m : ℕ) :
    full k x m.primeFactors - middleFactor k x m * full k x m.primeFactors =
      inversionRemainder k x m + markRemainder k x m + threeRemainder k x m := by
  rw [inversionRemainder, markRemainder, threeRemainder, full_split k x m.primeFactors]
  ring

theorem middle_iff_interval (hx : 32768 ≤ x) (hs : Squarefree m)
    (h₁ : x ≤ m) (h₂ : (m : ℝ) ≤ 2*x) (hk : k < 18) :
    middle k x m ↔ ∃ U ⊆ m.primeFactors,
      a k ≤ mass x U ∧ mass x U ≤ 1-a k := by
  obtain ⟨hl, _, hu⟩ := GateAuditLabels.true_window
    (show (32768 : ℝ) ≤ x by exact_mod_cast hx) hs
    (show (x : ℝ) ≤ m by exact_mod_cast h₁) h₂ ((a_bounds hk).2.trans (by norm_num))
  rw [GateAuditLabels.middle_iff hl hu]
  rfl

theorem support_iff_no_middle (hx : 32768 ≤ x) (hs : Squarefree m)
    (h₁ : x ≤ m) (h₂ : (m : ℝ) ≤ 2*x) (hk : k < 18) (hr : rough k x m) :
    support k x m ↔ ¬middle k x m := by
  rw [middle_iff_interval hx hs h₁ h₂ hk]
  constructor
  · intro h hm
    obtain ⟨U, hU, haU, hUa⟩ := hm
    rcases h.2.2 U hU with h | h
    · exact (not_lt.mpr haU) h
    · exact (not_lt.mpr hUa) h
  · intro h
    refine ⟨hs, hr, ?_⟩
    intro U hU
    by_cases hsU : small k x U
    · exact Or.inl hsU
    · refine Or.inr (lt_of_not_ge fun hle => h ⟨U, hU, ?_, ?_⟩)
      · exact le_of_not_gt hsU
      · exact hle

theorem label_expansion (hk₁ : 1 ≤ k) (hk : k < 18) (hx : 32768 ≤ x)
    (h₁ : x ≤ m) (h₂ : (m : ℝ) ≤ 2*x) :
    A k x m = expanded k x m := by
  by_cases hp : m.Prime
  · simp [A, expanded, hp]
  by_cases hs : Squarefree m
  · by_cases hr : rough k x m
    · rw [expanded, ite_eq_right hp, ite_eq_left ⟨hs, hr⟩]
      have he := support_iff_no_middle hx hs h₁ h₂ hk hr
      by_cases hm : middle k x m
      · have hns : ¬support k x m := fun hsup => (he.mp hsup) hm
        simp [A, hp, hk₁, hk, hns, middleFactor, hm]
      · have hsup : support k x m := he.mpr hm
        simp [A, hp, hk₁, hk, hsup, middleFactor, hm]
    · have hns : ¬support k x m := fun h => hr h.2.1
      simp [A, expanded, hp, hk₁, hk, hns, hr]
  · have hns : ¬support k x m := fun h => hs h.1
    simp [A, expanded, hp, hk₁, hk, hns, hs]

/-- The original low-row charge is kept, including its positive denominator. -/
theorem low_denominator (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5) : 0 < 5*a k-2 := by
  interval_cases k <;> norm_num [a, RoughSchedule.read, RoughSchedule.grid]

theorem low_zeta (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5) : a k/2 < zeta k := by
  interval_cases k <;> norm_num [a, zeta, I, RoughSchedule.read, RoughSchedule.grid]

theorem lowCharge_ne_zero_denominator (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5) :
    5*a k-2 ≠ 0 := (low_denominator hk₁ hk₅).ne'

theorem minimalThree_has_small_mark (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5)
    (hD : minimalThree k x D) :
    ∃ p ∈ D, wt x p < a k/2 ∧ a k/2 < zeta k ∧ small k x (D.erase p) := by
  have hex : ∃ p ∈ D, wt x p < a k/2 := by
    by_contra! hn
    have hc : D.card = 3 := hD.1
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < D.card by omega)
    have he : (D.erase p).card = 2 := by
      rw [card_erase_of_mem hp, hD.1]
    have hl : ((D.erase p).card : ℝ)*(a k/2) ≤ mass x (D.erase p) := by
      rw [mass]
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum (fun q hq => hn q ((erase_subset p D) hq)) :
          (∑ _q ∈ D.erase p, a k/2) ≤ ∑ q ∈ D.erase p, wt x q)
    have hs := hD.2 p hp
    rw [small] at hs
    rw [he] at hl
    norm_num at hl
    linarith
  obtain ⟨p, hp, hlt⟩ := hex
  exact ⟨p, hp, hlt, low_zeta hk₁ hk₅, hD.2 p hp⟩

theorem minimalThree_removable (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5)
    (hD : minimalThree k x D) : removable k x D := by
  obtain ⟨p, hp, hlt, hz, hs⟩ := minimalThree_has_small_mark hk₁ hk₅ hD
  exact ⟨p, hp, hlt.trans hz, hs⟩

theorem low_mark_exact (_hk₁ : 1 ≤ k) (hk₅ : k ≤ 5) :
    mark k x D = if minimalThree k x D then lowCharge k x D else 0 := by
  rw [mark, ite_eq_left hk₅]

theorem low_mark_removable (hk₁ : 1 ≤ k) (hk₅ : k ≤ 5)
    (hne : mark k x D ≠ 0) : removable k x D := by
  have hmin : minimalThree k x D := by
    by_contra h
    exact hne (by simp [low_mark_exact hk₁ hk₅, h])
  exact minimalThree_removable hk₁ hk₅ hmin

def eligible (k x : ℕ) (D : Finset ℕ) : Finset ℕ :=
  GateAuditLabels.eligible (x : ℝ) (a k) (zeta k) D

def eligibleAverage (k x : ℕ) (D : Finset ℕ) : ℝ :=
  ∑ _p ∈ eligible k x D, ((eligible k x D).card : ℝ)⁻¹

theorem removable_iff_eligible : removable k x D ↔ (eligible k x D).Nonempty := by
  rw [removable, eligible, GateAuditLabels.eligible]
  constructor
  · rintro ⟨p, hp, hζ, hs⟩
    exact ⟨p, mem_filter.mpr ⟨hp, hζ, hs⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hpD, hζ, hs⟩ := mem_filter.mp hp
    exact ⟨p, hpD, hζ, hs⟩

theorem eligibleAverage_eq : eligibleAverage k x D =
    if (eligible k x D).Nonempty then 1 else 0 := by
  by_cases h : (eligible k x D).Nonempty
  · rw [eligibleAverage, ite_eq_left h, sum_const, nsmul_eq_mul]
    have hc : ((eligible k x D).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr h).ne'
    exact mul_inv_cancel₀ hc
  · rw [eligibleAverage, ite_eq_right h, not_nonempty_iff_eq_empty.mp h]
    simp

theorem high_mark_exact (hk : 6 ≤ k) :
    mark k x D = if 2 ≤ D.card ∧ D.card ≤ 5 ∧ removable k x D then
      RoughLabel.coeff k (D.card+3) else 0 := by
  rw [mark, ite_eq_right (by omega : ¬k ≤ 5)]

theorem high_mark_count_once (hk : 6 ≤ k) :
    mark k x D = if 2 ≤ D.card ∧ D.card ≤ 5 then
      RoughLabel.coeff k (D.card+3) * eligibleAverage k x D else 0 := by
  rw [high_mark_exact hk, eligibleAverage_eq]
  by_cases hc : 2 ≤ D.card ∧ D.card ≤ 5
  · by_cases hr : removable k x D
    · have he := removable_iff_eligible.mp hr
      simp [hc, hr, he]
    · have he : ¬(eligible k x D).Nonempty := mt removable_iff_eligible.mpr hr
      simp [hc, hr, he]
  · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩), ite_eq_right hc]

theorem splitU_iff_removable (hk : k < 18) {m : ℕ}
    (hr : ∀ p ∈ m.primeFactors, lam k ≤ wt x p) (hD : D ⊆ m.primeFactors) :
    GateAuditLabels.splitU (x : ℝ) (a k) (zeta k) D ↔ removable k x D := by
  rw [GateAuditLabels.split_iff ((a_bounds hk).2.trans (by norm_num))
    (zeta_bounds hk).2.1.le hr hD, removable_iff_eligible]
  rfl

theorem factorProduct_primeFactors (hD : D ⊆ m.primeFactors) :
    (factorProduct D).primeFactors = D := by
  exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hD hp)

theorem factorProduct_pos (hD : D ⊆ m.primeFactors) : 0 < factorProduct D := by
  exact prod_pos fun p hp => Nat.pos_of_mem_primeFactors (hD hp)

theorem factorProduct_erase (hp : p ∈ D) :
    factorProduct D = p * factorProduct (D.erase p) := by
  exact (mul_prod_erase D id hp).symm

theorem factorProduct_singleton : factorProduct {p} = p := by simp [factorProduct]

theorem erase_mass (hp : p ∈ D) : wt x p + mass x (D.erase p) = mass x D :=
  add_sum_erase _ _ hp

theorem eligible_mass (hp : p ∈ eligible k x D) : mass x D < a k + zeta k := by
  obtain ⟨hpD, hpζ, hs⟩ := mem_filter.mp hp
  have he := erase_mass (x := x) hpD
  change wt x p < zeta k at hpζ
  change mass x (D.erase p) < a k at hs
  linarith

theorem eligible_uncrossed_length {z δ : ℝ} (_hk : k < 18) (hz : 1 ≤ z)
    (hp : p ∈ eligible k x D) (hd : mass x (D.erase p)+δ < a k) :
    I k + 0.00002 < z-mass x D-δ := by
  obtain ⟨hpD, hpζ, _⟩ := mem_filter.mp hp
  have he := erase_mass (x := x) hpD
  change wt x p < zeta k at hpζ
  unfold zeta at hpζ
  linarith

theorem factorProduct_rebuild (hp : p ∈ eligible k x D) :
    D = insert p (D.erase p) ∧ p ∉ D.erase p ∧
      factorProduct D = p * factorProduct (D.erase p) := by
  have hpD : p ∈ D := (mem_filter.mp hp).1
  exact ⟨(insert_erase hpD).symm, notMem_erase p D, factorProduct_erase hpD⟩

theorem colour_product_spec (U V : Finset ℕ) (hU : U ⊆ F) (hV : V ⊆ F \ U) :
    let Z := (F \ U) \ V
    (U ∪ V) ∪ Z = F ∧ Disjoint U V ∧ Disjoint (U ∪ V) Z ∧
      factorProduct F = factorProduct U * factorProduct V * factorProduct Z ∧
      mass x F = mass x U + mass x V + mass x Z := by
  let Z := (F \ U) \ V
  change (U ∪ V) ∪ Z = F ∧ Disjoint U V ∧ Disjoint (U ∪ V) Z ∧
    factorProduct F = factorProduct U * factorProduct V * factorProduct Z ∧
    mass x F = mass x U + mass x V + mass x Z
  have huv : Disjoint U V := disjoint_left.mpr fun _ hpU hpV =>
    (mem_sdiff.mp (hV hpV)).2 hpU
  have hZ : Z ⊆ F \ (U ∪ V) := by
    intro q hq
    obtain ⟨hqU, hqV⟩ := mem_sdiff.mp hq
    obtain ⟨hqF, hqUn⟩ := mem_sdiff.mp hqU
    exact mem_sdiff.mpr ⟨hqF, by simp only [mem_union, not_or]; exact ⟨hqUn, hqV⟩⟩
  have huvz : Disjoint (U ∪ V) Z := disjoint_left.mpr fun _ hp hpZ =>
    (mem_sdiff.mp (hZ hpZ)).2 hp
  have hunion : (U ∪ V) ∪ Z = F := by
    apply Subset.antisymm
    · exact union_subset (union_subset hU (hV.trans sdiff_subset))
        (sdiff_subset.trans sdiff_subset)
    · intro q hq
      by_cases hqU : q ∈ U
      · exact mem_union_left _ (mem_union_left _ hqU)
      by_cases hqV : q ∈ V
      · exact mem_union_left _ (mem_union_right _ hqV)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hq, hqU⟩, hqV⟩)
  refine ⟨hunion, huv, huvz, ?_, ?_⟩
  · simp only [factorProduct]
    rw [←hunion, prod_union huvz, prod_union huv]
  · simp only [mass]
    rw [←hunion, sum_union huvz, sum_union huv]

theorem factorProduct_one_lt (hD : D ⊆ m.primeFactors) (hne : D.Nonempty) :
    1 < factorProduct D := by
  obtain ⟨p, hp⟩ := hne
  rw [factorProduct, one_lt_prod_iff_of_one_le
    (fun q hq => (Nat.prime_of_mem_primeFactors (hD hq)).one_lt.le)]
  exact ⟨p, hp, (Nat.prime_of_mem_primeFactors (hD hp)).one_lt⟩

theorem three_eq_zero_of_card_lt_three (hF : F.card < 3) : three k x F = 0 := by
  apply sum_eq_zero
  intro U hU
  apply sum_eq_zero
  intro V hV
  rw [colour, ite_eq_right]
  intro ha
  obtain ⟨hUn, hVn, hZn, _⟩ := ha
  obtain ⟨hunion, huv, huvz, _⟩ := colour_product_spec (x := x) U V
    (mem_powerset.mp hU) (mem_powerset.mp hV)
  have hcard : 3 ≤ F.card := by
    rw [←hunion, card_union_eq_card_add_card.mpr huvz, card_union_eq_card_add_card.mpr huv]
    have h₁ := card_pos.mpr hUn
    have h₂ := card_pos.mpr hVn
    have h₃ := card_pos.mpr hZn
    omega
  omega

theorem full_prime (hk₁ : 1 ≤ k) (hk : k < 18) (hx : 32768 ≤ x)
    (hm : m.Prime) (hxm : x ≤ m) : full k x m.primeFactors = 1 := by
  have hxr : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hwt : 1 ≤ wt x m := by
    rw [wt, le_div_iff₀ (Real.log_pos hxr)]
    simpa using Real.log_le_log (by positivity : (0 : ℝ) < x)
      (show (x : ℝ) ≤ m by exact_mod_cast hxm)
  have hs0 : small k x (∅ : Finset ℕ) := by
    rw [small, mass]
    simp only [sum_empty]
    linarith [(a_bounds hk).1]
  have hs1 : ¬small k x {m} := by
    rw [small, mass, sum_singleton]
    exact not_lt.mpr (by linarith [(a_bounds hk).2])
  have hm1 : mark k x {m} = 0 := by
    by_cases hk₅ : k ≤ 5
    · rw [low_mark_exact hk₁ hk₅, ite_eq_right]
      intro h
      have hc := h.1
      simp at hc
    · rw [high_mark_exact (by omega : 6 ≤ k), ite_eq_right]
      intro h
      have hc := h.1
      simp at hc
  have ht : three k x m.primeFactors = 0 := by
    apply three_eq_zero_of_card_lt_three
    rw [Nat.Prime.primeFactors hm, card_singleton]
    omega
  have hp : ({m} : Finset ℕ).powerset = {∅, {m}} := by
    ext D
    simp only [mem_powerset, mem_insert, mem_singleton]
    constructor
    · intro hD
      by_cases hmD : m ∈ D
      · exact Or.inr (Subset.antisymm hD (singleton_subset_iff.mpr hmD))
      · left
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        have hqm := hD hq
        rw [mem_singleton] at hqm
        exact hmD (hqm ▸ hq)
    · rintro (rfl | rfl)
      · exact empty_subset _
      · exact Subset.refl _
  rw [full, ht, Nat.Prime.primeFactors hm, hp]
  simp [hs0, hs1, hm1, inversion]

theorem prime_no_middle (_hk₁ : 1 ≤ k) (hk : k < 18) (hx : 32768 ≤ x)
    (h₁ : x ≤ m) (h₂ : (m : ℝ) ≤ 2*x) (hm : m.Prime) : ¬middle k x m := by
  have hxr : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hwt : 1 ≤ wt x m := by
    rw [wt, le_div_iff₀ (Real.log_pos hxr)]
    simpa using Real.log_le_log (by positivity : (0 : ℝ) < x)
      (show (x : ℝ) ≤ m by exact_mod_cast h₁)
  have hr : rough k x m := by
    intro p hp
    rw [Nat.Prime.primeFactors hm, mem_singleton] at hp
    subst p
    have hlam : lam k < 1 := by
      unfold lam
      linarith [(a_bounds hk).1]
    exact hlam.le.trans hwt
  apply (support_iff_no_middle hx hm.squarefree h₁ h₂ hk hr).mp
  refine ⟨hm.squarefree, hr, ?_⟩
  intro U hU
  rw [Nat.Prime.primeFactors hm] at hU
  by_cases hmU : m ∈ U
  · have hUe : U = {m} := Subset.antisymm hU (singleton_subset_iff.mpr hmU)
    right
    rw [hUe, mass, sum_singleton]
    have ha := (a_bounds hk).1
    linarith
  · have hUe : U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hqm := hU hq
      rw [mem_singleton] at hqm
      exact hmU (hqm ▸ hq)
    left
    rw [hUe, small, mass]
    simp only [sum_empty]
    exact lt_of_lt_of_le (by norm_num) (a_bounds hk).1

theorem label_net_columns (hk₁ : 1 ≤ k) (hk : k < 18) (hx : 32768 ≤ x)
    (h₁ : x ≤ m) (h₂ : (m : ℝ) ≤ 2*x) :
    A k x m = inversionNet k x m + markNet k x m + threeNet k x m := by
  by_cases hp : m.Prime
  · rw [RoughLabel.prime_value _ _ hp, inversionNet, markNet, threeNet]
    simp [hp]
  by_cases hs : Squarefree m ∧ rough k x m
  · rw [label_expansion hk₁ hk hx h₁ h₂]
    simp only [expanded, inversionNet, markNet, threeNet, ite_eq_right hp, ite_eq_left hs]
    exact remainder_split k x m
  · have hns : ¬support k x m := fun h => hs ⟨h.1, h.2.1⟩
    simp [A, hp, hk₁, hk, hns, inversionNet, markNet, threeNet, hs]

/-- All complementary pairs are grouped into one finite set.  Averaging its
indicator over the admissible groups is exactly the single middle deduction. -/
def middleGroups (k x m : ℕ) : Finset (Finset ℕ) :=
  m.primeFactors.powerset.filter (fun U =>
    a k ≤ mass x U ∧ a k ≤ mass x (m.primeFactors \ U))

def middleAverage (k x m : ℕ) : ℝ :=
  ∑ _U ∈ middleGroups k x m, ((middleGroups k x m).card : ℝ)⁻¹

theorem middle_iff_groups : middle k x m ↔ (middleGroups k x m).Nonempty := by
  rw [middle, middleGroups]
  constructor
  · rintro ⟨U, hU, h₁, h₂⟩
    exact ⟨U, mem_filter.mpr ⟨mem_powerset.mpr hU, h₁, h₂⟩⟩
  · rintro ⟨U, hU⟩
    obtain ⟨hU, h₁, h₂⟩ := mem_filter.mp hU
    exact ⟨U, mem_powerset.mp hU, h₁, h₂⟩

theorem middleAverage_eq : middleAverage k x m = middleFactor k x m := by
  by_cases h : (middleGroups k x m).Nonempty
  · rw [middleAverage, middleFactor, ite_eq_left (middle_iff_groups.mpr h),
      sum_const, nsmul_eq_mul]
    have hc : ((middleGroups k x m).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr h).ne'
    exact mul_inv_cancel₀ hc
  · have hm : ¬middle k x m := fun hm => h (middle_iff_groups.mp hm)
    rw [middleAverage, middleFactor, ite_eq_right hm,
      not_nonempty_iff_eq_empty.mp h]
    simp

#print axioms a_bounds
#print axioms zeta_bounds
#print axioms full_split
#print axioms remainder_split
#print axioms middle_iff_interval
#print axioms support_iff_no_middle
#print axioms label_expansion
#print axioms label_net_columns
#print axioms low_denominator
#print axioms low_zeta
#print axioms lowCharge_ne_zero_denominator
#print axioms minimalThree_has_small_mark
#print axioms minimalThree_removable
#print axioms low_mark_exact
#print axioms low_mark_removable
#print axioms removable_iff_eligible
#print axioms eligibleAverage_eq
#print axioms high_mark_exact
#print axioms high_mark_count_once
#print axioms splitU_iff_removable
#print axioms factorProduct_primeFactors
#print axioms factorProduct_pos
#print axioms factorProduct_erase
#print axioms factorProduct_singleton
#print axioms erase_mass
#print axioms eligible_mass
#print axioms eligible_uncrossed_length
#print axioms factorProduct_rebuild
#print axioms colour_product_spec
#print axioms factorProduct_one_lt
#print axioms three_eq_zero_of_card_lt_three
#print axioms full_prime
#print axioms prime_no_middle
#print axioms middle_iff_groups
#print axioms middleAverage_eq

end PrimeGap37.ExtQ
end
