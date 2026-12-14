import Target168ExtFHit

/-! target168_rough_colouring.md §1, last display. The finite colouring
average: for a fixed detected axis, wheel, wheel residue, two real
retained words and a hit table, the product amp * discrepancy is the
average over all colourings of 36^{|S|} * 1_{assignment} * amp * D_T(ω,S).
The average is taken over the actual 36 owners at every actual
non-wheel prime, and D_T is the class discrepancy of the global CRT
coherent class. -/

open Finset
open scoped Classical

namespace PrimeGap37.ExtF

open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Others)
open Local (Index)
open GateAuditCenter (Hits support modulus Word Key amp share compatible uses discrepancy
  label window weight Test mem_support forces_compatible)

noncomputable section

/-- The colouring produced by the owners actually carried by (a,b). -/
def assignColour {x w : ℕ} {i : Owner} (a b : Word x w i) (e : Hits x w) : Colour x w i :=
  fun p => if (e p).1 = true then (a p).getD (anyOther i)
           else if (e p).2 = true then (b p).getD (anyOther i) else anyOther i

theorem assignColour_left {x w : ℕ} {i : Owner} (a b : Word x w i) (e : Hits x w)
    (p : Index x w) (h1 : (e p).1 = true) (k : Others i) (hk : a p = some k) :
    assignColour a b e p = k := by
  simp [assignColour, h1, hk]

theorem assignColour_right {x w : ℕ} {i : Owner} (a b : Word x w i) (e : Hits x w)
    (p : Index x w) (h1 : ¬ (e p).1 = true) (h2 : (e p).2 = true) (k : Others i) (hk : b p = some k) :
    assignColour a b e p = k := by
  simp [assignColour, h1, h2, hk]

/-- A nonzero amplitude forces a nonempty owner on every true leg. -/
theorem owner_of_amp_ne_zero {x w : ℕ} {i : Owner} (a b : Word x w i) (e : Hits x w)
    (hamp : amp a b e ≠ 0) (p : Index x w) (h1 : (e p).1 = true) :
    ∃ k : Others i, a p = some k := by
  have hne : weight p.val (a p) (e p).1 * weight p.val (b p) (e p).2 ≠ 0 :=
    (prod_ne_zero_iff.mp hamp) p (mem_univ p)
  have hw : weight p.val (a p) (e p).1 ≠ 0 := fun h => hne (by rw [h, zero_mul])
  cases ha : a p with
  | none =>
    rw [ha, h1] at hw
    simp [weight] at hw
  | some k => exact ⟨k, rfl⟩

theorem owner_of_amp_ne_zero_right {x w : ℕ} {i : Owner} (a b : Word x w i) (e : Hits x w)
    (hamp : amp a b e ≠ 0) (p : Index x w) (h2 : (e p).2 = true) :
    ∃ k : Others i, b p = some k := by
  have hne : weight p.val (a p) (e p).1 * weight p.val (b p) (e p).2 ≠ 0 :=
    (prod_ne_zero_iff.mp hamp) p (mem_univ p)
  have hw : weight p.val (b p) (e p).2 ≠ 0 := fun h => hne (by rw [h, mul_zero])
  cases hb : b p with
  | none =>
    rw [hb, h2] at hw
    simp [weight] at hw
  | some k => exact ⟨k, rfl⟩

/-- If no colouring is assigned, the pair contributes nothing: either a true
leg has no owner (zero amplitude) or the two legs of a double hit carry
different owners (zero discrepancy). -/
theorem no_assigned_zero {x w : ℕ} {i : Owner} (q : Test) (r : ℕ)
    (hp : ∀ p : Index x w, 168 < p.val)
    (a b : Word x w i) (e : Hits x w) (h : ¬ ∃ ω : Colour x w i, assigned ω a b e) :
    amp a b e * discrepancy q i r a b e = 0 := by
  by_cases hamp : amp a b e = 0
  · rw [hamp, zero_mul]
  · have hnc : ¬ compatible a b e := by
      intro hc
      refine h ⟨assignColour a b e, fun p => ⟨?_, ?_⟩⟩
      · intro h1
        obtain ⟨k, hk⟩ := owner_of_amp_ne_zero a b e hamp p h1
        rw [assignColour_left a b e p h1 k hk]
        exact hk
      · intro h2
        by_cases h1 : (e p).1 = true
        · obtain ⟨k, hk⟩ := owner_of_amp_ne_zero a b e hamp p h1
          have ha : a p = some (assignColour a b e p) := by
            rw [assignColour_left a b e p h1 k hk]
            exact hk
          have hab : a p = b p := hc p h1 h2
          rw [← hab]
          exact ha
        · obtain ⟨k, hk⟩ := owner_of_amp_ne_zero_right a b e hamp p h2
          rw [assignColour_right a b e p h1 h2 k hk]
          exact hk
    have hnu : ∀ n, ¬ uses n a b e := fun n hu => hnc (forces_compatible hp hu)
    have hd : discrepancy q i r a b e = 0 := by
      simp [discrepancy, hnu, share, hnc]
    rw [hd, mul_zero]

/-- The assignment indicator is a product of per-prime indicators, so the
number of assigned colourings is a product over the actual primes. -/
theorem assigned_sum {x w : ℕ} {i : Owner} (a b : Word x w i) (e : Hits x w) :
    (∑ ω : Colour x w i, if assigned ω a b e then (1:ℝ) else 0) =
      ∏ p : Index x w, ∑ k : Others i,
        if ((e p).1 = true → a p = some k) ∧ ((e p).2 = true → b p = some k)
          then (1:ℝ) else 0 := by
  have h1 : (∑ ω : Colour x w i, if assigned ω a b e then (1:ℝ) else 0) =
      ∑ ω : Colour x w i, ∏ p : Index x w,
        (if ((e p).1 = true → a p = some (ω p)) ∧ ((e p).2 = true → b p = some (ω p))
          then (1:ℝ) else 0) := by
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : assigned ω a b e
    · rw [ite_eq_left h]
      exact (prod_eq_one fun p _ => ite_eq_left (h p)).symm
    · rw [ite_eq_right h]
      obtain ⟨p, hp⟩ := not_forall.mp h
      refine (prod_eq_zero (mem_univ p) ?_).symm
      exact ite_eq_right hp
  rw [h1]
  exact (Fintype.prod_sum (fun (p : Index x w) (k : Others i) =>
    if ((e p).1 = true → a p = some k) ∧ ((e p).2 = true → b p = some k)
      then (1:ℝ) else 0)).symm

/-- If at least one colouring is assigned, the owners on the support are
forced and the remaining primes are free: the fibre has exactly
36^{|P minus S|} elements. -/
theorem assigned_sum_eq {x w : ℕ} {i : Owner} (a b : Word x w i) (e : Hits x w)
    (ω₀ : Colour x w i) (h0 : assigned ω₀ a b e) :
    (∑ ω : Colour x w i, if assigned ω a b e then (1:ℝ) else 0) =
      (36 : ℝ)^((univ \ support e).card) := by
  rw [assigned_sum]
  have hloc : ∀ p : Index x w,
      (∑ k : Others i,
        if ((e p).1 = true → a p = some k) ∧ ((e p).2 = true → b p = some k)
          then (1:ℝ) else 0) = if p ∈ support e then 1 else 36 := by
    intro p
    by_cases hp : p ∈ support e
    · rw [ite_eq_left hp]
      have hkey : ∀ k : Others i,
          ((e p).1 = true → a p = some k) ∧ ((e p).2 = true → b p = some k) → k = ω₀ p := by
        intro k ⟨hk1, hk2⟩
        rcases hit_of_mem_support hp with h1 | h2
        · have hk1' := hk1 h1
          have h0' := (h0 p).1 h1
          rw [h0'] at hk1'
          injection hk1' with hkk
          exact hkk.symm
        · have hk2' := hk2 h2
          have h0' := (h0 p).2 h2
          rw [h0'] at hk2'
          injection hk2' with hkk
          exact hkk.symm
      rw [sum_eq_single (ω₀ p)]
      · rw [ite_eq_left (h0 p)]
      · intro k _ hk
        rw [ite_eq_right (fun hc => hk (hkey k hc))]
      · simp
    · rw [ite_eq_right hp]
      have he : e p = (false, false) := by
        by_contra hne
        exact hp (mem_support.mpr hne)
      have hcond : ∀ k : Others i,
          ((e p).1 = true → a p = some k) ∧ ((e p).2 = true → b p = some k) := by
        intro k
        rw [he]
        exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
      have hsum : (∑ k : Others i,
          if ((e p).1 = true → a p = some k) ∧ ((e p).2 = true → b p = some k)
            then (1:ℝ) else 0) = ∑ _k : Others i, (1:ℝ) :=
        sum_congr rfl fun k _ => ite_eq_left (hcond k)
      rw [hsum, sum_const, card_univ, card_others, nsmul_eq_mul, mul_one]
      norm_num
  have hprod : (∏ p : Index x w, ∑ k : Others i,
      if ((e p).1 = true → a p = some k) ∧ ((e p).2 = true → b p = some k)
        then (1:ℝ) else 0) = ∏ p : Index x w, if p ∈ support e then (1:ℝ) else 36 :=
    prod_congr rfl fun p _ => hloc p
  rw [hprod]
  have hsplit : (∏ p : Index x w, if p ∈ support e then (1:ℝ) else 36) =
      (∏ _p ∈ univ \ support e, (36:ℝ)) * (∏ _p ∈ support e, (1:ℝ)) := by
    rw [← prod_sdiff (subset_univ (support e))]
    refine congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) ?_ ?_
    · refine prod_congr rfl fun p hp => ite_eq_right (mem_sdiff.mp hp).2
    · refine prod_congr rfl fun p hp => ite_eq_left hp
  rw [hsplit, prod_const, prod_const_one, mul_one]

/-- The colouring average identity. -/
theorem colouring_average {x w : ℕ} {i : Owner} (q : Test) (r : ℕ)
    (hx : 1 < x) (hw : 0 < w) (hp : ∀ p : Index x w, 168 < p.val)
    (a b : Word x w i) (e : Hits x w) :
    (36 : ℝ)^(Fintype.card (Index x w)) * (amp a b e * discrepancy q i r a b e) =
      ∑ ω : Colour x w i, (36 : ℝ)^((support e).card) *
        (if assigned ω a b e then amp a b e * classDiscrepancy q i x w r ω hw (support e) else 0) := by
  by_cases hex : ∃ ω : Colour x w i, assigned ω a b e
  · obtain ⟨ω₀, h0⟩ := hex
    have hcount : (∑ ω : Colour x w i, if assigned ω a b e then (1:ℝ) else 0) =
        (36 : ℝ)^((univ \ support e).card) := assigned_sum_eq a b e ω₀ h0
    have hterm : (∑ ω : Colour x w i, (36 : ℝ)^((support e).card) *
        (if assigned ω a b e then amp a b e * classDiscrepancy q i x w r ω hw (support e) else 0)) =
      (36 : ℝ)^((support e).card) * (amp a b e * discrepancy q i r a b e) *
        (∑ ω : Colour x w i, if assigned ω a b e then (1:ℝ) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun ω _ => ?_
      by_cases hω : assigned ω a b e
      · rw [ite_eq_left hω, ite_eq_left hω,
          discrepancy_eq_class q r hx hw hp ω a b e hω]
        ring
      · rw [ite_eq_right hω, ite_eq_right hω]
        ring
    rw [hterm, hcount]
    have hcard : (univ \ support e).card + (support e).card = Fintype.card (Index x w) := by
      rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ]
    have hpow : (36 : ℝ)^((support e).card) * (36 : ℝ)^((univ \ support e).card) =
        (36 : ℝ)^(Fintype.card (Index x w)) := by
      rw [← pow_add, add_comm, hcard]
    calc (36 : ℝ)^(Fintype.card (Index x w)) * (amp a b e * discrepancy q i r a b e)
        = ((36 : ℝ)^((support e).card) * (36 : ℝ)^((univ \ support e).card)) *
            (amp a b e * discrepancy q i r a b e) := by rw [hpow]
      _ = (36 : ℝ)^((support e).card) * (amp a b e * discrepancy q i r a b e) *
            (36 : ℝ)^((univ \ support e).card) := by ring
  · have hzero : amp a b e * discrepancy q i r a b e = 0 := no_assigned_zero q r hp a b e hex
    rw [hzero, mul_zero]
    refine (sum_eq_zero fun ω _ => ?_).symm
    rw [ite_eq_right (fun hω => hex ⟨ω, hω⟩), mul_zero]

#print axioms assignColour
#print axioms owner_of_amp_ne_zero
#print axioms owner_of_amp_ne_zero_right
#print axioms no_assigned_zero
#print axioms assigned_sum
#print axioms assigned_sum_eq
#print axioms colouring_average

end
end PrimeGap37.ExtF
