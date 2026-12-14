import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.Floor.Defs

 

noncomputable section
open Finset

namespace PrimeGap37.SwitchStopping

 

 
def smallPrimes (Z : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil Z)).filter (fun q => q.Prime ∧ (q : ℝ) < Z)

lemma mem_smallPrimes {Z : ℝ} {q : ℕ} :
    q ∈ smallPrimes Z ↔ q.Prime ∧ (q : ℝ) < Z := by
  simp [smallPrimes, Nat.lt_ceil]

 
def roughProd (P : Finset ℕ) (w : ℕ) : ℤ :=
  ∏ q ∈ P, (if q ∣ w then 0 else 1)

 
def resProd (P : Finset ℕ) (p w : ℕ) : ℤ :=
  ∏ q ∈ P.filter (fun x => p < x), (if q ∣ w then 0 else 1)

 
def crossTerm (B : ℝ) (c w : ℕ) (P : Finset ℕ) (p : ℕ) (S' : Finset ℕ) : ℤ :=
  if ((c * (∏ q ∈ S', q) : ℕ) : ℝ) < B ∧ B ≤ ((c * (∏ q ∈ S', q) * p : ℕ) : ℝ) ∧
      (∀ q ∈ S', q ∣ w) ∧ p ∣ w then
    (-1 : ℤ) ^ (S'.card + 1) * resProd P p w
  else 0

 
def crossSum (B : ℝ) (c w : ℕ) (P : Finset ℕ) : ℤ :=
  ∑ p ∈ P, ∑ S' ∈ (P.filter (fun x => x < p)).powerset, crossTerm B c w P p S'

 
def freeTerm (B : ℝ) (c w : ℕ) (S : Finset ℕ) : ℤ :=
  if ((c * (∏ q ∈ S, q) : ℕ) : ℝ) < B ∧ (∀ q ∈ S, q ∣ w) then (-1 : ℤ) ^ S.card else 0

 
def freeSum (B : ℝ) (c w : ℕ) (P : Finset ℕ) : ℤ :=
  ∑ S ∈ P.powerset, freeTerm B c w S

 

lemma ite_of_pos {p : Prop} [Decidable p] (h : p) {α : Type*} {a b : α} :
    (if p then a else b) = a := by
  simp [h]

lemma ite_of_neg {p : Prop} [Decidable p] (h : ¬ p) {α : Type*} {a b : α} :
    (if p then a else b) = b := by
  simp [h]

lemma crossTerm_of {B : ℝ} {c w p : ℕ} {P S' : Finset ℕ}
    (h : ((c * (∏ q ∈ S', q) : ℕ) : ℝ) < B ∧ B ≤ ((c * (∏ q ∈ S', q) * p : ℕ) : ℝ) ∧
      (∀ q ∈ S', q ∣ w) ∧ p ∣ w) :
    crossTerm B c w P p S' = (-1 : ℤ) ^ (S'.card + 1) * resProd P p w := by
  unfold crossTerm
  exact ite_of_pos h

lemma crossTerm_of_neg {B : ℝ} {c w p : ℕ} {P S' : Finset ℕ}
    (h : ¬ (((c * (∏ q ∈ S', q) : ℕ) : ℝ) < B ∧ B ≤ ((c * (∏ q ∈ S', q) * p : ℕ) : ℝ) ∧
      (∀ q ∈ S', q ∣ w) ∧ p ∣ w)) :
    crossTerm B c w P p S' = 0 := by
  unfold crossTerm
  exact ite_of_neg h

lemma freeTerm_of {B : ℝ} {c w : ℕ} {S : Finset ℕ}
    (h : ((c * (∏ q ∈ S, q) : ℕ) : ℝ) < B ∧ (∀ q ∈ S, q ∣ w)) :
    freeTerm B c w S = (-1 : ℤ) ^ S.card := by
  unfold freeTerm
  exact ite_of_pos h

lemma freeTerm_of_neg {B : ℝ} {c w : ℕ} {S : Finset ℕ}
    (h : ¬ (((c * (∏ q ∈ S, q) : ℕ) : ℝ) < B ∧ (∀ q ∈ S, q ∣ w))) :
    freeTerm B c w S = 0 := by
  unfold freeTerm
  exact ite_of_neg h

 

 
lemma roughProd_empty (w : ℕ) : roughProd ∅ w = 1 := by
  simp [roughProd]

 
lemma crossSum_empty (B : ℝ) (c w : ℕ) : crossSum B c w ∅ = 0 := by
  simp [crossSum]

 
lemma crossTerm_empty (B : ℝ) (c w : ℕ) (P : Finset ℕ) (p : ℕ) :
    crossTerm B c w P p ∅ =
      if (c : ℝ) < B ∧ B ≤ ((c * p : ℕ) : ℝ) ∧ p ∣ w then - resProd P p w else 0 := by
  have hcond : (((c * (∏ q ∈ (∅ : Finset ℕ), q) : ℕ) : ℝ) < B ∧
      B ≤ ((c * (∏ q ∈ (∅ : Finset ℕ), q) * p : ℕ) : ℝ) ∧
      (∀ q ∈ (∅ : Finset ℕ), q ∣ w) ∧ p ∣ w) ↔
      ((c : ℝ) < B ∧ B ≤ ((c * p : ℕ) : ℝ) ∧ p ∣ w) := by
    simp only [Finset.prod_empty, mul_one]
    exact ⟨fun ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4⟩,
      fun ⟨h1, h2, h4⟩ => ⟨h1, h2, fun q hq => absurd hq (Finset.notMem_empty q), h4⟩⟩
  by_cases h : (c : ℝ) < B ∧ B ≤ ((c * p : ℕ) : ℝ) ∧ p ∣ w
  · rw [ite_of_pos h, crossTerm_of (hcond.mpr h)]
    simp only [card_empty, zero_add, pow_one]
    ring
  · rw [ite_of_neg h, crossTerm_of_neg (fun h' => h (hcond.mp h'))]

 
lemma freeTerm_empty (B : ℝ) (c w : ℕ) :
    freeTerm B c w ∅ = if (c : ℝ) < B then 1 else 0 := by
  unfold freeTerm
  simp only [Finset.prod_empty, mul_one, card_empty, pow_zero]
  by_cases h : (c : ℝ) < B
  · have h' : ((c : ℝ) < B ∧ ∀ q ∈ (∅ : Finset ℕ), q ∣ w) :=
      ⟨h, fun q hq => absurd hq (Finset.notMem_empty q)⟩
    rw [ite_of_pos h', ite_of_pos h]
  · have h' : ¬ ((c : ℝ) < B ∧ ∀ q ∈ (∅ : Finset ℕ), q ∣ w) := fun ⟨h1, _⟩ => h h1
    rw [ite_of_neg h', ite_of_neg h]

 

 
lemma sum_powerset_insert {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (ha : a ∉ s)
    (F : Finset α → ℤ) :
    (∑ t ∈ (insert a s).powerset, F t) = ∑ t ∈ s.powerset, (F t + F (insert a t)) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [Finset.sum_add_distrib]
    · intro t₁ ht₁ t₂ ht₂ h
      have ha₁ : a ∉ t₁ := fun h' => ha (mem_powerset.mp ht₁ h')
      have ha₂ : a ∉ t₂ := fun h' => ha (mem_powerset.mp ht₂ h')
      have h' := congrArg (fun u : Finset α => u.erase a) h
      simpa only [erase_insert ha₁, erase_insert ha₂] using h'
  · rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht₂
    exact ha (mem_powerset.mp ht₁ (mem_insert_self a u))

 
lemma moebius_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    ArithmeticFunction.moebius (∏ q ∈ S, q) = (-1 : ℤ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : a.Prime := hS a (mem_insert_self a s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      refine Nat.coprime_prod_right_iff.mpr (fun q hq => ?_)
      refine (Nat.Prime.coprime_iff_not_dvd ha').mpr (fun h => ?_)
      have hqa : q = a := by
        rcases (Nat.dvd_prime (hs' q hq)).mp h with h1 | h2
        · exact absurd h1 ha'.ne_one
        · exact h2.symm
      exact ha (hqa ▸ hq)
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ,
      ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
        ArithmeticFunction.isMultiplicative_moebius hcop,
      ArithmeticFunction.moebius_apply_prime ha', ih hs']
    ring

 
lemma prod_dvd_iff {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (w : ℕ) :
    (∏ q ∈ S, q) ∣ w ↔ ∀ q ∈ S, q ∣ w := by
  constructor
  · intro h q hq
    exact dvd_trans (Finset.dvd_prod_of_mem (f := fun x : ℕ => x) hq) h
  · intro h
    exact Finset.prod_primes_dvd w (fun q hq => Nat.prime_iff.mp (hS q hq)) h

 
lemma sel_dvd_iff {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S)
    (w : ℕ) :
    ((∀ q ∈ S, q ∣ w) ∧ p ∣ w) ↔ (∏ q ∈ S, q) * p ∣ w := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∏ q ∈ insert p S, q ∣ w :=
      Finset.prod_primes_dvd w
        (fun q hq => by
          rcases mem_insert.mp hq with hqp | hqS
          · rw [hqp]; exact Nat.prime_iff.mp hp
          · exact Nat.prime_iff.mp (hS q hqS))
        (fun q hq => by
          rcases mem_insert.mp hq with hqp | hqS
          · rw [hqp]; exact h2
          · exact h1 q hqS)
    rwa [prod_insert hpS, mul_comm] at h3
  · rintro h
    exact ⟨(prod_dvd_iff hS w).mp (dvd_trans (dvd_mul_right _ _) h),
      dvd_trans (dvd_mul_left _ _) h⟩

 
lemma prod_ite_dvd (S : Finset ℕ) (w : ℕ) :
    (∏ q ∈ S, (if q ∣ w then (0 : ℤ) else 1)) = if ∀ q ∈ S, ¬ q ∣ w then 1 else 0 := by
  by_cases h : ∀ q ∈ S, ¬ q ∣ w
  · rw [ite_of_pos h]
    exact Finset.prod_eq_one (fun q hq => ite_of_neg (h q hq))
  · rw [ite_of_neg h]
    obtain ⟨q, hq, hqw⟩ : ∃ q ∈ S, q ∣ w := by
      by_contra h'
      exact h (fun q hq hqw => h' ⟨q, hq, hqw⟩)
    exact Finset.prod_eq_zero hq (ite_of_pos hqw)

lemma resProd_eq_indicator (P : Finset ℕ) (p w : ℕ) :
    resProd P p w = if ∀ q ∈ P.filter (fun x => p < x), ¬ q ∣ w then 1 else 0 :=
  prod_ite_dvd _ _

 
lemma prime_dvd_prod_mem {q : ℕ} (hq : q.Prime) {S : Finset ℕ} (h : q ∣ ∏ x ∈ S, x) :
    ∃ x ∈ S, q ∣ x := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty] at h
    exact absurd (Nat.dvd_one.mp h) hq.ne_one
  | insert a s ha ih =>
    rw [prod_insert ha] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hx'⟩ := ih h2
      exact ⟨x, mem_insert_of_mem hx, hx'⟩

 

 
lemma crossTerm_insert (B : ℝ) (c w : ℕ) (P : Finset ℕ) (p q : ℕ) (S : Finset ℕ) (hq : q ∉ S) :
    crossTerm B c w P p (insert q S) = if q ∣ w then - crossTerm B (c * q) w P p S else 0 := by
  have h1 : c * (q * ∏ x ∈ S, x) = c * q * ∏ x ∈ S, x := by ring
  by_cases hqw : q ∣ w
  · rw [ite_of_pos hqw]
    have hcond : (((c * (∏ x ∈ insert q S, x) : ℕ) : ℝ) < B ∧
        B ≤ ((c * (∏ x ∈ insert q S, x) * p : ℕ) : ℝ) ∧ (∀ x ∈ insert q S, x ∣ w) ∧ p ∣ w) ↔
        (((c * q * (∏ x ∈ S, x) : ℕ) : ℝ) < B ∧
        B ≤ ((c * q * (∏ x ∈ S, x) * p : ℕ) : ℝ) ∧ (∀ x ∈ S, x ∣ w) ∧ p ∣ w) := by
      simp only [prod_insert hq, Finset.forall_mem_insert, hqw, true_and, h1]
    by_cases hC : (((c * q * (∏ x ∈ S, x) : ℕ) : ℝ) < B ∧
        B ≤ ((c * q * (∏ x ∈ S, x) * p : ℕ) : ℝ) ∧ (∀ x ∈ S, x ∣ w) ∧ p ∣ w)
    · rw [crossTerm_of (hcond.mpr hC), crossTerm_of hC]
      rw [card_insert_of_notMem hq, pow_add, pow_one]
      ring
    · rw [crossTerm_of_neg (fun h => hC (hcond.mp h)), crossTerm_of_neg hC]
      ring
  · rw [ite_of_neg hqw]
    refine crossTerm_of_neg ?_
    rintro ⟨_, _, h3, _⟩
    exact hqw (h3 q (mem_insert_self q S))

lemma freeTerm_insert (B : ℝ) (c w : ℕ) (q : ℕ) (S : Finset ℕ) (hq : q ∉ S) :
    freeTerm B c w (insert q S) = if q ∣ w then - freeTerm B (c * q) w S else 0 := by
  have h1 : c * (q * ∏ x ∈ S, x) = c * q * ∏ x ∈ S, x := by ring
  by_cases hqw : q ∣ w
  · rw [ite_of_pos hqw]
    have hcond : (((c * (∏ x ∈ insert q S, x) : ℕ) : ℝ) < B ∧ (∀ x ∈ insert q S, x ∣ w)) ↔
        (((c * q * (∏ x ∈ S, x) : ℕ) : ℝ) < B ∧ (∀ x ∈ S, x ∣ w)) := by
      simp only [prod_insert hq, Finset.forall_mem_insert, hqw, true_and, h1]
    by_cases hC : (((c * q * (∏ x ∈ S, x) : ℕ) : ℝ) < B ∧ (∀ x ∈ S, x ∣ w))
    · rw [freeTerm_of (hcond.mpr hC), freeTerm_of hC]
      rw [card_insert_of_notMem hq, pow_succ]
      ring
    · rw [freeTerm_of_neg (fun h => hC (hcond.mp h)), freeTerm_of_neg hC]
      ring
  · rw [ite_of_neg hqw]
    refine freeTerm_of_neg ?_
    rintro ⟨_, h2⟩
    exact hqw (h2 q (mem_insert_self q S))

 
lemma crossSum_eq_zero_of_le (B : ℝ) (c w : ℕ) (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (h : B ≤ (c : ℝ)) : crossSum B c w P = 0 := by
  unfold crossSum
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun S' hS' => ?_
  have hS'' : S' ⊆ P := (mem_powerset.mp hS').trans (filter_subset _ _)
  have h1 : 1 ≤ ∏ q ∈ S', q := by
    calc (1 : ℕ) = ∏ _q ∈ S', 1 := by simp
    _ ≤ ∏ q ∈ S', q := Finset.prod_le_prod (fun q hq => (hP q (hS'' hq)).one_le)
  have h2 : (c : ℝ) ≤ ((c * ∏ q ∈ S', q : ℕ) : ℝ) := by
    calc (c : ℝ) = (c : ℝ) * 1 := by ring
    _ ≤ (c : ℝ) * ((∏ q ∈ S', q : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (Nat.cast_nonneg c)
    _ = ((c * ∏ q ∈ S', q : ℕ) : ℝ) := by rw [Nat.cast_mul]
  refine crossTerm_of_neg ?_
  rintro ⟨hlt, _⟩
  linarith

 
lemma freeSum_eq_zero_of_le (B : ℝ) (c w : ℕ) (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (h : B ≤ (c : ℝ)) : freeSum B c w P = 0 := by
  unfold freeSum
  refine Finset.sum_eq_zero fun S hS => ?_
  have hS'' : S ⊆ P := mem_powerset.mp hS
  have h1 : 1 ≤ ∏ q ∈ S, q := by
    calc (1 : ℕ) = ∏ _q ∈ S, 1 := by simp
    _ ≤ ∏ q ∈ S, q := Finset.prod_le_prod (fun q hq => (hP q (hS'' hq)).one_le)
  have h2 : (c : ℝ) ≤ ((c * ∏ q ∈ S, q : ℕ) : ℝ) := by
    calc (c : ℝ) = (c : ℝ) * 1 := by ring
    _ ≤ (c : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (Nat.cast_nonneg c)
    _ = ((c * ∏ q ∈ S, q : ℕ) : ℝ) := by rw [Nat.cast_mul]
  refine freeTerm_of_neg ?_
  rintro ⟨hlt, _⟩
  linarith

 

 
lemma roughProd_eq_sum (P : Finset ℕ) (w : ℕ) :
    roughProd P w = ∑ S ∈ P.powerset, (if ∀ q ∈ S, q ∣ w then (-1 : ℤ) ^ S.card else 0) := by
  induction P using Finset.induction_on with
  | empty => simp [roughProd]
  | insert a s ha ih =>
    have hprod : roughProd (insert a s) w = (if a ∣ w then 0 else 1) * roughProd s w := by
      unfold roughProd; rw [prod_insert ha]
    rw [hprod, ih, sum_powerset_insert a s ha, Finset.mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
    simp only [card_insert_of_notMem haS, Finset.forall_mem_insert]
    by_cases haw : a ∣ w
    · by_cases hSw : ∀ q ∈ S, q ∣ w
      · rw [ite_of_pos haw, ite_of_pos hSw,
          ite_of_pos (p := a ∣ w ∧ ∀ q ∈ S, q ∣ w) ⟨haw, hSw⟩]
        rw [pow_succ]
        ring
      · rw [ite_of_pos haw, ite_of_neg hSw,
          ite_of_neg (p := a ∣ w ∧ ∀ q ∈ S, q ∣ w) (fun h => hSw h.2)]
        ring
    · rw [ite_of_neg haw,
        ite_of_neg (p := a ∣ w ∧ ∀ q ∈ S, q ∣ w) (fun h => haw h.1)]
      ring

 

 
lemma stopping_identity_aux : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) → ∀ (B : ℝ) (c w : ℕ),
    (c : ℝ) < B → roughProd s w = crossSum B c w s + freeSum B c w s := by
  intro s
  refine Finset.strongInductionOn s ?_
  intro t ih hP B c w hc
  by_cases hne : t.Nonempty
  · obtain ⟨q, hq, hminq⟩ : ∃ q ∈ t, ∀ x ∈ t, q ≤ x :=
      ⟨t.min' hne, min'_mem t hne, fun x hx => min'_le t x hx⟩
    have hq' : q ∉ t.erase q := notMem_erase q t
    have hlt : ∀ x ∈ t.erase q, q < x := fun x hx =>
      lt_of_le_of_ne (hminq x (mem_of_mem_erase hx)) (mem_erase.mp hx).1.symm
    have hP' : ∀ p ∈ t.erase q, p.Prime := fun p hp => hP p (mem_of_mem_erase hp)
    have hsub : t.erase q ⊂ t := Finset.erase_ssubset hq
    have hIH := ih (t.erase q) hsub hP' B c w hc
    have hLHS : roughProd t w = (if q ∣ w then 0 else 1) * roughProd (t.erase q) w := by
      unfold roughProd
      rw [← Finset.mul_prod_erase t _ hq]
    have hres_q : resProd t q w = roughProd (t.erase q) w := by
      unfold resProd roughProd
      have hf : t.filter (fun x => q < x) = t.erase q := by
        ext x
        simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hx, hx'⟩ => ⟨ne_of_gt hx', hx⟩,
          fun ⟨hne', hx⟩ => ⟨hx, hlt x (mem_erase.mpr ⟨hne', hx⟩)⟩⟩
      rw [hf]
    have hres_p : ∀ p ∈ t.erase q, resProd t p w = resProd (t.erase q) p w := by
      intro p hp
      unfold resProd
      have hf : t.filter (fun x => p < x) = (t.erase q).filter (fun x => p < x) := by
        ext x
        simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨hx, hx'⟩ => ⟨⟨ne_of_gt (lt_trans (hlt p hp) hx'), hx⟩, hx'⟩,
          fun ⟨⟨_, hx⟩, hx'⟩ => ⟨hx, hx'⟩⟩
      rw [hf]
    have hfilt : ∀ p ∈ t.erase q,
        t.filter (fun x => x < p) = insert q ((t.erase q).filter (fun x => x < p)) := by
      intro p hp
      ext x
      simp only [mem_filter, mem_erase, mem_insert]
      constructor
      · rintro ⟨hx, hx'⟩
        by_cases hxq : x = q
        · exact Or.inl hxq
        · exact Or.inr ⟨⟨hxq, hx⟩, hx'⟩
      · rintro (rfl | ⟨⟨_, hx⟩, hx'⟩)
        · exact ⟨hq, hlt p hp⟩
        · exact ⟨hx, hx'⟩
    have hcross1 : crossSum B c w t =
        (∑ p ∈ t.erase q, ∑ S' ∈ (t.filter (fun x => x < p)).powerset, crossTerm B c w t p S') +
        crossTerm B c w t q ∅ := by
      unfold crossSum
      rw [← Finset.sum_erase_add t _ hq]
      refine congrArg₂ (· + ·) rfl ?_
      have hfilt_q : t.filter (fun x => x < q) = ∅ := by
        rw [filter_eq_empty_iff]
        intro x hx
        simp only [not_lt]
        exact hminq x hx
      rw [hfilt_q, powerset_empty, sum_singleton]
    have hcross2 :
        (∑ p ∈ t.erase q, ∑ S' ∈ (t.filter (fun x => x < p)).powerset, crossTerm B c w t p S') =
        crossSum B c w (t.erase q) - if q ∣ w then crossSum B (c * q) w (t.erase q) else 0 := by
      have hinner : ∀ p ∈ t.erase q,
          (∑ S' ∈ (t.filter (fun x => x < p)).powerset, crossTerm B c w t p S') =
          (∑ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
            crossTerm B c w (t.erase q) p S') +
          (if q ∣ w then
            - (∑ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
                crossTerm B (c * q) w (t.erase q) p S')
           else 0) := by
        intro p hp
        have hqS : q ∉ (t.erase q).filter (fun x => x < p) := fun h => hq' (mem_filter.mp h).1
        rw [hfilt p hp, sum_powerset_insert q _ hqS, Finset.sum_add_distrib]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine sum_congr rfl fun S' _ => ?_
          unfold crossTerm
          rw [hres_p p hp]
        · have hcongr : (∑ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
              crossTerm B c w t p (insert q S')) =
              ∑ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
                (if q ∣ w then - crossTerm B (c * q) w (t.erase q) p S' else 0) := by
            refine sum_congr rfl fun S' hS' => ?_
            have hqS' : q ∉ S' := fun h => hqS (mem_powerset.mp hS' h)
            rw [crossTerm_insert B c w t p q S' hqS']
            by_cases hqw : q ∣ w
            · rw [ite_of_pos hqw, ite_of_pos hqw]
              unfold crossTerm
              rw [hres_p p hp]
            · rw [ite_of_neg hqw, ite_of_neg hqw]
          rw [hcongr]
          by_cases hqw : q ∣ w
          · have h4' : ∀ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
                (if q ∣ w then - crossTerm B (c * q) w (t.erase q) p S' else 0) =
                - crossTerm B (c * q) w (t.erase q) p S' := fun S' _ => ite_of_pos hqw
            rw [sum_congr rfl h4', Finset.sum_neg_distrib, ite_of_pos hqw]
          · have h4' : ∀ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
                (if q ∣ w then - crossTerm B (c * q) w (t.erase q) p S' else 0) = 0 :=
              fun S' _ => ite_of_neg hqw
            rw [sum_congr rfl h4', ite_of_neg hqw]
            simp
      rw [sum_congr rfl hinner, Finset.sum_add_distrib]
      have hA : (∑ p ∈ t.erase q, ∑ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
          crossTerm B c w (t.erase q) p S') = crossSum B c w (t.erase q) := rfl
      by_cases hqw : q ∣ w
      · have hB : (∑ p ∈ t.erase q, (if q ∣ w then
            - (∑ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
                crossTerm B (c * q) w (t.erase q) p S') else 0)) =
            - crossSum B (c * q) w (t.erase q) := by
          have hB' : ∀ p ∈ t.erase q,
              (if q ∣ w then - (∑ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
                  crossTerm B (c * q) w (t.erase q) p S') else 0) =
              - (∑ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
                  crossTerm B (c * q) w (t.erase q) p S') := fun p _ => ite_of_pos hqw
          rw [sum_congr rfl hB', Finset.sum_neg_distrib]
          rfl
        rw [hA, hB, ite_of_pos hqw]
        ring
      · have hB : (∑ p ∈ t.erase q, (if q ∣ w then
            - (∑ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
                crossTerm B (c * q) w (t.erase q) p S') else 0)) = 0 := by
          have hB' : ∀ p ∈ t.erase q,
              (if q ∣ w then - (∑ S' ∈ ((t.erase q).filter (fun x => x < p)).powerset,
                  crossTerm B (c * q) w (t.erase q) p S') else 0) = 0 :=
            fun p _ => ite_of_neg hqw
          rw [sum_congr rfl hB']
          simp
        rw [hA, hB, ite_of_neg hqw]
        ring
    have hcross : crossSum B c w t = crossTerm B c w t q ∅ +
        (crossSum B c w (t.erase q) - if q ∣ w then crossSum B (c * q) w (t.erase q) else 0) := by
      rw [hcross1, hcross2]
      ring
    have hfree : freeSum B c w t = freeSum B c w (t.erase q) -
        if q ∣ w then freeSum B (c * q) w (t.erase q) else 0 := by
      have hpow : t.powerset = (insert q (t.erase q)).powerset := by rw [insert_erase hq]
      have h1 : freeSum B c w t = (∑ S ∈ (t.erase q).powerset, freeTerm B c w S) +
          (∑ S ∈ (t.erase q).powerset, freeTerm B c w (insert q S)) := by
        unfold freeSum
        rw [hpow, sum_powerset_insert q (t.erase q) hq', Finset.sum_add_distrib]
      have hcongr : (∑ S ∈ (t.erase q).powerset, freeTerm B c w (insert q S)) =
          ∑ S ∈ (t.erase q).powerset, (if q ∣ w then - freeTerm B (c * q) w S else 0) :=
        sum_congr rfl fun S hS => freeTerm_insert B c w q S (fun h => hq' (mem_powerset.mp hS h))
      have h2 : (∑ S ∈ (t.erase q).powerset, freeTerm B c w S) = freeSum B c w (t.erase q) := rfl
      have h3 : (∑ S ∈ (t.erase q).powerset, freeTerm B (c * q) w S) =
          freeSum B (c * q) w (t.erase q) := rfl
      rw [h1, hcongr]
      by_cases hqw : q ∣ w
      · have h4 : (∑ S ∈ (t.erase q).powerset,
            (if q ∣ w then - freeTerm B (c * q) w S else 0)) =
            - (∑ S ∈ (t.erase q).powerset, freeTerm B (c * q) w S) := by
          have h4' : ∀ S ∈ (t.erase q).powerset,
              (if q ∣ w then - freeTerm B (c * q) w S else 0) = - freeTerm B (c * q) w S :=
            fun S _ => ite_of_pos hqw
          rw [sum_congr rfl h4', Finset.sum_neg_distrib]
        rw [h4, h2, h3, ite_of_pos hqw]
        ring
      · have h4 : (∑ S ∈ (t.erase q).powerset,
            (if q ∣ w then - freeTerm B (c * q) w S else 0)) = 0 := by
          have h4' : ∀ S ∈ (t.erase q).powerset,
              (if q ∣ w then - freeTerm B (c * q) w S else 0) = 0 :=
            fun S _ => ite_of_neg hqw
          rw [sum_congr rfl h4']
          simp
        rw [h4, h2, ite_of_neg hqw]
        ring
    have hqterm_pos : B ≤ ((c * q : ℕ) : ℝ) → q ∣ w →
        crossTerm B c w t q ∅ = - roughProd (t.erase q) w := by
      intro hB hqw
      have hC : ((c * (∏ x ∈ (∅ : Finset ℕ), x) : ℕ) : ℝ) < B ∧
          B ≤ ((c * (∏ x ∈ (∅ : Finset ℕ), x) * q : ℕ) : ℝ) ∧
          (∀ x ∈ (∅ : Finset ℕ), x ∣ w) ∧ q ∣ w := by
        simp only [Finset.prod_empty, mul_one]
        exact ⟨hc, hB, fun x hx => absurd hx (Finset.notMem_empty x), hqw⟩
      rw [crossTerm_of hC, hres_q]
      simp only [card_empty, zero_add, pow_one]
      ring
    have hqterm_neg : ¬ (B ≤ ((c * q : ℕ) : ℝ) ∧ q ∣ w) → crossTerm B c w t q ∅ = 0 := by
      intro h
      refine crossTerm_of_neg ?_
      rintro ⟨_, h2, _, h3⟩
      simp only [Finset.prod_empty, mul_one] at h2
      exact h ⟨h2, h3⟩
    rw [hLHS, hcross, hfree]
    by_cases hqw : q ∣ w
    · rw [ite_of_pos hqw, ite_of_pos hqw, ite_of_pos hqw, zero_mul]
      by_cases hcq : ((c * q : ℕ) : ℝ) < B
      · rw [hqterm_neg (fun ⟨h1, _⟩ => not_le_of_gt hcq h1)]
        have hIH2 : roughProd (t.erase q) w =
            crossSum B (c * q) w (t.erase q) + freeSum B (c * q) w (t.erase q) :=
          ih (t.erase q) hsub hP' B (c * q) w hcq
        linarith [hIH, hIH2]
      · rw [hqterm_pos (not_lt.mp hcq) hqw,
          crossSum_eq_zero_of_le B (c * q) w (t.erase q) hP' (not_lt.mp hcq),
          freeSum_eq_zero_of_le B (c * q) w (t.erase q) hP' (not_lt.mp hcq)]
        linarith [hIH]
    · rw [ite_of_neg hqw, ite_of_neg hqw, ite_of_neg hqw, one_mul,
        hqterm_neg (fun ⟨_, h1⟩ => hqw h1)]
      linarith [hIH]
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp [roughProd, crossSum, freeSum, freeTerm, hc]

 

 
lemma crossTerm_eq_moebius (B : ℝ) (c w : ℕ) (P : Finset ℕ) (p : ℕ) (S' : Finset ℕ)
    (hS' : ∀ q ∈ S', q.Prime) (hp : p.Prime) (hpS : p ∉ S') :
    crossTerm B c w P p S' =
      if ((c * (∏ q ∈ S', q) : ℕ) : ℝ) < B ∧ B ≤ ((c * (∏ q ∈ S', q) * p : ℕ) : ℝ) ∧
          (∏ q ∈ S', q) * p ∣ w then
        - (ArithmeticFunction.moebius (∏ q ∈ S', q)) *
          (if ∀ q ∈ P.filter (fun x => p < x), ¬ q ∣ w then 1 else 0)
      else 0 := by
  by_cases hC : ((c * (∏ q ∈ S', q) : ℕ) : ℝ) < B ∧
      B ≤ ((c * (∏ q ∈ S', q) * p : ℕ) : ℝ) ∧ (∏ q ∈ S', q) * p ∣ w
  · rw [ite_of_pos hC]
    obtain ⟨h1, h2, h3⟩ := hC
    obtain ⟨h4, h5⟩ := (sel_dvd_iff hS' hp hpS w).mpr h3
    rw [crossTerm_of ⟨h1, h2, h4, h5⟩, moebius_prod_primes hS', resProd_eq_indicator, pow_succ]
    ring
  · rw [ite_of_neg hC]
    refine crossTerm_of_neg ?_
    rintro ⟨h1, h2, h4, h5⟩
    exact hC ⟨h1, h2, (sel_dvd_iff hS' hp hpS w).mp ⟨h4, h5⟩⟩

 
lemma freeTerm_eq_moebius (B : ℝ) (c w : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    freeTerm B c w S =
      if ((c * (∏ q ∈ S, q) : ℕ) : ℝ) < B ∧ (∏ q ∈ S, q) ∣ w then
        ArithmeticFunction.moebius (∏ q ∈ S, q)
      else 0 := by
  by_cases hC : ((c * (∏ q ∈ S, q) : ℕ) : ℝ) < B ∧ (∏ q ∈ S, q) ∣ w
  · rw [ite_of_pos hC]
    rw [freeTerm_of ⟨hC.1, (prod_dvd_iff hS w).mp hC.2⟩, moebius_prod_primes hS]
  · rw [ite_of_neg hC]
    refine freeTerm_of_neg ?_
    rintro ⟨h1, h2⟩
    exact hC ⟨h1, (prod_dvd_iff hS w).mpr h2⟩

 
theorem stopping_identity (Z B : ℝ) (J w₀ : ℕ) (hJ : (J : ℝ) < B) :
    (∏ q ∈ smallPrimes Z, (if q ∣ w₀ then (0 : ℤ) else 1)) =
      (∑ p ∈ smallPrimes Z, ∑ S' ∈ ((smallPrimes Z).filter (fun x => x < p)).powerset,
        if ((J * (∏ q ∈ S', q) : ℕ) : ℝ) < B ∧ B ≤ ((J * (∏ q ∈ S', q) * p : ℕ) : ℝ) ∧
            (∏ q ∈ S', q) * p ∣ w₀ then
          - (ArithmeticFunction.moebius (∏ q ∈ S', q)) *
            (if ∀ q ∈ (smallPrimes Z).filter (fun x => p < x), ¬ q ∣ w₀ then 1 else 0)
        else 0)
      + (∑ S ∈ (smallPrimes Z).powerset,
        if ((J * (∏ q ∈ S, q) : ℕ) : ℝ) < B ∧ (∏ q ∈ S, q) ∣ w₀ then
          ArithmeticFunction.moebius (∏ q ∈ S, q)
        else 0) := by
  have hP : ∀ q ∈ smallPrimes Z, q.Prime := fun q hq => (mem_smallPrimes.mp hq).1
  have h' : (∏ q ∈ smallPrimes Z, (if q ∣ w₀ then (0 : ℤ) else 1)) =
      crossSum B J w₀ (smallPrimes Z) + freeSum B J w₀ (smallPrimes Z) :=
    stopping_identity_aux (smallPrimes Z) hP B J w₀ hJ
  rw [h']
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold crossSum
    refine sum_congr rfl fun p hp => sum_congr rfl fun S' hS' => ?_
    have hS'' : ∀ q ∈ S', q.Prime :=
      fun q hq => hP q ((mem_powerset.mp hS').trans (filter_subset _ _) hq)
    have hpS : p ∉ S' :=
      fun h => lt_irrefl p ((mem_filter.mp (mem_powerset.mp hS' h)).2)
    exact crossTerm_eq_moebius B J w₀ (smallPrimes Z) p S' hS'' (hP p hp) hpS
  · unfold freeSum
    refine sum_congr rfl fun S hS => ?_
    exact freeTerm_eq_moebius B J w₀ S (fun q hq => hP q (mem_powerset.mp hS hq))

 
theorem stopping_already_crossed (Z B : ℝ) (J w₀ : ℕ) (_hJ : B ≤ (J : ℝ)) :
    (∏ q ∈ smallPrimes Z, (if q ∣ w₀ then (0 : ℤ) else 1)) =
      ∑ S ∈ (smallPrimes Z).powerset,
        if (∏ q ∈ S, q) ∣ w₀ then ArithmeticFunction.moebius (∏ q ∈ S, q) else 0 := by
  have hP : ∀ q ∈ smallPrimes Z, q.Prime := fun q hq => (mem_smallPrimes.mp hq).1
  have h : (∏ q ∈ smallPrimes Z, (if q ∣ w₀ then (0 : ℤ) else 1)) =
      ∑ S ∈ (smallPrimes Z).powerset, (if ∀ q ∈ S, q ∣ w₀ then (-1 : ℤ) ^ S.card else 0) :=
    roughProd_eq_sum (smallPrimes Z) w₀
  rw [h]
  refine sum_congr rfl fun S hS => ?_
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => hP q (mem_powerset.mp hS hq)
  by_cases hc2 : (∏ q ∈ S, q) ∣ w₀
  · rw [ite_of_pos hc2, ite_of_pos ((prod_dvd_iff hSp w₀).mp hc2), moebius_prod_primes hSp]
  · rw [ite_of_neg hc2, ite_of_neg (fun h' => hc2 ((prod_dvd_iff hSp w₀).mpr h'))]

 

 
theorem largest_prime_lt (Z : ℝ) (p : ℕ) (S' : Finset ℕ)
    (hS' : S' ⊆ (smallPrimes Z).filter (fun x => x < p)) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ ∏ x ∈ S', x) : q < p := by
  obtain ⟨x, hx, hqx⟩ := prime_dvd_prod_mem hq hd
  have hx' := mem_filter.mp (hS' hx)
  have hxprime : x.Prime := (mem_smallPrimes.mp hx'.1).1
  have hqeq : q = x := by
    rcases (Nat.dvd_prime hxprime).mp hqx with h1 | h2
    · exact absurd h1 hq.ne_one
    · exact h2
  rw [hqeq]
  exact hx'.2

 
theorem remaining_indicator (Z : ℝ) (p d' w' : ℕ) (hp : p.Prime)
    (hd' : ∀ q, q.Prime → q ∣ d' → q < p) :
    (∀ q ∈ (smallPrimes Z).filter (fun x => p < x), ¬ q ∣ d' * p * w') ↔
      (∀ q, q.Prime → q ∣ w' → ¬ (p < q ∧ (q : ℝ) < Z)) := by
  constructor
  · intro h q hq hqw ⟨h1, h2⟩
    have hmem : q ∈ (smallPrimes Z).filter (fun x => p < x) :=
      mem_filter.mpr ⟨mem_smallPrimes.mpr ⟨hq, h2⟩, h1⟩
    exact h q hmem (dvd_mul_of_dvd_right hqw (d' * p))
  · intro h q hq hdvd
    obtain ⟨hqm, hqp⟩ := mem_filter.mp hq
    obtain ⟨hprime, hZ⟩ := mem_smallPrimes.mp hqm
    have hqdp : ¬ q ∣ d' := fun h' => not_lt_of_gt hqp (hd' q hprime h')
    have hqne : q ≠ p := ne_of_gt hqp
    have hq' : q ∣ w' := by
      rcases hprime.dvd_mul.mp hdvd with h1 | h2
      · rcases hprime.dvd_mul.mp h1 with h3 | h4
        · exact absurd h3 hqdp
        · rcases (Nat.dvd_prime hp).mp h4 with h5 | h6
          · exact absurd h5 hprime.ne_one
          · exact absurd h6 hqne
      · exact h2
    exact h q hprime hq' ⟨hqp, hZ⟩

 
lemma remaining_indicator_mul (Z : ℝ) (p d' w' m : ℕ) (hp : p.Prime)
    (hd' : ∀ q, q.Prime → q ∣ d' → q < p) :
    (∀ q ∈ (smallPrimes Z).filter (fun x => p < x), ¬ q ∣ d' * p * (m * w')) ↔
      (∀ q, q.Prime → q ∣ m * w' → ¬ (p < q ∧ (q : ℝ) < Z)) :=
  remaining_indicator Z p d' (m * w') hp hd'

 
theorem crossing_term_structure (Z B : ℝ) (J w₀ p : ℕ) (S' : Finset ℕ)
    (hS' : S' ⊆ (smallPrimes Z).filter (fun x => x < p)) (hp : p ∈ smallPrimes Z)
    (hcross : ((J * (∏ q ∈ S', q) : ℕ) : ℝ) < B ∧ B ≤ ((J * (∏ q ∈ S', q) * p : ℕ) : ℝ))
    (hw : (∏ q ∈ S', q) * p ∣ w₀) :
    crossTerm B J w₀ (smallPrimes Z) p S' = - (ArithmeticFunction.moebius (∏ q ∈ S', q)) ↔
      (∀ q, q.Prime → q ∣ w₀ / ((∏ q ∈ S', q) * p) → ¬ (p < q ∧ (q : ℝ) < Z)) := by
  have hSp : ∀ q ∈ S', q.Prime :=
    fun q hq => (mem_smallPrimes.mp ((mem_filter.mp (hS' hq)).1)).1
  have hpS : p ∉ S' := fun h => lt_irrefl p ((mem_filter.mp (hS' h)).2)
  have hd' : ∀ q, q.Prime → q ∣ ∏ x ∈ S', x → q < p :=
    fun q hq hd => largest_prime_lt Z p S' hS' q hq hd
  have h1 := crossTerm_eq_moebius B J w₀ (smallPrimes Z) p S' hSp
    (mem_smallPrimes.mp hp).1 hpS
  have hcond : ((J * (∏ q ∈ S', q) : ℕ) : ℝ) < B ∧
      B ≤ ((J * (∏ q ∈ S', q) * p : ℕ) : ℝ) ∧ (∏ q ∈ S', q) * p ∣ w₀ :=
    ⟨hcross.1, hcross.2, hw⟩
  rw [ite_of_pos hcond] at h1
  rw [h1]
  have h2 := remaining_indicator Z p (∏ q ∈ S', q) (w₀ / ((∏ q ∈ S', q) * p))
    (mem_smallPrimes.mp hp).1 hd'
  have hdiv : w₀ = (∏ q ∈ S', q) * p * (w₀ / ((∏ q ∈ S', q) * p)) :=
    (Nat.mul_div_cancel' hw).symm
  rw [← hdiv] at h2
  have hμ : ArithmeticFunction.moebius (∏ q ∈ S', q) = (-1 : ℤ) ^ S'.card :=
    moebius_prod_primes hSp
  have hμ0 : ArithmeticFunction.moebius (∏ q ∈ S', q) ≠ 0 := by
    rw [hμ]; exact pow_ne_zero _ (by norm_num)
  constructor
  · intro h
    by_contra hn
    have hC : ¬ ∀ q ∈ (smallPrimes Z).filter (fun x => p < x), ¬ q ∣ w₀ :=
      fun hc => hn (h2.mp hc)
    rw [ite_of_neg hC, mul_zero] at h
    exact hμ0 (by linarith [h])
  · intro hN
    have hC : ∀ q ∈ (smallPrimes Z).filter (fun x => p < x), ¬ q ∣ w₀ := h2.mpr hN
    rw [ite_of_pos hC, mul_one]

 

 
theorem stopping_identity_C (Z B : ℝ) (n d : ℕ) (hd : (d : ℝ) < B) :
    roughProd (smallPrimes Z) n = crossSum B d n (smallPrimes Z) + freeSum B d n (smallPrimes Z) :=
  stopping_identity_aux (smallPrimes Z) (fun _ hq => (mem_smallPrimes.mp hq).1) B d n hd

 
theorem stopping_identity_U (Z B : ℝ) (s t u : ℕ) (hst : ((s * t : ℕ) : ℝ) < B) :
    roughProd (smallPrimes Z) u =
      crossSum B (s * t) u (smallPrimes Z) + freeSum B (s * t) u (smallPrimes Z) :=
  stopping_identity_aux (smallPrimes Z) (fun _ hq => (mem_smallPrimes.mp hq).1) B (s * t) u hst

 
theorem stopping_identity_R (Z B : ℝ) (w₁ w₂ : ℕ) (hw : (w₁ : ℝ) < B) :
    roughProd (smallPrimes Z) w₂ =
      crossSum B w₁ w₂ (smallPrimes Z) + freeSum B w₁ w₂ (smallPrimes Z) :=
  stopping_identity_aux (smallPrimes Z) (fun _ hq => (mem_smallPrimes.mp hq).1) B w₁ w₂ hw

end PrimeGap37.SwitchStopping
