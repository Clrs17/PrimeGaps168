import Target168ExtFSupport

/-! target168_rough_colouring.md §2. The explicit per-prime cost of the
contraction.  At a prime outside the support the two free legs give
F_p^2 ≤ L_p^72; at a prime of the support the two single hits and the
one double hit give 2 L_p F_p + L_p^2 ≤ 3 L_p^72, with
L_p = 1 + 1/(p-1) and F_p = 1 + 36/(p-1).  The sum over the retained
pairs is enlarged to independent per-prime choices by the original
key_injective, and the sum over hit tables with a fixed support is a
product of per-prime sums. -/

open Finset
open scoped Classical

namespace PrimeGap37.ExtF

open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Others)
open Local (Index)
open Mass (fullMass)
open GateAuditCenter (Hits support modulus Word Key amp weight free pos Item key
  key_injective mem_support)

noncomputable section

/-- F_p = 1 + 36/(p-1): the absolute mass of one free leg. -/
def Fmass (p : ℕ) : ℝ := 1 + 36 / ((p : ℝ) - 1)

theorem free_sum {x w : ℕ} {i : Owner} (p : Index x w) :
    (∑ a : Key i, free p.val a) = Fmass p.val := by
  rw [Fintype.sum_option]
  have h1 : free p.val (none : Key i) = 1 := by simp [free, pos, Local.positions]
  have h2 : ∀ k : Others i, free p.val (some k : Key i) = 1 / ((p.val : ℝ) - 1) := by
    intro k
    simp [free, pos, Local.positions]
  rw [h1]
  simp_rw [h2, sum_const, card_univ, card_others, nsmul_eq_mul]
  rw [Fmass]
  ring

theorem Fmass_le {p : ℕ} (hp : 1 < (p : ℝ)) : Fmass p ≤ Local.localScale p ^ 36 := by
  have h := one_add_mul_le_pow
    (show (-2 : ℝ) ≤ 1 / ((p : ℝ) - 1) by
      exact (by norm_num : (-2 : ℝ) ≤ 0).trans (by positivity)) 36
  rw [Fmass, Local.localScale]
  convert h using 1
  ring

theorem abs_weight_free {p : ℕ} {i : Owner} (hp : 1 < (p : ℝ)) (a : Key i) :
    |weight p a false| = free p a := by
  have h : weight p a false = free p a := by simp [weight]
  rw [h, abs_of_nonneg]
  unfold free
  have h0 : 0 < (p : ℝ) - 1 := by linarith
  positivity

theorem abs_weight_hit {p : ℕ} {i : Owner} (hp : 1 < (p : ℝ)) (k : Others i) :
    |weight p (some k) true| = Local.localScale p := by
  have h0 : 0 < (p : ℝ) - 1 := by linarith
  have h1 : weight p (some k) true = -(p : ℝ) / (p - 1 : ℝ) := by simp [weight]
  have hneg : -(p : ℝ) / (p - 1 : ℝ) = -((p : ℝ) / (p - 1 : ℝ)) := by ring
  rw [h1, hneg, abs_neg, abs_of_pos (by positivity), Local.localScale]
  field_simp
  ring

/-- The per-prime local double sum with the assignment indicator. -/
def localSum (p : ℕ) (i : Owner) (k : Others i) (t : Bool × Bool) : ℝ :=
  ∑ a : Key i, ∑ b : Key i,
    (if ((t.1 = true → a = some k) ∧ (t.2 = true → b = some k)) then (1 : ℝ) else 0) *
      |weight p a t.1| * |weight p b t.2|

theorem localSum_none {x w : ℕ} {i : Owner} (p : Index x w) (k : Others i)
    (hp : 1 < (p.val : ℝ)) :
    localSum p.val i k (false, false) = (Fmass p.val) ^ 2 := by
  have hcond : ∀ a b : Key i,
      (if ((false = true → a = some k) ∧ (false = true → b = some k)) then (1 : ℝ) else 0) = 1 := by
    intro a b
    simp
  have h : localSum p.val i k (false, false) =
      ∑ a : Key i, ∑ b : Key i, free p.val a * free p.val b := by
    unfold localSum
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hcond a b, one_mul, abs_weight_free hp a, abs_weight_free hp b]
  rw [h, ← sum_mul_sum, free_sum]
  ring

theorem localSum_left {x w : ℕ} {i : Owner} (p : Index x w) (k : Others i)
    (hp : 1 < (p.val : ℝ)) :
    localSum p.val i k (true, false) = Local.localScale p.val * Fmass p.val := by
  have hcond : ∀ a b : Key i,
      (if ((true = true → a = some k) ∧ (false = true → b = some k)) then (1 : ℝ) else 0) =
        if a = some k then 1 else 0 := by
    intro a b
    simp
  have h : localSum p.val i k (true, false) =
      (∑ a : Key i, if a = some k then |weight p.val a true| else 0) *
        (∑ b : Key i, free p.val b) := by
    unfold localSum
    rw [sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hcond a b, abs_weight_free hp b]
    split_ifs <;> ring
  rw [h, free_sum]
  have hsingle : (∑ a : Key i, if a = some k then |weight p.val a true| else 0) =
      Local.localScale p.val := by
    rw [sum_eq_single (some k)]
    · rw [ite_eq_left rfl, abs_weight_hit hp k]
    · intro a _ ha
      rw [ite_eq_right ha]
    · simp
  rw [hsingle]

theorem localSum_right {x w : ℕ} {i : Owner} (p : Index x w) (k : Others i)
    (hp : 1 < (p.val : ℝ)) :
    localSum p.val i k (false, true) = Fmass p.val * Local.localScale p.val := by
  have hcond : ∀ a b : Key i,
      (if ((false = true → a = some k) ∧ (true = true → b = some k)) then (1 : ℝ) else 0) =
        if b = some k then 1 else 0 := by
    intro a b
    simp
  have h : localSum p.val i k (false, true) =
      (∑ a : Key i, free p.val a) *
        (∑ b : Key i, if b = some k then |weight p.val b true| else 0) := by
    unfold localSum
    rw [sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hcond a b, abs_weight_free hp a]
    split_ifs <;> ring
  rw [h, free_sum]
  have hsingle : (∑ b : Key i, if b = some k then |weight p.val b true| else 0) =
      Local.localScale p.val := by
    rw [sum_eq_single (some k)]
    · rw [ite_eq_left rfl, abs_weight_hit hp k]
    · intro b _ hb
      rw [ite_eq_right hb]
    · simp
  rw [hsingle]

theorem localSum_both {x w : ℕ} {i : Owner} (p : Index x w) (k : Others i)
    (hp : 1 < (p.val : ℝ)) :
    localSum p.val i k (true, true) = (Local.localScale p.val) ^ 2 := by
  have hcond : ∀ a b : Key i,
      (if ((true = true → a = some k) ∧ (true = true → b = some k)) then (1 : ℝ) else 0) =
        if a = some k ∧ b = some k then 1 else 0 := by
    intro a b
    simp
  have h : localSum p.val i k (true, true) =
      |weight p.val (some k) true| * |weight p.val (some k) true| := by
    unfold localSum
    rw [sum_eq_single (some k)]
    · rw [sum_eq_single (some k)]
      · rw [hcond (some k) (some k), ite_eq_left ⟨rfl, rfl⟩, one_mul]
      · intro b _ hb
        have hnc : ¬ (some k = some k ∧ b = some k) := fun hc => hb hc.2
        rw [hcond (some k) b, ite_eq_right hnc]
        ring
      · simp
    · intro a _ ha
      refine sum_eq_zero fun b _ => ?_
      have hnc : ¬ (a = some k ∧ b = some k) := fun hc => ha hc.1
      rw [hcond a b, ite_eq_right hnc]
      ring
    · simp
  rw [h, abs_weight_hit hp k]
  ring

/-- The retained pairs are enlarged to independent per-prime choices. -/
theorem tensor_bound {x w : ℕ} {i : Owner} (g : ∀ _ : Index x w, Key i → Key i → ℝ)
    (hg : ∀ p a b, 0 ≤ g p a b) :
    (∑ u : Item i x w, ∑ v : Item i x w, ∏ p : Index x w, g p (key u p) (key v p)) ≤
      ∏ p : Index x w, ∑ a : Key i, ∑ b : Key i, g p a b := by
  have hi := key_injective i x w
  have h1 : (∑ u : Item i x w, ∑ v : Item i x w, ∏ p : Index x w, g p (key u p) (key v p)) ≤
      ∑ a : Word x w i, ∑ b : Word x w i, ∏ p : Index x w, g p (a p) (b p) := by
    refine sum_le_sum_of_injOn key hi.injOn (subset_univ _) (fun u _ => ?_) (fun a _ _ => ?_)
    · refine sum_le_sum_of_injOn key hi.injOn (subset_univ _) (fun _ _ => le_rfl)
        (fun _ _ _ => prod_nonneg fun p _ => hg p _ _)
    · exact sum_nonneg fun _ _ => prod_nonneg fun p _ => hg p _ _
  refine h1.trans_eq ?_
  have h2 : (∑ a : Word x w i, ∑ b : Word x w i, ∏ p : Index x w, g p (a p) (b p)) =
      ∑ a : Word x w i, ∏ p : Index x w, ∑ b : Key i, g p (a p) b := by
    refine sum_congr rfl fun a _ => ?_
    exact (Fintype.prod_sum (fun (p : Index x w) (b : Key i) => g p (a p) b)).symm
  rw [h2]
  exact (Fintype.prod_sum (fun (p : Index x w) (a : Key i) => ∑ b : Key i, g p a b)).symm

/-- The sum over hit tables with a fixed support is a product of per-prime
sums. -/
theorem sum_support_prod {x w : ℕ} (S : Finset (Index x w))
    (f : ∀ _ : Index x w, Bool × Bool → ℝ) :
    (∑ e : Hits x w, if support e = S then ∏ p : Index x w, f p (e p) else 0) =
      (∏ p ∈ univ \ S, f p (false, false)) *
        (∏ p ∈ S, (f p (true, false) + f p (false, true) + f p (true, true))) := by
  have hind : ∀ e : Hits x w,
      (if support e = S then ∏ p : Index x w, f p (e p) else 0) =
        ∏ p : Index x w, (if (e p = (false, false) ↔ p ∉ S) then f p (e p) else 0) := by
    intro e
    by_cases h : support e = S
    · rw [ite_eq_left h]
      have hall : ∀ p : Index x w, (e p = (false, false) ↔ p ∉ S) := by
        intro p
        have hp : p ∈ support e ↔ p ∈ S := by rw [h]
        rw [mem_support] at hp
        constructor
        · intro he
          by_contra hS
          exact hp.mpr hS he
        · intro hS
          by_contra he
          exact hS (hp.mp he)
      exact (prod_congr rfl fun p _ => ite_eq_left (hall p)).symm
    · rw [ite_eq_right h]
      have hex : ∃ p : Index x w, ¬ (e p = (false, false) ↔ p ∉ S) := by
        by_contra hall
        have hall' : ∀ p : Index x w, (e p = (false, false) ↔ p ∉ S) := by
          intro p
          by_contra hnp
          exact hall ⟨p, hnp⟩
        apply h
        ext p
        rw [mem_support]
        have hp := hall' p
        constructor
        · intro hne
          by_contra hS
          exact hne (hp.mpr hS)
        · intro hS
          by_contra hne
          exact (hp.mp hne) hS
      obtain ⟨p, hp⟩ := hex
      exact (prod_eq_zero (mem_univ p) (ite_eq_right hp)).symm
  simp_rw [hind]
  rw [(Fintype.prod_sum (fun (p : Index x w) (t : Bool × Bool) =>
    if (t = (false, false) ↔ p ∉ S) then f p t else 0)).symm]
  have hloc : ∀ p : Index x w,
      (∑ t : Bool × Bool, if (t = (false, false) ↔ p ∉ S) then f p t else 0) =
        if p ∈ S then f p (true, false) + f p (false, true) + f p (true, true)
        else f p (false, false) := by
    intro p
    by_cases hp : p ∈ S
    · rw [ite_eq_left hp]
      have hsum : (∑ t : Bool × Bool, if (t = (false, false) ↔ p ∉ S) then f p t else 0) =
          ∑ t : Bool × Bool, if t = (false, false) then (0 : ℝ) else f p t := by
        refine sum_congr rfl fun t _ => ?_
        by_cases ht : t = (false, false)
        · rw [ht]
          have hc1 : ¬ ((false, false) = (false, false) ↔ p ∉ S) := fun h => (h.mp rfl) hp
          exact (ite_eq_right hc1).trans (ite_eq_left rfl).symm
        · have hc1 : (t = (false, false) ↔ p ∉ S) := ⟨fun h => absurd h ht, fun h => absurd hp h⟩
          exact (ite_eq_left hc1).trans (ite_eq_right ht).symm
      have hsum2 : (∑ t : Bool × Bool, if t = (false, false) then (0 : ℝ) else f p t) =
          f p (true, false) + f p (false, true) + f p (true, true) := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [Fintype.sum_bool]
        simp
        ring
      rw [hsum, hsum2]
    · rw [ite_eq_right hp]
      have hsum : (∑ t : Bool × Bool, if (t = (false, false) ↔ p ∉ S) then f p t else 0) =
          ∑ t : Bool × Bool, if t = (false, false) then f p t else 0 := by
        refine sum_congr rfl fun t _ => ?_
        simp [hp]
      have hsum2 : (∑ t : Bool × Bool, if t = (false, false) then f p t else 0) =
          f p (false, false) := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [Fintype.sum_bool]
        simp
      rw [hsum, hsum2]
  have hprod : (∏ p : Index x w,
      (∑ t : Bool × Bool, if (t = (false, false) ↔ p ∉ S) then f p t else 0)) =
      ∏ p : Index x w,
        if p ∈ S then f p (true, false) + f p (false, true) + f p (true, true)
        else f p (false, false) :=
    prod_congr rfl fun p _ => hloc p
  rw [hprod]
  rw [← prod_sdiff (subset_univ S)]
  refine congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) ?_ ?_
  · refine prod_congr rfl fun p hp => ite_eq_right (mem_sdiff.mp hp).2
  · refine prod_congr rfl fun p hp => ite_eq_left hp

#print axioms free_sum
#print axioms Fmass_le
#print axioms abs_weight_hit
#print axioms localSum_none
#print axioms localSum_left
#print axioms localSum_right
#print axioms localSum_both
#print axioms tensor_bound
#print axioms sum_support_prod

end
end PrimeGap37.ExtF
