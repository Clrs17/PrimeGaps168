import Target168GateAuditPrice
import Target168RoughGates

/-! Genuine integer parents from target168_rough_tail.md §1. Transfer all
    gates to the set of prime marks of the LCM of two hit divisors and W. -/
namespace PrimeGap37.RoughInteger
open Finset
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (Axis Roots Others Ret ownerRoot product retProduct restore)
open GateAuditOrdinary (physical eraseValue y)
open RoughWitness (trial)
open RoughCompare (passes threshold)
open MissingMacro (Root mass)
open MissingMacro.RoughGates (big smallOK usable q)
noncomputable section
variable {x W u v : ℕ} {i : Owner}

def marks (x u : ℕ) : Root := u.primeFactors.image (physical x)

theorem mono_marks (x : ℕ) (hd : u ∣ v) (hv : v ≠ 0) :
    marks x u ⊆ marks x v := image_mono (physical x) (Nat.primeFactors_mono hd hv)

theorem marked_sum (hx : 1 < x) (u : ℕ) (F : ℝ → ℝ) :
    (∑ z ∈ marks x u, F z) = ∑ p ∈ u.primeFactors, F (physical x p) := by
  unfold marks
  apply sum_image
  intro p hp r hr he
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hp' : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hr' : (0:ℝ) < r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos
  have hq := (div_left_inj' (Real.log_pos hx').ne').mp he
  have eq : (p:ℝ)=r := by
    have hb := congrArg Real.exp hq
    rwa [Real.exp_log hp', Real.exp_log hr'] at hb
  exact_mod_cast eq

theorem big_eq (hx : 1 < x) (u : ℕ) (a : ℝ) :
    big (marks x u) a = ∑ p ∈ u.primeFactors, if a < physical x p then physical x p else 0 := by
  unfold big mass
  rw [sum_filter]
  exact marked_sum hx u (fun z => if a < z then z else 0)

theorem parent (hx : 1 < x) (r : Roots x) (hr : GateAuditOrdinary.mother trial W r ≠ 0) :
    MissingMacro.RoughGates.mother (marks x (product r)) := by
  obtain ⟨cap,ha,hb,hc,hd⟩ := RoughWitness.selected hr
  unfold MissingMacro.RoughGates.mother
  rw [big_eq hx,big_eq hx,big_eq hx,big_eq hx]
  refine ⟨?_,ha,hb,hc,hd⟩
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  exact cap p hp

theorem erased_parent (hx : 1 < x) (s : Ret i x) (h : eraseValue trial W i s ≠ 0) :
    Squarefree (retProduct s) ∧ MissingMacro.RoughGates.mother (marks x (retProduct s)) := by
  have h' : ∃ d : Axis x, GateAuditOrdinary.mother trial W (restore i d s) ≠ 0 := by
    by_contra! he
    exact h (by simp [eraseValue,he])
  obtain ⟨d,hd⟩ := h'
  have hs := (GateAuditOrdinary.legal_of_nonzero hd).1.1
  have hdv : retProduct s ∣ product (restore i d s) := by
    rw [Harmonic.restore_product]
    exact dvd_mul_left _ _
  exact ⟨hs.squarefree_of_dvd hdv,
    MissingMacro.RoughGates.erasure (parent hx _ hd) (mono_marks x hdv hs.ne_zero)⟩

theorem factor_sum {ι : Type*} (t : Finset ι) (a : ι → ℕ) (f : ℕ → ℝ)
    (hs : Squarefree (∏ k ∈ t, a k)) :
    (∑ p ∈ (∏ k ∈ t, a k).primeFactors, f p) =
      ∑ k ∈ t, ∑ p ∈ (a k).primeFactors, f p := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,Nat.squarefree_mul_iff] at hs
    rw [prod_insert hi,hs.1.primeFactors_mul,sum_union hs.1.disjoint_primeFactors,
      sum_insert hi,ih hs.2.2]

theorem mass_eq (hx : 1 < x) (s : Ret i x) (hs : Squarefree (retProduct s)) :
    mass (marks x (retProduct s)) = y s := by
  rw [mass,marked_sum hx]
  unfold physical
  rw [← sum_div, ← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hs]
  unfold retProduct y physical
  rw [Nat.cast_prod,Real.log_prod, sum_div]
  intro k _
  unfold ownerRoot
  positivity

theorem tiny_ok (hx : 1 < x) (s : Ret i x) (hs : Squarefree (retProduct s)) (hp : passes s) :
    smallOK (marks x (retProduct s)) := by
  intro j hj
  let l : Fin 45 := ⟨j,hj⟩
  have h0 := hp l
  have h1 := factor_sum univ (fun k => ownerRoot (s k))
    (fun p => if physical x p ≤ threshold l then physical x p else 0) hs
  rw [←h1] at h0
  have hq : 1.8 * threshold l = 1.5 * q j := by
    change 1.8 * q (j+1) = _
    rw [MissingMacro.RoughGates.q_succ]
    ring
  rw [hq] at h0
  apply le_trans (add_le_add_right h0 _)
  rw [big_eq hx,mass,marked_sum hx, Harmonic.retProduct, ← sum_add_distrib]
  apply le_of_eq
  refine sum_congr rfl fun p _ => ?_
  change (if q (j+1) < physical x p then physical x p else 0) +
    (if physical x p ≤ q (j+1) then physical x p else 0) = physical x p
  rcases lt_or_ge (q (j+1)) (physical x p) with h | h
  · simp [h,not_le_of_gt h]
  · simp [h,not_lt_of_ge h]

theorem root_ready (hx : 1 < x) (s : Ret i x) (h : eraseValue trial W i s ≠ 0)
    (hp : passes s) : usable (marks x (retProduct s)) ∧
      mass (marks x (retProduct s)) = y s := by
  obtain ⟨hs,hm⟩ := erased_parent hx s h
  exact ⟨⟨hm,tiny_ok hx s hs hp⟩,mass_eq hx s hs⟩

/-- u,v are the products of the hit divisors of the two retained parents.
    Shared primes enter their LCM only once. -/
theorem lcm_marks {a b : ℕ} (x : ℕ) (hu : u ∣ a) (hv : v ∣ b)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    marks x (Nat.lcm u v) ⊆ marks x a ∪ marks x b := by
  have ha' := ne_zero_of_dvd_ne_zero ha hu
  have hb' := ne_zero_of_dvd_ne_zero hb hv
  have h := mono_marks x (Nat.lcm_dvd (dvd_mul_right u v) (dvd_mul_left v u))
    (mul_ne_zero ha' hb')
  unfold marks at *
  rw [Nat.primeFactors_mul ha' hb', image_union] at h
  exact h.trans (union_subset_union (image_mono (physical x) (Nat.primeFactors_mono hu ha))
    (image_mono (physical x) (Nat.primeFactors_mono hv hb)))

theorem actual (hx : 1 < x) (hw : W ≠ 0)
    (s r : Ret i x) (hs : eraseValue trial W i s ≠ 0) (hr : eraseValue trial W i r ≠ 0)
    (ps : passes s) (pr : passes r) (hu : u ∣ retProduct s) (hv : v ∣ retProduct r)
    {H : ℝ} (A : ℝ) (hh : 0.52496 ≤ H) (hy : y s + y r ≤ H)
    (hw0 : ∀ w ∈ marks x W, w ≤ 0.000003) :
    MissingMacro.GateAudit.Reserved.Gate (marks x (W * Nat.lcm u v)) H A 0.000003 := by
  obtain ⟨ds,es⟩ := root_ready hx s hs ps
  obtain ⟨dr,er⟩ := root_ready hx r hr pr
  have ha := (erased_parent hx s hs).1.ne_zero
  have hb := (erased_parent hx r hr).1.ne_zero
  have hn := Nat.lcm_ne_zero (ne_zero_of_dvd_ne_zero ha hu) (ne_zero_of_dvd_ne_zero hb hv)
  have he : marks x (W * Nat.lcm u v) = marks x (Nat.lcm u v) ∪ marks x W := by
    unfold marks
    rw [Nat.primeFactors_mul hw hn,image_union,union_comm]
  rw [he]
  exact MissingMacro.RoughGates.actual_gate ds dr hh (by rwa [es,er])
    (lcm_marks x hu hv ha hb) hw0

#print axioms mono_marks
#print axioms marked_sum
#print axioms big_eq
#print axioms parent
#print axioms erased_parent
#print axioms factor_sum
#print axioms mass_eq
#print axioms tiny_ok
#print axioms root_ready
#print axioms lcm_marks
#print axioms actual
end
end PrimeGap37.RoughInteger
