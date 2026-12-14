import Target168PreUXMark

/-! target168_rough_inverse.md §3 and target168_last_solution.md §1.
The original ordered colours are integers, not necessarily primes.
No primality filter is imposed after opening an inclusion-exclusion. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open RoughLabel (a lam zeta edge colour three)
open ExtQ (phi cofactor factorProduct)
variable {x m k d u v w : ℕ}

def triple (f : ℕ → ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ u ∈ m.divisors, ∑ v ∈ (m/u).divisors, f u v (m/u/v)

def qColour (k x u v w : ℕ) : ℝ :=
  if 1 < u ∧ 1 < v ∧ 1 < w ∧ wt x u < a k ∧ wt x v < a k ∧ wt x w < a k ∧
    (k ≤ 5 ∨ min (wt x u) (min (wt x v) (wt x w)) < edge k) then
    (if k ≤ 5 then 2 else RoughLabel.coeff k 4)/6 else 0

def qThree (k x : ℕ) := triple fun u v w =>
  phi k x u * phi k x v * phi k x w * qColour k x u v w

theorem triple_product (hu : u ∈ m.divisors) (hv : v ∈ (m/u).divisors) :
    u*v*(m/u/v) = m := by
  rw [mul_assoc,Nat.mul_div_cancel' (Nat.mem_divisors.mp hv).1,
    Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1]

theorem triple_squares (hs : Squarefree m) (hu : u ∈ m.divisors)
    (hv : v ∈ (m/u).divisors) :
    Squarefree u ∧ Squarefree v ∧ Squarefree (m/u/v) := by
  have hd := (Nat.mem_divisors.mp hu).1
  have he := (Nat.mem_divisors.mp hv).1
  have ht := Nat.div_dvd_of_dvd hd
  exact ⟨sq_div hs hd,sq_div hs (dvd_trans he ht),sq_div hs
    (dvd_trans (Nat.div_dvd_of_dvd he) ht)⟩

theorem phi_mul (k x : ℕ) (hu : u ≠ 0) (hv : v ≠ 0) :
    phi k x u * phi k x v = phi k x (u*v) := by
  simp only [phi,Nat.primeFactors_mul hu hv,Finset.forall_mem_union]
  split_ifs <;> simp_all

theorem q_colour_sq (k x : ℕ) (hu : Squarefree u) (hv : Squarefree v) (hw : Squarefree w) :
    qColour k x u v w = colour k x u.primeFactors v.primeFactors w.primeFactors := by
  simp only [qColour,colour,RoughLabel.admissible,RoughLabel.small,Nat.nonempty_primeFactors,
    RoughInner.actual_mass hu,RoughInner.actual_mass hv,RoughInner.actual_mass hw,wt]
  congr 1

theorem triple_subsets (hs : Squarefree m) (f : Finset ℕ → Finset ℕ → Finset ℕ → ℝ) :
    triple (fun u v w => f u.primeFactors v.primeFactors w.primeFactors) m =
    ∑ U ∈ m.primeFactors.powerset, ∑ V ∈ (m.primeFactors \ U).powerset,
      f U V ((m.primeFactors \ U) \ V) := by
  rw [triple,divisor_sum hs]
  refine sum_congr rfl fun U hU => ?_
  have hu := mem_powerset.mp hU
  have he := ExtQ.cofactor_primeFactors hs hu
  have hc := sq_div hs (Nat.div_dvd_of_dvd (ExtQ.factorProduct_dvd hs hu))
  rw [ExtQ.factorProduct_primeFactors hu,←he,divisor_sum hc]
  refine sum_congr rfl fun V hV => ?_
  have hv := mem_powerset.mp hV
  rw [ExtQ.factorProduct_primeFactors hv]
  exact congrArg (f U V) (ExtQ.cofactor_primeFactors hc hv)

theorem q_three (hs : Squarefree m) :
    qThree k x m = phi k x m * three k x m.primeFactors := by
  unfold qThree three
  rw [←triple_subsets hs (colour k x),triple,triple,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨h1,h2,h3⟩ := triple_squares hs hu hv
  rw [q_colour_sq k x h1 h2 h3,phi_mul k x h1.ne_zero h2.ne_zero,
    phi_mul k x (mul_ne_zero h1.ne_zero h2.ne_zero) h3.ne_zero,triple_product hu hv]

theorem q_three_net (hs : Squarefree m) :
    ExtQ.threeNet k x m =
      qThree k x m - ExtQ.middleAverage k x m * qThree k x m := by
  rw [q_three hs,ExtQ.middleAverage_eq,ExtQ.threeNet]
  by_cases hp : m.Prime
  · have hz : three k x m.primeFactors = 0 := ExtQ.three_eq_zero_of_card_lt_three
      (by rw [hp.primeFactors]; simp)
    rw [ite_eq_left hp,hz]; ring
  simp only [ite_eq_right hp,phi,hs,true_and,ExtQ.rough,ExtQ.threeRemainder]
  split <;> simp

theorem q_others (k : ℕ) (hx : 1 < x) (hm : 0 < m) (hu : m ≤ 2*x) (hs : Squarefree m) :
    others (.single (k+1)) x m =
    (∑ p ∈ marks (k+1) x, if p ∣ m then
      stopped (markJ (k+1) x p) ((x:ℝ)^lam (k+1)) ((x:ℝ)^a (k+1)) (m/p) else 0)
      + qThree (k+1) x m -
        ExtQ.middleAverage (k+1) x m * (qMain (k+1) x m + qThree (k+1) x m) := by
  rw [others,ite_eq_left hs,mark_stop (Nat.succ_pos k) hx hm hu,q_three_net hs]
  ring

#print axioms triple_product
#print axioms triple_squares
#print axioms triple_subsets
#print axioms q_three
#print axioms q_three_net
#print axioms q_others
end PrimeGap37.PreUX
