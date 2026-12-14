import Target168PreUXDivisors

/-! target168_rough_inverse.md §3, single rows 1..17.
Remove the prime-only branch in the first two actual net columns. The
middle subtraction is still in place. No quotient primality is assumed. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open RoughLabel (a lam small inversion mark)
open ExtQ
variable {k x m : ℕ}

def qInv (k x d : ℕ) : ℝ :=
  if Squarefree d ∧ rough k x d ∧ small k x d.primeFactors then inversion k x d.primeFactors else 0

def qMark (k x d : ℕ) : ℝ :=
  if Squarefree d ∧ rough k x d ∧ ¬small k x d.primeFactors then mark k x d.primeFactors else 0

theorem q_divisors (hs : Squarefree m) :
    conv (qInv k x) (phi k x) m + conv (qMark k x) (phi k x) m =
      if rough k x m then inversionColumn k x m.primeFactors + markColumn k x m.primeFactors
      else 0 := by
  by_cases hr : rough k x m
  · rw [ite_eq_left hr,conv_subsets hs,conv_subsets hs,inversionColumn,markColumn,
      ←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun D hD => ?_
    have h := mem_powerset.mp hD
    have hd := factorProduct_dvd hs h
    have hs' := sq_div hs hd
    have hr' : rough k x (factorProduct D) :=
      fun _ hp => hr _ (Nat.primeFactors_mono hd hs.ne_zero hp)
    simp only [qInv,qMark,hs',hr',true_and,factorProduct_primeFactors h,
      phi_cofactor hs h hr,mul_one]
    by_cases ht : small k x D <;> simp [ht]
  rw [ite_eq_right hr,←conv_add,conv_subsets hs]
  refine sum_eq_zero fun D hD => ?_
  have h := mem_powerset.mp hD
  by_cases hd : rough k x (factorProduct D)
  · have hn : ¬rough k x (cofactor m D) := by
      intro hv
      apply hr
      intro p hp
      by_cases hh : p ∈ D
      · exact hd p (by rw [factorProduct_primeFactors h]; exact hh)
      exact hv p (by rw [cofactor_primeFactors hs h]; exact mem_sdiff.mpr ⟨hp,hh⟩)
    unfold rough at hn
    rw [phi,ite_eq_right hn,mul_zero]
  simp [qInv,qMark,hd]

theorem prime_q_rough (hk : k < 18) (hx : 32768 ≤ x)
    (h₁ : x ≤ m) (hm : m.Prime) : rough k x m := by
  have hxr : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  intro p hp
  rw [Nat.Prime.primeFactors hm, mem_singleton] at hp
  subst p
  have hwt : 1 ≤ wt x m := by
    rw [wt, le_div_iff₀ (Real.log_pos hxr)]
    simpa using Real.log_le_log (by positivity : (0 : ℝ) < x)
      (show (x : ℝ) ≤ m by exact_mod_cast h₁)
  unfold lam
  linarith [(a_bounds hk).1]

def qMain (k x m : ℕ) : ℝ :=
  conv (qInv k x) (phi k x) m + conv (qMark k x) (phi k x) m

theorem q_columns (hk₁ : 1 ≤ k) (hk : k < 18) (hx : 32768 ≤ x)
    (h₁ : x ≤ m) (h₂ : (m:ℝ) ≤ 2*x) (hs : Squarefree m) :
    inversionNet k x m + markNet k x m =
      qMain k x m - middleAverage k x m * qMain k x m := by
  rw [qMain,q_divisors hs,middleAverage_eq]
  by_cases hp : m.Prime
  · have hr := prime_q_rough hk hx h₁ hp
    have hfull := full_prime hk₁ hk hx hp h₁
    have ht : RoughLabel.three k x m.primeFactors = 0 := by
      apply three_eq_zero_of_card_lt_three
      rw [Nat.Prime.primeFactors hp,card_singleton]
      omega
    rw [full_split,ht,add_zero] at hfull
    rw [inversionNet,markNet,ite_eq_left hp,ite_eq_left hp,ite_eq_left hr,hfull,
      middleFactor,ite_eq_right (prime_no_middle hk₁ hk hx h₁ h₂ hp)]
    ring
  by_cases hr : rough k x m
  · simp only [inversionNet,markNet,ite_eq_right hp,ite_eq_left (And.intro hs hr),
      ite_eq_left hr,inversionRemainder,markRemainder]
    ring
  simp [inversionNet,markNet,hp,hr]

#print axioms q_divisors
#print axioms prime_q_rough
#print axioms q_columns
end PrimeGap37.PreUX
