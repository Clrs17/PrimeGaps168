import Target168PreUXBackfill
import Target168PreUXCost
/-! target168_rough_inverse §§3–4 and target168_last_solution §1.
Unhit labels are precisely products of the selected small primes.
The three remaining quotients have no coprimality test. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PreUX SwitchStopping
open ExtQ (factorProduct)
set_option maxHeartbeats 1500000
variable {x w d : ℕ} {a l J : ℝ}

def shortSet (x : ℕ) (a l J : ℝ) : Finset ℕ :=
  (((smallPrimes ((x:ℝ)^l)).powerset).image factorProduct).filter
    (fun d => (d:ℝ) < (x:ℝ)^a/J)

def mob (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)
def parts (x : ℕ) (a l J : ℝ) (w : ℕ) := (shortSet x a l J).filter (fun d => d ∣ w)

theorem unhit_divisors (x w : ℕ) (a l J : ℝ) :
    unhit x a l J w = ∑ d ∈ parts x a l J w, mob d := by
  let T := (smallPrimes ((x:ℝ)^l)).powerset
  have prime (D : Finset ℕ) (hD : D ∈ T) (p : ℕ) (hp : p ∈ D) : p.Prime :=
    (mem_smallPrimes.mp ((mem_powerset.mp hD) hp)).1
  have hi : Set.InjOn factorProduct ↑T := by
    intro D hD E hE he
    have h1 : (factorProduct D).primeFactors = D := Nat.primeFactors_prod (prime _ hD)
    have h2 : (factorProduct E).primeFactors = E := Nat.primeFactors_prod (prime _ hE)
    exact h1.symm.trans ((congrArg Nat.primeFactors he).trans h2)
  rw [unhit,freeSum,Int.cast_sum,parts,shortSet,sum_filter,sum_filter,sum_image hi]
  refine sum_congr rfl fun D hD => ?_
  rw [freeTerm_eq_moebius _ _ _ _ (prime _ hD),one_mul,Int.cast_ite,Int.cast_zero]
  unfold mob factorProduct
  split_ifs <;> first | rfl | tauto

theorem short_pos (h : d ∈ shortSet x a l J) : 0 < d := by
  obtain ⟨D,hD,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  exact free_pos hD

theorem parts_le (hw : 0 < w) : ((parts x a l J w).card:ℝ) ≤ tau w := by
  refine Nat.cast_le.mpr (card_le_card fun d hd => ?_)
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hw.ne'⟩

#print axioms unhit_divisors
#print axioms short_pos
#print axioms parts_le
end PrimeGap37.PreThree
end
