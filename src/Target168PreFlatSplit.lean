import Target168PreFlatLeg
import Target168PreFlatCRT
/-! Unique primes are fixed as j varies. Exactly the common primes
enter the line transform, including the two independent f masks. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

open PeriodFront.Window
def fixed (a b : Sample g e) (J : Roots) (r : ℤ) (m : ℕ) : ℂ :=
  front a m * ∏ p ∈ (A a b).primeFactors, entry a J p r m

def vary (a b : Sample g e) (J : Roots) (r : ℤ) (m : ℕ) : PrimeData :=
  fun p k => entry a J p ((r:ZMod p) + A a b*k) m

def run (a b : Sample g e) (J : Roots) (r : ℤ) (k : ℕ) : ℕ → ℂ :=
  stretched a J (r+(A a b:ℤ)*k)

theorem gam_cop (a b : Sample g e) (hs : Squarefree a.u.val) :
    (gamma a b).Coprime (A a b) := by
  apply Nat.coprime_of_squarefree_mul
  rwa [gam_A]

theorem split_entry (a b : Sample g e) (J : Roots) (r : ℤ) (m k : ℕ)
    (hs : Squarefree a.u.val) :
    run a b J r k m = fixed a b J r m *
      ∏ p ∈ (gamma a b).primeFactors, vary a b J r m p k := by
  have hc := gam_cop a b hs
  have hpf : a.u.val.primeFactors = (gamma a b).primeFactors ∪ (A a b).primeFactors :=
    (congrArg Nat.primeFactors (gam_A a b).symm).trans hc.primeFactors_mul
  rw [run,stretched,hpf,prod_union hc.disjoint_primeFactors,fixed,mul_comm (∏ _p ∈
    (gamma a b).primeFactors, _),mul_assoc]
  simp only [vary,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  congr 2
  refine prod_congr rfl fun p h => ?_
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactors h),zero_mul,add_zero]

def squareLocal (x y z w : ℂ) := star x*y*star (star z*w)

def fixedFour (a b : Sample g e) (J : Roots) (r s : ℤ) (m n : ℕ) :=
  squareLocal (fixed a b J r m) (fixed b a J s m) (fixed a b J r n) (fixed b a J s n)

def lineFour (a b : Sample g e) (J : Roots) (r s : ℤ) (m n : ℕ) : PrimeData :=
  fun p k => squareLocal (vary a b J r m p k) (vary b a J s m p k)
    (vary a b J r n p k) (vary b a J s n p k)

theorem square_prod (S : Finset ℕ) (x y z w : ℕ → ℂ) :
    squareLocal (∏ p ∈ S, x p) (∏ p ∈ S, y p) (∏ p ∈ S, z p) (∏ p ∈ S, w p) =
      ∏ p ∈ S, squareLocal (x p) (y p) (z p) (w p) := by
  simp only [squareLocal,Complex.star_def,map_prod,prod_mul_distrib,map_mul]
#print axioms gam_cop
#print axioms split_entry
#print axioms square_prod

end PrimeGap37.PreFlat
end

