import Target168PreUXCost
import Mathlib.NumberTheory.ArithmeticFunction.Defs
/-! Reordering the signed factors in the direct and backfill cells.
The value of either input at 0 never occurs in a divisor sum. -/
open Finset
noncomputable section
namespace PrimeGap37.PreUX

def asArithmetic (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩

theorem conv_arithmetic (f g : ℕ → ℝ) (n : ℕ) :
    conv f g n = (asArithmetic f * asArithmetic g) n := by
  rw [conv,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => asArithmetic f i * asArithmetic g j)]
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  have hd' := Nat.mem_divisors.mp hd
  have hq := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd'.2) hd'.1) hp
  simp [asArithmetic,hp.ne',hq.ne']

theorem asArithmetic_conv (f g : ℕ → ℝ) :
    asArithmetic (conv f g) = asArithmetic f * asArithmetic g := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  exact (ite_eq_right hn).trans (conv_arithmetic f g n)

theorem conv_comm (f g : ℕ → ℝ) : conv f g = conv g f := by
  funext n
  rw [conv_arithmetic,conv_arithmetic,mul_comm]

theorem conv_assoc (f g h : ℕ → ℝ) : conv (conv f g) h = conv f (conv g h) := by
  funext n
  rw [conv_arithmetic,conv_arithmetic,asArithmetic_conv,asArithmetic_conv,mul_assoc]

#print axioms conv_arithmetic
#print axioms asArithmetic_conv
#print axioms conv_comm
#print axioms conv_assoc
end PrimeGap37.PreUX
end
