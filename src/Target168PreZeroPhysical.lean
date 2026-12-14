import Target168PreWAbs
import Target168PreCenterPower
/-! Rows §1, SY 10:1014–1022. Actual c=0 specialization of the second
Poisson product with coherent label aP/b³. Unit conditions are imposed
before taking absolute values. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter
open RoughInitial ExtW6 PreW
set_option maxHeartbeats 1800000

def ok (j b t m q : ℕ) := j.Coprime q ∧ b.Coprime q ∧ t.Coprime q ∧ m.Coprime q

def rootAt (j b t m q : ℕ) (h : ok j b t m q) : Root q :=
  ZMod.unitOfCoprime j h.1 / (ZMod.unitOfCoprime b h.2.1 ^ 3 *
    ZMod.unitOfCoprime m h.2.2.2 * ZMod.unitOfCoprime t h.2.2.1 ^ 3)

theorem at_mul (j b t m q : ℕ) (h : ok j b t m q) :
    (rootAt j b t m q h : ZMod q) * (m*t^3) =
      ((ZMod.unitOfCoprime j h.1 / ZMod.unitOfCoprime b h.2.1 ^ 3 : Root q) : ZMod q) := by
  let y := ZMod.unitOfCoprime m h.2.2.2 * ZMod.unitOfCoprime t h.2.2.1 ^ 3
  have hy : (y : ZMod q) = m*t^3 := by simp [y,ZMod.coe_unitOfCoprime]
  rw [← hy,← Units.val_mul]
  apply congrArg Units.val
  unfold rootAt y
  rw [mul_assoc,← div_div,div_mul_cancel]

structure InZero (j b u v w m n : ℕ) : Prop where
  sqU : Squarefree u
  sqV : Squarefree v
  sqW : Squarefree w
  first : ok j b w m u
  second : ok j b w n v
  left : ok j b u m w
  right : ok j b v n w

def kernel0 (j b u v w m n : ℕ) : ℂ :=
  if h : InZero j b u v w m n then
    letI : NeZero u := ⟨h.sqU.ne_zero⟩
    letI : NeZero v := ⟨h.sqV.ne_zero⟩
    letI : NeZero w := ⟨h.sqW.ne_zero⟩
    transform3 ZMod.stdAddChar (rootAt j b w m u h.first) 0 *
      star (transform3 ZMod.stdAddChar (rootAt j b w n v h.second) 0) *
      corr ZMod.stdAddChar (rootAt j b u m w h.left) (rootAt j b v n w h.right)
  else 0

theorem kernel0_bound (j b u v w m n : ℕ) :
    ‖kernel0 j b u v w m n‖ ≤
      1/(u:ℝ)*(1/v)*((4:ℝ)^w.primeFactors.card * Nat.gcd w (D u v m n)) := by
  unfold kernel0
  split
  next h =>
    let _ : NeZero u := ⟨h.sqU.ne_zero⟩
    let _ : NeZero v := ⟨h.sqV.ne_zero⟩
    let _ : NeZero w := ⟨h.sqW.ne_zero⟩
    exact zero_product h.sqW h.sqU h.sqV ZMod.stdAddChar ZMod.stdAddChar ZMod.stdAddChar
      ZMod.injective_stdAddChar ZMod.injective_stdAddChar ZMod.injective_stdAddChar
      (rootAt j b u m w h.left) (rootAt j b v n w h.right)
      (rootAt j b w m u h.first) (rootAt j b w n v h.second) m n
      ((at_mul j b u m w h.left).trans (at_mul j b v n w h.right).symm)
      (h.right.2.2.2.mul_left (h.right.2.2.1.pow_left _))
  rw [norm_zero]
  positivity
#print axioms at_mul
#print axioms kernel0_bound

end PrimeGap37.PreCenter
end
