import Target168PreHighCube
/-! Canonical key of the ordered triple, computed before summing over
any q, preserving different prime-power valuations at a shared prime. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

abbrev Triple := ℕ+ × ℕ+ × ℕ+
def triple (M : ExtT.Physical) (h : Fourier) : Triple :=
  (⟨h.b₁ M,h.b₁_pos M⟩,⟨h.b₂ M,h.b₂_pos M⟩,⟨h.b₃ M,h.b₃_pos M⟩)
def P (t : Triple) := t.1.val*t.2.1.val*t.2.2.val
def b (t : Triple) := rad (P t)
def A (t : Triple) := rad t.1.val * rad t.2.1.val * rad t.2.2.val
def hi (t : Triple) := P t / A t
def k (t : Triple) := cubePart (hi t)
def short (t : Triple) := A t * leftover (hi t)
def tag (t : Triple) := (b t,k t)
def firstTwo (t : Triple) := (t.1.val,t.2.1.val)

theorem P_pos (t : Triple) : 0 < P t :=
  Nat.mul_pos (Nat.mul_pos t.1.property t.2.1.property) t.2.2.property

theorem b_pos (t : Triple) : 0 < b t := rad_pos _
theorem A_pos (t : Triple) : 0 < A t := Nat.mul_pos (Nat.mul_pos (rad_pos _) (rad_pos _)) (rad_pos _)
theorem A_dvd (t : Triple) : A t ∣ P t := Nat.mul_dvd_mul
  (Nat.mul_dvd_mul (Nat.prod_primeFactors_dvd _) (Nat.prod_primeFactors_dvd _))
  (Nat.prod_primeFactors_dvd _)

theorem hi_pos (t : Triple) : 0 < hi t :=
  Nat.div_pos (Nat.le_of_dvd (P_pos t) (A_dvd t)) (A_pos t)
theorem k_pos (t : Triple) : 0 < k t := cube_pos (hi_pos t)
theorem k_cube (t : Triple) : k t ^ 3 ≤ hi t :=
  Nat.le_of_dvd (hi_pos t) (cube_dvd (hi_pos t))
theorem hi_le (t : Triple) : hi t ≤ P t := Nat.div_le_self _ _

theorem short_dvd (t : Triple) : short t ∣ b t ^ 5 := by
  have hp := P_pos t
  have ha : A t ∣ b t ^ 3 := by
    rw [pow_succ,sq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (rad_mono (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hp)
      (rad_mono (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hp))
      (rad_mono (dvd_mul_left _ _) hp)
  have hb : rad (hi t) ∣ b t := rad_mono (Nat.div_dvd_of_dvd (A_dvd t)) hp
  rw [show (5:ℕ)=3+2 by decide,pow_add]
  exact Nat.mul_dvd_mul ha ((leftover_dvd (hi_pos t)).trans (pow_dvd_pow_of_dvd hb _))

theorem recover (t : Triple) : short t*k t^3 = P t := by
  rw [short,k,leftover,mul_assoc,Nat.div_mul_cancel (cube_dvd (hi_pos t)),hi,Nat.mul_div_cancel'
    (A_dvd t)]

theorem ext (t u : Triple) (hp : P t = P u) (hf : firstTwo t = firstTwo u) : t = u := by
  have h1 : t.1 = u.1 := Subtype.ext (congrArg Prod.fst hf)
  have h2 : t.2.1 = u.2.1 := Subtype.ext (congrArg Prod.snd hf)
  rw [P,P,h1,h2] at hp
  exact Prod.ext h1 (Prod.ext h2 (Subtype.ext
    (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos u.1.property u.2.1.property) hp)))
#print axioms short_dvd
#print axioms recover
#print axioms ext

end PrimeGap37.PreDiv
end

