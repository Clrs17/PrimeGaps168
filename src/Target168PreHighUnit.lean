import Target168PreRowsWPhysical
import Target168PreHighFrame
/-! Coherent effective unit aP/b³ for every surviving prime. The same
function is used before selecting either leg, any c or any short label. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}

open PreShared
def effective (a : ℕ) (t : Triple) : Coherent :=
  fun p => atUnit p (a*P t) / (atUnit p (b t))^3

theorem effective_units {v r p a : ℕ} (hs : Squarefree (b t*v*r))
    (ha : Nat.Coprime a (b t*v*r)) (hp : Nat.Prime p) (hd : p ∣ v*r) :
    (a*P t).Coprime p ∧ (b t).Coprime p := by
  rw [mul_assoc] at ha hs
  have hb := (Nat.coprime_of_squarefree_mul hs).coprime_dvd_right hd
  have ha' := ha.coprime_dvd_right (dvd_mul_of_dvd_right hd _)
  have hu : p.Coprime (P t) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have h' : p ∈ (P t).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h,(P_pos _).ne'⟩
    exact hp.coprime_iff_not_dvd.mp hb.symm (dvd_prod_of_mem (fun n : ℕ => n) h')
  exact ⟨ha'.mul_left hu.symm,hb⟩

theorem effective_value {v r p a : ℕ} (hs : Squarefree (b t*v*r))
    (ha : Nat.Coprime a (b t*v*r)) (hp : Nat.Prime p) (hd : p ∣ v*r) :
    (effective a t p).val * (b t:ZMod p)^3 = (a*P t:ℕ) := by
  obtain ⟨hu,hb⟩ := effective_units hs ha hp hd
  have he : effective a t p * (atUnit p (b t))^3 = atUnit p (a*P t) :=
    div_mul_cancel _ _
  simpa only [Units.val_mul,Units.val_pow_eq_pow_val,at_val hu,at_val hb] using
    congrArg Units.val he

#print axioms effective_units
#print axioms effective_value

end PrimeGap37.PreDiv
end

