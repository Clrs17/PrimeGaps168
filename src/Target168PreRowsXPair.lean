import Target168PreRowsX
import Target168PreRowsSix
import Target168PreSectors
/-! Exact original coefficient after PreHit.common_ideal, rows §2.
The mask at f f' acts on the short interval before completion. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
open PreRows
variable {N : ℕ}
set_option maxHeartbeats 2000000

def interval (m : Fin N → ℕ) := univ.image m

theorem bare_dot (m : Fin N → ℕ) (hm : Function.Injective m)
    (F G : ℕ) (n : ℕ+ × ℕ+) (ρ : Both n) :
    dotProduct (star (bare m F n.1 ρ.1)) (bare m G n.2 ρ.2) =
    star (scalar F)*scalar G * star (innerPair (labels (interval m) F G) n ρ) := by
  rw [dotProduct,innerPair,labels,interval,sum_filter,sum_image hm.injOn,
    star_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [bare,Pi.star_apply,Nat.coprime_mul_iff_right]
  split_ifs <;> first | tauto | (simp; ring) | simp

theorem bare_pair (m : Fin N → ℕ) (hm : Function.Injective m)
    (F G : ℕ) (n : ℕ+ × ℕ+) (ρ : Both n) :
    PreHit.pair (bare m F n.1 ρ.1) (bare m G n.2 ρ.2) =
    ‖innerPair (labels (interval m) F G) n ρ‖^2 / ((F:ℝ)*G)^3 := by
  rw [PreHit.pair,bare_dot m hm F G n ρ,norm_mul,norm_mul,norm_star,norm_star,
    mul_pow,mul_pow,scalar_norm,scalar_norm,mul_pow]
  ring

end PrimeGap37.PreRegular
end
