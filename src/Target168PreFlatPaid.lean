import Target168PreFlatBlock
import Target168PreFlatNested
/-! Close the flat contribution on the original sample keys. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

variable {ι : Type*} {I : Finset ι} {σ : ι → Sample g e} {J : Roots}
  {ρ : ∀ i, UnitAt (modulus (σ i))} {V U C0 W K B M T : ℝ} {D : ℕ}

theorem flat_paid (d : Shell I σ ρ J V U C0 W D) (m : Fin N → ℕ)
    (hmi : Function.Injective m) (hi : ∀ n ∈ univ.image m, 0 < n ∧ (n:ℝ) ≤ 2*M)
    (hg : 0 < g) (he : 0 < e) (hv : 0 < V) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W)
    (hm : 0 < M) (hk0 : 0 ≤ K) (ht : 0 ≤ T) (hb : 0 ≤ B) (hW : WeilTwo) (hF : FKM B)
    (hp : ∀ i ∈ I, (((σ i).u.val*(σ i).c₀.natAbs).divisors.card:ℝ) ≤ T)
    (hγ : ∀ l ∈ taken I σ, ((PreHit.gamma (σ l.1) (σ l.2)).divisors.card:ℝ) ≤ T)
    (hK : ∀ l ∈ taken I σ, price B (σ l.1) (σ l.2) ≤ K) :
    PreHit.part I σ (fun i => X m (σ i) (ρ i)) true C0 (U/W) V U ≤
      20480*K*T^3 * PreRows.flat M C0 U (U/W) := by
  have heq : PreHit.part I σ (fun i => X m (σ i) (ρ i)) true C0 (U/W) V U =
      (∑ k ∈ taken I σ, val σ m ρ k)/(V*U^2*C0^2*(U/W)^2) := by
    simp only [PreHit.part,taken,val,ite_true,sum_sigma]
  let R := 640*K*T^2*(U/W)*U*(M+M^2*Real.sqrt (C0/U))
  have hR : 0 ≤ R := by unfold R; positivity
  have hr := nested I σ (val σ m ρ) hg he hv hu hc ht hR d.win hp
    (fun l hl => block_sum d m hmi hi hg he hu hc hw hm hk0 hb hW hF l hl
      (hγ l hl) (hK l hl))
  rw [heq]
  exact (div_le_div_of_nonneg_right hr (by positivity :
    0 ≤ V*U^2*C0^2*(U/W)^2)).trans_eq (flat_normal V U C0 (U/W) M K T hv hu hc (div_pos hu hw))
#print axioms flat_paid

end PrimeGap37.PreFlat
end

