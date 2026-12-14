import Target168PreSMomentBridge
import Target168PreSMiddleTotal
import Target168PreUXTriComplete
import Target168ExtYCoherent
/-! Original 37-dimensional analytic interface only (last_solution §5).
Both contributions use the same divisor moment from the 186 projection.
The colour is chosen after both uniform thresholds. No numerical input
or theorem about prime gaps is imported from the downstream assembly. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreUX PreDiv PreSecond
open Helmert GateAuditFrozen RoughChoice
set_option maxHeartbeats 1500000

theorem uniform39 (hDK : ExtR5.DeligneKatzRankFour 19)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ)
    (hcrt : ∀ (t : Triple) (a : ℕ), PreSecond.CRT t a)
    (hp : ∀ᶠ x : ℕ in atTop, sy_physical x) (hd : ∀ᶠ x : ℕ in atTop, sy_divisor x)
    (T : Test) (i : Owner) (j k : ℕ) (hl : ExtY.Legal T j k) :
    ExtY.Uniform39 T i j k := by
  obtain ⟨b,B,hB,hm⟩ := PreS.progression_moment 12
  obtain ⟨C,hC,h₁⟩ := PreS.only_tri_twelve hDK hl i b B hB
  obtain ⟨D,hD,h₂⟩ := all_triangles_source hDK hl i b B hB hK hw hf hρ hp hd
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hm,h₁,h₂] with x hx h₁ h₂
  intro ω
  obtain ⟨a,ha⟩ := ExtY.exists_projects (root x) ω
  have htri := h₂ hx ω a ha (fun _ t _ => hcrt t a)
  refine (h₁ hx ω a ha).trans ((add_le_add le_rfl htri).trans_eq ?_)
  rw [add_mul,add_div]

theorem y_input (hDK : ExtR5.DeligneKatzRankFour 19)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ)
    (hcrt : ∀ (t : Triple) (a : ℕ), PreSecond.CRT t a)
    (hp : ∀ᶠ x : ℕ in atTop, sy_physical x) (hd : ∀ᶠ x : ℕ in atTop, sy_divisor x) :
    ExtY.YInput :=
  uniform39 hDK hK hw hf hρ hcrt hp hd

#print axioms uniform39
#print axioms y_input
end PrimeGap37.PreX
end
