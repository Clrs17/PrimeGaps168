import Target168PreSCross
import Target168PreCrossPaid

/-! The first-crossing contribution only. Pay the complete high part
of PreX.crossing_part using exactly its original keys and level image. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open Helmert GateAuditFrozen RoughChoice PreUX ExtY PreX
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
variable {T : Test} {j k : ℕ}

theorem crossing_both (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j k) (i : Owner) (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (ω : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) ω a →
    PreX.crossingCost T i x (resolution e x) a (PreX.moduli i j k x) ≤
        C*x/(Real.log x)^39 := by
  obtain ⟨L,hL,hlow⟩ := PreX.crossing_low hl i e
  obtain ⟨U,hU,hhigh⟩ := crossing_high hDK hl i e
  refine ⟨L+U,by positivity,?_⟩
  filter_upwards [hlow,hhigh] with x hlo hhi
  intro ω a ha
  rw [PreX.split_crossing,add_mul,add_div]
  exact add_le_add (hlo ω a ha) (hhi ω a ha)

#print axioms PreX.crossing_low
#print axioms PreX.split_crossing
#print axioms crossing_both

theorem only_others (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j k) (i : Owner) (b e : ℕ) (K : ℝ)
    (hk : 0 < K) (he : degree 4 b 39 ≤ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ProgressionMoment x 4 b K →
    ∀ (ω : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) ω a →
    weighted T j k (root x) ω ≤ C*x/(Real.log x)^39 +
      ∑ q ∈ moduli i j k x, weight q * |discrepancy (interval i x) (others T x) q a| := by
  obtain ⟨L,hL,h⟩ := crossing_part hl i b e K hk he
  obtain ⟨U,hU,hhigh⟩ := crossing_high hDK hl i e
  refine ⟨L+U,by positivity,?_⟩
  filter_upwards [h,hhigh] with x hpart hhi
  intro hm ω a ha
  rw [add_mul,add_div]
  exact (hpart hm ω a ha).trans (add_le_add (add_le_add le_rfl (hhi ω a ha)) le_rfl)

#print axioms PreX.crossing_part
#print axioms only_others
end PrimeGap37.PreS
end
