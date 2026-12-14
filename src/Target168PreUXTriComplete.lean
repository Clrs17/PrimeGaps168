import Target168PreUXTriLiterature
import Target168PreHitSettlement
/-! Three-colour discrepancy on the original interval. Exact
weights and all rows, including the three rows with zero source.
The single external divisor moment has exponent 2*12. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreThree
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreTV PreX PreDiv
open ExtT Helmert GateAuditFrozen RoughChoice PreU
open RoughSchedule (read)
open PrePoisson UnifiedError
open ExtV PreMoving PreSecond PreRegular PreShared
set_option maxHeartbeats 1800000
variable {x j k : ℕ} {i : Owner} {T : Test}

theorem all_triangles (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : ExtY.Legal T j k) (i : Owner) (b : ℕ) (B : ℝ) (hB : 0 < B)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ProgressionMoment x 12 b B →
    ((actualRow T).1 ≤ 534000 → actualSY T i b x) →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    ((actualRow T).1 ≤ 534000 → ∀ t : Triple, P t ≤ x^3 → PreSecond.CRT t a) →
    (∑ q ∈ moduli i j k x, weight q *
      |discrepancy (ExtY.interval i x) (triCore T x) q a|) ≤ C*x/(Real.log x)^39 := by
  by_cases hr : (actualRow T).1 ≤ 534000
  swap
  · refine ⟨1,zero_lt_one,Eventually.of_forall fun x _ _ ω a _ _ => ?_⟩
    rw [hit_top hl hr]
    simp only [PreX.discrepancy_eq,mul_zero,sum_const_zero,abs_zero]
    positivity
  obtain ⟨D,hD,h1⟩ := PreHit.column_paid hDK hl i hr b (triLoss b) B hB
  obtain ⟨F,hF,h2⟩ := unhit_key_paid hDK hl i hr b B hB hK hw hf hρ
  refine ⟨(12*D+12*F)+(1+1+1+1),by positivity,?_⟩
  filter_upwards [h1,h2,coarse_columns hl i,tri_face_price T i j k hl b 39 B hB,
    tri_bad_paid hl i 39,(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 44)]
    with x hp hq he hf' hb hL
  intro hM hsy ω a hω hcrt
  let A := coarseSize b x
  have hA : 44 ≤ A := mesh_min (firstIndex b) hL
  have hu := sum_coarse_charge T i b j k a hL (hitColumn T i x A) hD
    (fun s hs => hp hM A hA s hs ω a hω)
  have hv := sum_coarse_charge T i b j k a hL (unhitColumn T i x A) hF
    (hq hM (hsy hr) ω a hω (hcrt hr))
  obtain ⟨hh,hs⟩ := hf' (hM.weaken (by decide)) A hA (resolution_ge (firstIndex b) x) ω a hω
  have hr' := hb ω a hω A
  refine le_trans ?_ ((add_le_add (add_le_add hu hv)
    (add_le_add (add_le_add (add_le_add (hh false) (hh true)) hs) hr')).trans_eq ?_)
  · simp only [←sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    simp only [←mul_add]
    exact mul_le_mul_of_nonneg_left (tri_triangle T i x A q a (he A hA))
      (by unfold PreX.weight; positivity)
  ring

#print axioms all_triangles
end PrimeGap37.PreUX

namespace PrimeGap37.PreUX
open PreThree
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreTV PreX PreDiv
open ExtT Helmert GateAuditFrozen RoughChoice PreU
open PrePoisson UnifiedError
open ExtV PreMoving PreSecond PreRegular PreShared
set_option maxHeartbeats 800000
variable {x j k : ℕ} {i : Owner} {T : Test}

theorem all_triangles_source (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : ExtY.Legal T j k) (i : Owner) (b : ℕ) (B : ℝ) (hB : 0 < B)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ)
    (hp : ∀ᶠ x : ℕ in atTop, sy_physical x)
    (hd : ∀ᶠ x : ℕ in atTop, sy_divisor x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ProgressionMoment x 12 b B →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    ((actualRow T).1 ≤ 534000 → ∀ t : Triple, P t ≤ x^3 → PreSecond.CRT t a) →
    (∑ q ∈ moduli i j k x, weight q *
      |discrepancy (ExtY.interval i x) (triCore T x) q a|) ≤ C*x/(Real.log x)^39 := by
  obtain ⟨C,hC,h⟩ := all_triangles hDK hl i b B hB hK hw hf hρ
  refine ⟨C,hC,?_⟩
  filter_upwards [h,sy_event hl i b hp hd] with x h1 h2
  exact fun hm => h1 hm (fun _ => h2)

#print axioms all_triangles_source
end PrimeGap37.PreUX
