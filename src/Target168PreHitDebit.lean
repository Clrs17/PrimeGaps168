import Target168PreHitTriple
/-! Tricolour first crossings, last_solution §§1,5. The scalar
coefficient at 1 selects the unmodified stopping identity of UX.
The whole remaining colour is retained on its original side. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree SwitchStopping
open ExtQ (factorProduct)
set_option maxHeartbeats 1600000
variable {x w d p m R : ℕ} {a l J B Z : ℝ}

open PreX (exceptional)
open GateAuditCenter (Test)
open Helmert.Box (Owner)
variable {A u v : ℕ} {T : Test} {i : Owner} {s : TriKey}

open PreX Helmert GateAuditFrozen RoughChoice UnifiedError
variable {j k : ℕ}

def loss (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (m : ℕ) :=
  hitColumn T i x A s m - triLine (ice R) T i x A s m

theorem loss_point (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ A R : ℕ, 44 ≤ A → ∀ s ∈ activeTriples T i x A,
      ∀ m ∈ ExtY.interval i x,
        |loss T i x A R s m| ≤ divisorWeight 9 (Real.log x) m *
          exceptional (pairMarks R ((x:ℝ)^(1-2*height T))) m := by
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [triCoeff_bound hl i,eventually_ge_atTop 168,
    hlog.eventually (eventually_ge_atTop (3*triCap T)),
    hlog.eventually (eventually_ge_atTop 1)] with x hc hx hc' hL
  intro A R hA s hs m hm
  have hp : 0 < m := lt_of_lt_of_le (by omega : 0 < x) (window_bounds hm hx).1
  let E := exceptional (pairMarks R ((x:ℝ)^(1-2*height T))) m
  have hE : 0 ≤ E := by unfold E exceptional;split <;> norm_num
  have ht : 0 ≤ PreUX.tau m := Nat.cast_nonneg _
  have hcap := (triCap_pos T).le
  have hz : ((coreTags x A m s).card:ℝ) ≤ PreUX.tau m^4 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (domain_count x hp)
  rw [loss,hitColumn,triLine,triLine,←sum_sub_distrib]
  refine (bound_by_card _ _ (M:=triCap T*(3*PreUX.tau m^5*E)) ?_).trans ?_
  · intro z h
    obtain ⟨hP,hu,he,_,_,_,hg⟩ := active_geometry hl hx hA hs hm h
    rw [←mul_sub,abs_mul]
    exact mul_le_mul (hc A s)
      (hit_total (by omega) hp hP (hu 0) (hu 1) (hu 2) he (hg 0) (hg 1) (hg 2))
      (abs_nonneg _) hcap
  refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans ?_
  have hlog' : 3*triCap T ≤ Real.log x ^ 9 := hc'.trans (le_self_pow₀ hL (by norm_num))
  change _ ≤ PreUX.tau m^9*Real.log x^9*E
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog' (pow_nonneg ht 9)) hE)

theorem loss_paid (hl : ExtY.Legal T j k) (i : Owner) (b L : ℕ) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x 9 b K →
    ∀ A R : ℕ, 44 ≤ A → 4 ≤ R → Real.log x^(degree 9 b L+2) ≤ R →
    ∀ s ∈ activeTriples T i x A,
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
      (∑ q ∈ moduli i j k x, weight q *
        absoluteError (ExtY.interval i x) (loss T i x A R s) q a) ≤ x/(Real.log x)^L := by
  filter_upwards [loss_point hl i,pair_paid T i j k hl 9 b L K hk,
    eventually_ge_atTop 168] with x hp hpay hx
  intro hP A R hA hR hr s hs ω a ha
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hz := Real.rpow_le_rpow_of_exponent_le hx1
    (show 1-2*height T ≤ 0.2 by linarith [(height_range hl).1])
  have hz' := hz.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num : (0.2:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  exact hpay hP R _ _ _ _ hr (by positivity) hz (pair_bound hR hz')
    (fun _ h => pair_range h) (fun n h => by
      have hh := window_bounds h hx
      exact mem_Icc.mpr ⟨by omega,by omega⟩) (hp A R hA s hs) ω a ha

#print axioms loss_point
#print axioms loss_paid
end PrimeGap37.PreHit
end
