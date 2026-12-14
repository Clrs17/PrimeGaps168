import Target168PreSBatchSupport
import Target168PreMarked
import Target168PreWeaken

/-! 168, original signed columns on the shifted interval.
Use the UX signed middle identity on 1..3x and the two common endpoint
bands. The shifted discrepancy of triCore is carried through unchanged.
No distribution hypothesis for triCore is introduced. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreMid
open Helmert GateAuditFrozen RoughChoice PreUX ExtY UnifiedError
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreX (moduli weight degree ProgressionMoment)
set_option maxHeartbeats 1400000
variable {j k x R : ℕ} {T : Test}

theorem middle_charge (T : Test) (i : Owner) (hx : 168 ≤ x) (hR : 4 ≤ R) (q a : ℕ) :
    |discrepancy (interval i x) (middleCore T x) q a| ≤
    |discrepancy (Icc 1 (3*x)) (midGroup T i x R) q a| +
    (absoluteError (interval i x) (midHard T i x R false) q a +
      absoluteError (interval i x) (midHard T i x R true) q a +
      absoluteError (interval i x) (midSoft T i x R) q a +
      absoluteError (interval i x) (midBad T i x R) q a) +
    absoluteError (band i x R false) (fun n => -midGroup T i x R n) q a +
    absoluteError (band i x R true) (fun n => -midGroup T i x R n) q a := by
  have hid : discrepancy (interval i x) (middleCore T x) q a =
      discrepancy (Icc 1 (3*x)) (midGroup T i x R) q a +
      (discrepancy (interval i x) (midHard T i x R false) q a +
       discrepancy (interval i x) (midHard T i x R true) q a +
       discrepancy (interval i x) (midSoft T i x R) q a +
       discrepancy (interval i x) (midBad T i x R) q a) +
      discrepancy (band i x R false) (fun n => -midGroup T i x R n) q a +
      discrepancy (band i x R true) (fun n => -midGroup T i x R n) q a := by
    have hs : interval i x ⊆ Icc 1 (3*x) := PreX.in_outer hx
    have hb (u : Bool) : band i x R u ⊆ Icc 1 (3*x) := filter_subset _ _
    rw [←PreX.restrict_disc hs,←PreX.restrict_disc hs,←PreX.restrict_disc hs,
      ←PreX.restrict_disc hs,←PreX.restrict_disc hs,
      ←PreX.restrict_disc (hb false),←PreX.restrict_disc (hb true)]
    simp only [PreX.discrepancy_eq,←sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [middle_identity T hx hR hn]
    by_cases h : n ∈ interval i x
    · simp only [ite_eq_left h,mul_add]
    simp only [ite_eq_right h,mul_add,mul_zero,add_zero]
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  exact (abs_add_le _ _).trans (add_le_add
    (abs_discrepancy_le_absoluteError ..) (abs_discrepancy_le_absoluteError ..))

theorem middle_core_paid (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j k) (i : Owner) (b : ℕ) (K : ℝ) (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ProgressionMoment x 4 b K →
    ∀ (ω : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) ω a →
    (∑ q ∈ moduli i j k x, weight q * |discrepancy (interval i x)
      (middleCore T x) q a|) ≤ C*x/(Real.log x)^39 := by
  let e := degree 4 b 39
  obtain ⟨C,hC,h⟩ := all_middle hDK hl i e
  refine ⟨C+6,by positivity,?_⟩
  filter_upwards [h,mid_face_price T i j k hl b 39 K hk,mid_bad_paid hl i 39,
    mid_band_paid T i j k hl b 39 K hk,eventually_ge_atTop 168,(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 44)]
    with x h hf hr hu hx hL
  intro hP ω a ha
  change 44 ≤ Real.log x at hL
  have hR : 44 ≤ resolution e x := by
    have h1 := le_self_pow₀ (by linarith : 1 ≤ Real.log x) (by omega : e+2 ≠ 0)
    exact_mod_cast hL.trans (h1.trans (resolution_ge e x))
  have h0 := h ω a ha _ (by omega : 12 ≤ resolution e x) le_rfl
  obtain ⟨h₁,h₂⟩ := hf hP _ hR (resolution_ge e x) ω a ha
  have h₃ := hr ω a ha (resolution e x)
  have h₄ := hu hP _ (resolution_ge e x)
  have hh := add_le_add (add_le_add (add_le_add (h₁ false) (h₁ true)) h₂) h₃
  have ht := add_le_add (add_le_add (add_le_add h0 hh) (h₄ false ω a ha)) (h₄ true ω a ha)
  refine le_trans ?_ (ht.trans_eq (by ring))
  simp only [←sum_add_distrib,←mul_add]
  exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (middle_charge T i hx (by omega : 4 ≤ resolution e x) q a) (by unfold weight; positivity)

#print axioms middle_charge
#print axioms middle_core_paid
end PrimeGap37.PreMid

namespace PrimeGap37.PreS
open Helmert GateAuditFrozen RoughChoice PreUX ExtY UnifiedError
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreX (moduli weight degree ProgressionMoment)
variable {j k x : ℕ} {T : Test}

theorem others_charge (T : Test) (i : Owner) (hx : 168 ≤ x) (q a : ℕ) :
    |discrepancy (interval i x) (others T x) q a| ≤
    |discrepancy (interval i x) (markCore T x) q a| +
    |discrepancy (interval i x) (triCore T x) q a| +
    |discrepancy (interval i x) (middleCore T x) q a| := by
  have hid : discrepancy (interval i x) (others T x) q a =
      discrepancy (interval i x) (markCore T x) q a +
      discrepancy (interval i x) (triCore T x) q a +
      discrepancy (interval i x) (middleCore T x) q a := by
    simp only [PreX.discrepancy_eq,←sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h1,h2⟩ := window_bounds hn hx
    rw [others_real T (by omega : 1 < x) (by omega : 0 < n) h2,mul_add,mul_add]
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

theorem only_tri_core (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j k) (i : Owner) (b : ℕ) (K : ℝ) (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ProgressionMoment x 4 b K →
    ∀ (ω : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) ω a →
    weighted T j k (root x) ω ≤ C*x/(Real.log x)^39 +
      ∑ q ∈ moduli i j k x, weight q * |discrepancy (interval i x) (triCore T x) q a| := by
  let e := degree 4 b 39
  obtain ⟨D,hD,h⟩ := only_others hDK hl i b e K hk le_rfl
  obtain ⟨F,hF,hf⟩ := PreX.mark_core_paid hDK hl i e b K hk le_rfl
  obtain ⟨G,hG,hg⟩ := PreMid.middle_core_paid hDK hl i b K hk
  refine ⟨D+F+G,by positivity,?_⟩
  filter_upwards [h,hf,hg,eventually_ge_atTop 168] with x h hf hg hx
  intro hP ω a ha
  have htri := le_refl (∑ q ∈ moduli i j k x, weight q *
    |discrepancy (interval i x) (triCore T x) q a|)
  have ht := add_le_add (add_le_add (hf hP ω a ha) htri) (hg hP ω a ha)
  refine (h hP ω a ha).trans ?_
  refine le_trans (add_le_add le_rfl (le_trans ?_ ht)) (le_of_eq (by ring))
  simp only [←sum_add_distrib,←mul_add]
  exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (others_charge T i hx q a) (by unfold weight; positivity)

theorem only_tri_twelve (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j k) (i : Owner) (b : ℕ) (K : ℝ) (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ProgressionMoment x 12 b K →
    ∀ (ω : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) ω a →
    weighted T j k (root x) ω ≤ C*x/(Real.log x)^39 +
      ∑ q ∈ moduli i j k x, weight q * |discrepancy (interval i x) (triCore T x) q a| := by
  obtain ⟨C,hC,h⟩ := only_tri_core hDK hl i b K hk
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x h
  exact fun hP => h (hP.weaken (by decide))

#print axioms others_charge
#print axioms only_tri_core
#print axioms only_tri_twelve
end PrimeGap37.PreS
end

