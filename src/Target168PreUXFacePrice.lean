import Target168PreUXFaceRanges
import Target168PreUXMiddlePoint
import Target168PreWindow
import Target168PreCoarsePrice

/-! The original two centres and the tau^7 modulus weight. Each
side of the finite list is paid once, before counting boxes. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert GateAuditFrozen RoughChoice UnifiedError
open GateAuditCenter (Test)
open PreX (degree weight moduli ProgressionMoment divisorWeight exceptional)
variable {T : Test} {i : Box.Owner} {x R m : ℕ}

def faceArm (u : Bool) : Finset ℝ := if u then upperFaces else lowFaces

theorem face_paid (T : Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (r b A : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x r b K →
    ∀ (R : ℕ), Real.log x^(degree r b A+2) ≤ R →
    ∀ (u : Bool) (S : Finset ℕ) (f : ℕ → ℝ), S ⊆ Icc 1 (3*x) →
    (∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n) →
    (∀ n ∈ S, f n ≠ 0 → byFace x R n (faceArm u)) →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    (∑ q ∈ moduli i j k x, weight q * absoluteError S f q a) ≤ x/(Real.log x)^A := by
  let D := degree r b A
  filter_upwards [face_event D,PreX.coarse_paid (ι:=ℝ) T i j k hl r b A 1 K 44 hK (by norm_num),
    PreX.large_gate_paid (ι:=ℝ) T i j k hl r b A 1 K 44 hK (by norm_num)]
    with x he hs hu
  intro hpm R hR u S f hS hF hgate ω c ha
  obtain ⟨hlg,hc,hD,hlow,hup⟩ := he
  have h0 := zero_lt_one.trans_le hlg
  let δ := 44 / Real.log x^(D+2)
  have hδ : 44/(R:ℝ) ≤ δ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hR
  have hf : ∀ n ∈ S, |f n| ≤ divisorWeight r (Real.log x) n *
      exceptional ((faceArm u).biUnion (faceSet x δ)) n := by
    intro n hn
    by_cases ht : f n = 0
    · rw [ht,abs_zero]; unfold divisorWeight exceptional; split <;> positivity
    rw [face_id hδ (hS hn) (hgate n hn ht),mul_one]
    exact hF n hn
  have hi : ((faceArm u).card:ℝ) ≤ Real.log x^1 := by
    rw [pow_one]
    have hsub : faceArm u ⊆ faces := by cases u <;> exact filter_subset _ _
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans hc
  cases u
  · exact hs hpm lowFaces (faceSet x δ) (fun t => (x:ℝ)^t) δ S f
      (by unfold δ; positivity) hD le_rfl hi
      (fun t ht => ⟨(hlow t ht).1,(hlow t ht).2.1⟩)
      (fun t ht d hd => ⟨(mem_filter.mp hd).2,(hlow t ht).2.2 d hd⟩) hS hf ω c ha
  exact hu hpm upperFaces (faceSet x δ) (fun t => (x:ℝ)^t) δ S f
    (by unfold δ; positivity) hD le_rfl hi hup (fun _ _ _ hd => (mem_filter.mp hd).2)
    hS hf ω c ha

def midHard (T : Test) (i : Box.Owner) (x R : ℕ) (u : Bool) (m : ℕ) :=
  if onGate x R m ∧ (u = false ↔ byFace x R m lowFaces) then midError T i x R m else 0

def midSoft (T : Test) (i : Box.Owner) (x R m : ℕ) :=
  if onGate x R m then 0 else midError T i x R m

theorem mid_split (T : Test) (i : Box.Owner) (x R m : ℕ) :
    midError T i x R m =
      midHard T i x R false m + midHard T i x R true m + midSoft T i x R m := by
  by_cases hg : onGate x R m <;> by_cases he : byFace x R m lowFaces <;>
    simp [midHard,midSoft,hg,he]

theorem mid_hard_gate (u : Bool) (h : midHard T i x R u m ≠ 0) :
    byFace x R m (faceArm u) := by
  rw [midHard] at h
  split at h
  next hh =>
    cases u
    · exact hh.2.mp rfl
    exact (byFace_split hh.1).resolve_left (fun he => Bool.noConfusion (hh.2.mpr he))
  exact (h rfl).elim

theorem interval_le (hx : 168 ≤ x) : ExtY.interval i x ⊆ Icc 1 (3*x) := by
  intro m hm
  obtain ⟨h1,h2⟩ := window_bounds hm hx
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem tau4 (hm : 0 < m) (hL : 1 ≤ Real.log x) : tau m * Real.log x ≤
    divisorWeight 4 (Real.log x) m :=
  mul_le_mul (by simpa only [pow_one,PreX.tau,tau] using pow_le_pow_right₀ (PreX.tau_one hm) (show 1 ≤ 4 by norm_num))
    (by simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ 4 by norm_num))
    (zero_le_one.trans hL) (by positivity)

theorem mid_face_price (T : Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (b A : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x 4 b K →
    ∀ (R : ℕ), 44 ≤ R → Real.log x^(degree 4 b A+2) ≤ R →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    (∀ u, (∑ q ∈ moduli i j k x, weight q *
      absoluteError (ExtY.interval i x) (midHard T i x R u) q a) ≤ x/(Real.log x)^A) ∧
    (∑ q ∈ moduli i j k x, weight q *
      absoluteError (ExtY.interval i x) (midSoft T i x R) q a) ≤ x/(Real.log x)^A := by
  filter_upwards [face_paid T i j k hl 4 b A K hK,
    PreX.scalar_paid T i j k hl 4 b A K hK 1 (by norm_num),mid_diff hl i,
    eventually_ge_atTop 168,(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (max 1 (144*(2*middleCap T*2))))] with x hf hs hd hx hL
  intro hp R hR hr ω a ha
  obtain ⟨hL,hC⟩ := max_le_iff.mp (show max 1 (144*(2*middleCap T*2)) ≤ Real.log x from hL)
  have h0 := zero_lt_one.trans_le hL
  constructor
  · intro u
    apply hf hp R hr u _ _ (interval_le hx) _ (fun _ _ => mid_hard_gate u) ω a ha
    intro n hn
    have h1 := (mem_Icc.mp (interval_le hx hn)).1
    rw [midHard]
    split
    next hg =>
      have he := hd R hR n hn
      rw [ite_eq_left hg.1] at he
      exact he.trans ((mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)).trans (tau4 h1 hL))
    rw [abs_zero]; unfold divisorWeight; positivity
  apply hs hp _ _ (interval_le hx) _ ω a ha
  intro n hn
  have h1 := (mem_Icc.mp (interval_le hx hn)).1
  rw [midSoft]
  split
  · rw [abs_zero]; unfold divisorWeight; positivity
  next hg =>
    have he := hd R hR n hn
    rw [ite_eq_right hg,show tau n*(144*(2*middleCap T*(2/(R:ℝ)))) =
      (tau n*(144*(2*middleCap T*2)))*(1/(R:ℝ)) by ring] at he
    have hf' := (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α:=ℝ) n.divisors.card)).trans
      (tau4 h1 hL)
    exact he.trans (mul_le_mul hf' (div_le_div_of_nonneg_left zero_le_one
      (by positivity) ((pow_le_pow_right₀ hL (Nat.le_succ _)).trans hr))
      (by positivity) (by unfold divisorWeight; positivity))

#print axioms face_paid
#print axioms mid_split
#print axioms mid_face_price
end PrimeGap37.PreUX
