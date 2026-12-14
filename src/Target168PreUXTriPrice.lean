import Target168PreUXTriGates

/-! Pay all coarse scalar and repeated-prime errors while the three
Phi tests are still present. No squarefree restrictions are imposed
after opening the three Möbius sums. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert GateAuditFrozen RoughChoice UnifiedError
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreX (ProgressionMoment moduli weight divisorWeight degree)
variable {x R m j k : ℕ} {T : Test} {i : Owner}

def triBad (T : Test) (i : Owner) (x R m : ℕ) :=
  if Squarefree m then 0 else -coarseTriple T i x R m
def triErr (T : Test) (i : Owner) (x R m : ℕ) :=
  if Squarefree m then triSource T x m - coarseTriple T i x R m else 0
def triHard (T : Test) (i : Owner) (x R : ℕ) (u : Bool) (m : ℕ) :=
  if onGate x R m ∧ (u = false ↔ byFace x R m lowFaces) then triErr T i x R m else 0
def triSoft (T : Test) (i : Owner) (x R m : ℕ) :=
  if onGate x R m then 0 else triErr T i x R m

theorem coarse_identity (T : Test) (i : Owner) (x R m : ℕ) :
    triCore T x m = coarseTriple T i x R m +
      (triHard T i x R false m + triHard T i x R true m + triSoft T i x R m + triBad T i x R m) := by
  have hh : triErr T i x R m =
      triHard T i x R false m + triHard T i x R true m + triSoft T i x R m := by
    by_cases hg : onGate x R m <;> by_cases he : byFace x R m lowFaces <;>
      simp [triHard,triSoft,hg,he]
  rw [←hh,triCore,triErr,triBad]
  split <;> ring

theorem coarse_value (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ R m, 0 < m → |coarseTriple T i x R m| ≤ tau m^4*triCap T := by
  filter_upwards [triCoeff_bound hl i] with x hc
  intro R m hm
  refine (bound_by_card _ _ ?_).trans (mul_le_mul_of_nonneg_right
    (domain_count x hm) (triCap_pos _).le)
  intro z _
  rcases triPhi_indicator T x z.2 with hp|hp
  · rw [hp,zero_mul,abs_zero]; exact (triCap_pos _).le
  rw [hp,one_mul]
  exact hc R _

theorem tri_bad_paid (hl : ExtY.Legal T j k) (i : Owner) (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ),
    ExtY.Projects (root x) ω a → ∀ R : ℕ,
    (∑ q ∈ moduli i j k x, weight q *
      absoluteError (ExtY.interval i x) (triBad T i x R) q a) ≤ x/(Real.log x)^A := by
  filter_upwards [rough_repeated_paid T i j k hl A 4 (triCap T) (triCap_pos T),
    coarse_value hl i,eventually_ge_atTop 168] with x hp h hx
  intro ω a ha R
  refine hp ω a ha _ _ (interval_le hx) ?_ ?_
  · intro m hm
    rw [triBad]
    split
    · rw [abs_zero]; exact mul_nonneg (by positivity) (triCap_pos _).le
    rw [abs_neg]
    exact h _ _ (mem_Icc.mp (interval_le hx hm)).1
  intro m _ hm
  rw [triBad] at hm
  split at hm
  · exact (hm rfl).elim
  next hh =>
    obtain ⟨z,hz,hz'⟩ := exists_ne_zero_of_sum_ne_zero (neg_ne_zero.mp hm)
    exact ⟨tri_rough (by linarith [(height_range hl).2]) hz (left_ne_zero_of_mul hz'),hh⟩

theorem tri_hard_gate (u : Bool) (h : triHard T i x R u m ≠ 0) :
    byFace x R m (faceArm u) := by
  rw [triHard] at h
  split at h
  next hh =>
    cases u
    · exact hh.2.mp rfl
    exact (byFace_split hh.1).resolve_left (fun he => Bool.noConfusion (hh.2.mpr he))
  exact (h rfl).elim

theorem tri_face_price (T : Test) (i : Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (b A : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x 4 b K →
    ∀ (R : ℕ), 44 ≤ R → Real.log x^(degree 4 b A+2) ≤ R →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    (∀ u, (∑ q ∈ moduli i j k x, weight q *
      absoluteError (ExtY.interval i x) (triHard T i x R u) q a) ≤ x/(Real.log x)^A) ∧
    (∑ q ∈ moduli i j k x, weight q *
      absoluteError (ExtY.interval i x) (triSoft T i x R) q a) ≤ x/(Real.log x)^A := by
  filter_upwards [face_paid T i j k hl 4 b A K hK,
    PreX.scalar_paid T i j k hl 4 b A K hK 1 (by norm_num),coarse_point hl i,
    eventually_ge_atTop 168,(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (max 1 (triCap T*2)))] with x hf hs hd hx hL
  intro hp R hR hr ω a ha
  obtain ⟨hL,hC⟩ := max_le_iff.mp (show max 1 (triCap T*2) ≤ Real.log x from hL)
  have h0 := zero_lt_one.trans_le hL
  have hD (n : ℕ) : tau n^4*(triCap T*2) ≤ divisorWeight 4 (Real.log x) n :=
    mul_le_mul_of_nonneg_left (hC.trans (by simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ 4 by norm_num))) (by positivity)
  constructor
  · intro u
    apply hf hp R hr u _ _ (interval_le hx) _ (fun _ _ => tri_hard_gate u) ω a ha
    intro n hn
    rw [triHard]
    split
    next hg =>
      rw [triErr]
      split
      next hh =>
        have he := hd R hR n hn hh
        rw [ite_eq_left hg.1] at he
        exact he.trans (hD _)
      rw [abs_zero]; unfold divisorWeight; positivity
    rw [abs_zero]; unfold divisorWeight; positivity
  apply hs hp _ _ (interval_le hx) _ ω a ha
  intro n hn
  rw [triSoft]
  split
  · rw [abs_zero]; unfold divisorWeight; positivity
  next hg =>
    rw [triErr]
    split
    next hh =>
      have he := hd R hR n hn hh
      rw [ite_eq_right hg,show tau n^4*(triCap T*(2/(R:ℝ))) =
        (tau n^4*(triCap T*2))*(1/(R:ℝ)) by ring] at he
      exact he.trans (mul_le_mul (hD _) (div_le_div_of_nonneg_left zero_le_one
        (by positivity) ((pow_le_pow_right₀ hL (Nat.le_succ _)).trans hr))
        (by positivity) (by unfold divisorWeight; positivity))
    rw [abs_zero]; unfold divisorWeight; positivity

#print axioms coarse_identity
#print axioms coarse_value
#print axioms tri_bad_paid
#print axioms tri_face_price
end PrimeGap37.PreUX
