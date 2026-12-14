import Target168PreUXMarkJoint

/-! The terminal prime is frozen independently of the distinguished
marked prime. The complete multiplicity fits the same fourth power. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughLabel (a lam)
open RoughInner (wt)
open Helmert GateAuditFrozen RoughChoice UnifiedError
open PreX (ProgressionMoment divisorWeight weight moduli degree exceptional)
open GateAuditCenter (Test)
variable {x k R m n : ℕ}

def markTerminal (k x R m : ℕ) := frozenMark k x R m - markBoth k x R m

theorem exceptional_mono {S : Finset ℕ} (h : n ∣ m) : exceptional S n ≤ exceptional S m := by
  rw [exceptional,exceptional]
  split
  next he =>
    obtain ⟨d,hd,h'⟩ := he
    rw [ite_eq_left (show ∃ d ∈ S, d ∣ m from ⟨d,hd,dvd_trans h' h⟩)]
  split <;> norm_num

theorem mark_terminal_point (hk : k < 18) :
    ∀ᶠ x : ℕ in atTop, ∀ R m : ℕ, 0 < m →
      |markTerminal k x R m| ≤ divisorWeight 4 (Real.log x) m *
        exceptional (pairMarks R ((x:ℝ)^lam k)) m := by
  obtain ⟨C,hC,hh⟩ := slot_cap hk
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (max C 1)),eventually_gt_atTop 1] with x hL hx
  intro R m hm
  obtain ⟨hc,h1⟩ := max_le_iff.mp (show max C 1 ≤ Real.log x from hL)
  let Z := (x:ℝ)^lam k
  let E := exceptional (pairMarks R Z) m
  let V := (marks k x).filter fun p => p ∣ m
  have hv : (V.card:ℝ) ≤ tau m := Nat.cast_le.mpr (card_le_card
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hm.ne'⟩)
  have ht : 0 ≤ tau m := Nat.cast_nonneg _
  have he : 0 ≤ E := by unfold E exceptional; split <;> norm_num
  rw [markTerminal,frozen_mark_stop k x R m hx,markBoth,←sum_filter,←sum_filter,←sum_sub_distrib]
  refine (bound_by_card _ _ (M:=tau m^3*C*E) ?_).trans ?_
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    have hm' := Nat.div_pos (Nat.le_of_dvd hm hp') (mem_filter.mp hp).2.1.pos
    have hd := Nat.div_dvd_of_dvd hp'
    have hh' := hh x hx _ (prime_weights hx hk hp R).2
    refine (freeze_cost_point hC.le hm' (fun d _ => hh' d) Z ((x:ℝ)^a k) R).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hm hd) 3) hC.le)
        (exceptional_mono hd) (by unfold exceptional; split <;> norm_num) (by positivity)
  refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ tau m^3*C*E)).trans ?_
  change tau m*(tau m^3*C*E) ≤ tau m^4*(Real.log x)^4 * E
  rw [show tau m*(tau m^3*C*E) = tau m^4*C*E by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hc.trans (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 4 by norm_num)))
    (by positivity)) he

theorem mark_terminal_paid (T : Test) (i : Box.Owner) (j l : ℕ)
    (hl : ExtY.Legal T j l) (hk : k < 18) (b A : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x 4 b K →
    ∀ (R : ℕ), 4 ≤ R → Real.log x^(degree 4 b A+2) ≤ R →
    ∀ (S : Finset ℕ), S ⊆ Icc 1 (3*x) →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (c : ℕ), ExtY.Projects (root x) ω c →
    (∑ q ∈ moduli i j l x, weight q * absoluteError S (markTerminal k x R) q c) ≤
      x/(Real.log x)^A := by
  filter_upwards [PreX.pair_paid T i j l hl 4 b A K hK,mark_terminal_point hk,
    eventually_ge_atTop 1] with x hp hf hx
  intro hm R hR hr S hs
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hz : (x:ℝ)^lam k ≤ (x:ℝ)^(0.2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by unfold lam; linarith [(ExtQ.a_bounds hk).1])
  have hh : (x:ℝ)^lam k ≤ x := hz.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (show (0.2:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  exact hp hm R _ _ S _ hr (by positivity) hz (pair_bound hR hh)
    (fun _ hd => pair_range hd) hs (fun n hn => hf R n (mem_Icc.mp (hs hn)).1)

#print axioms mark_terminal_point
#print axioms mark_terminal_paid
end PrimeGap37.PreUX
