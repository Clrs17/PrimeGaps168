import Target168PreRowsEnvelope
import Target168PreTVSum

/-! Apply the envelope bound to the logarithmic readings of the actual
integer factors. The eight columns are exactly RoughPeel.density. The
estimates of the integrated traces remain explicit arguments. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows
open ExtVRows ExtV ExtT PreTV

variable {P : Physical} {H u s l m : ℝ}
  (S : SixthSelection P H u s l m (lossD H l)) (a : Packet)

def vExp := Leg.v S a.h - (datum S a).L
def uExp := P.q - Leg.v S a.h - (datum S a).B + (datum S a).L - (datum S a).G
def wExp := vExp S a + (datum S a).G
def cExp := 1 + uExp S a - 2*P.q - m + (datum S a).P - (datum S a).B + (datum S a).z
def dExp (j : RoughPeel.Row) := RoughPeel.density m (uExp S a) (wExp S a)
  (cExp S a) (datum S a).E (datum S a).G (datum S a).B (sixthE H u s l m) j
def rcExp := min (datum S a).z (-2*(datum S a).z) + 3*truncEps/2
def Kprime := (P.x : ℝ) ^ (Leg.logK S a.h a.partner - 3*truncEps/2)
def Czero := a.C / (P.x : ℝ) ^ (datum S a).E
def hRatio := (P.x : ℝ) ^ (uExp S a) / (P.x : ℝ) ^ (wExp S a)

theorem tv_scales :
    (P.x : ℝ)^(vExp S a) = Leg.V S a.h ∧
    (P.x : ℝ)^(uExp S a) = Leg.U S a.h a.partner ∧
    (P.x : ℝ)^(wExp S a) = Leg.w S a.h a.partner ∧
    (P.x : ℝ)^(datum S a).E = Leg.e S a.h a.partner a.c ∧
    (P.x : ℝ)^(datum S a).Es = Leg.es S a.h a.partner a.c ∧
    (P.x : ℝ)^(cExp S a) = a.C := by
  have hr := Leg.scale_readings S a.h a.partner a.c a.C
  refine ⟨congrArg (fun v : ℝ => (P.x : ℝ)^v) hr.1 |>.trans (index_rpow P (Leg.V_pos S a.h)),
    congrArg (fun v : ℝ => (P.x : ℝ)^v) hr.2.1 |>.trans
      (index_rpow P (Leg.U_pos S a.h a.partner)),
    congrArg (fun v : ℝ => (P.x : ℝ)^v) hr.2.2.1 |>.trans
      (index_rpow P (Leg.w_pos S a.h a.partner)),
    index_rpow P (Leg.e_pos S a.h a.partner a.c),
    index_rpow P (Leg.es_pos S a.h a.partner a.c), ?_⟩
  rw [show cExp S a = Real.log a.C / Real.log P.x from hr.2.2.2.1,
    Real.rpow_def_of_pos (base_pos P), mul_div_cancel₀ _ P.log_x_ne, Real.exp_log a.Cpos]

theorem rC_actual : rC a.C (Kprime S a) ≤ (P.x : ℝ) ^ rcExp S a := by
  have h := rC_le (c := cExp S a) (k := Leg.logK S a.h a.partner - 3*truncEps/2)
    (base_gt_one P).le
  have hc : cExp S a = Real.log a.C / Real.log P.x :=
    (Leg.scale_readings S a.h a.partner a.c a.C).2.2.2.1
  have hz : cExp S a - (Leg.logK S a.h a.partner - 3*truncEps/2) =
      (datum S a).z + 3*truncEps/2 := by
    rw [hc]
    dsimp only [datum, Leg.peeled]
    ring
  rw [(tv_scales S a).2.2.2.2.2, hz] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le (base_gt_one P).le
    (shell_retreat (by norm_num [truncEps])))

abbrev ActualSample := Sample (Leg.g S a.h a.partner) (Leg.e S a.h a.partner a.c)

variable {ι : Type*} {N : ℕ} (I : Finset ι) (σ : ι → ActualSample S a)
  (X Y : ι → Fin N → ℂ) (L : Key → Matrix (Fin N) (Fin N) ℂ)
  (K : Costs) (A B : ℝ)

abbrev TVGlobal (D : ℝ) := Global I σ X Y L (Czero S a) (hRatio S a)
  ((P.x : ℝ)^vExp S a) ((P.x : ℝ)^uExp S a) ((P.x : ℝ)^wExp S a) ((P.x : ℝ)^m)
  ((P.x : ℝ)^(datum S a).E) ((P.x : ℝ)^(datum S a).Es) D K

abbrev TVRanges := Ranges I σ ((P.x : ℝ)^vExp S a) ((P.x : ℝ)^uExp S a) A B

theorem tv_moving (j : RoughPeel.Row)
    (h : TVGlobal S a I σ X Y L K ((P.x : ℝ)^dExp S a j))
    (hb : TVRanges S a I σ A B) :
    envelope I σ X Y L a.C (Kprime S a) ≤ (A * B * loss K) *
      movingRow P.x (vExp S a) (uExp S a) (wExp S a) m (datum S a).E (datum S a).Es
        (rcExp S a) (dExp S a j) := by
  have hx := base_pos P
  have hc : a.C = (P.x : ℝ)^(datum S a).E * Czero S a := by
    rw [Czero, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne']
  exact envelope_moving I σ X Y L hx hc h hb (Real.rpow_pos_of_pos hx _) (rC_actual S a)

def branch (t : ℝ) : Bool := if 1 ≤ t then true else false

theorem branch_bound (t : ℝ) : 1 + t ≤ 2 * (if branch t then t else 1) := by
  by_cases h : 1 ≤ t
  · simp only [branch, h, ite_true]
    linarith
  · simp only [branch, h, ite_false, Bool.false_eq_true]
    linarith

def shellContribution :=
  rowContribution P.x P.q m (datum S a).A (datum S a).B (datum S a).P truncEps
    (envelope I σ X Y L a.C (Kprime S a))

def flag := branch ((P.x : ℝ)^(datum S a).E * (P.x : ℝ)^(2*m) / (P.x : ℝ)^wExp S a)

theorem tv_density (j : RoughPeel.Row)
    (h : TVGlobal S a I σ X Y L K ((P.x : ℝ)^dExp S a j))
    (hb : TVRanges S a I σ A B) {η : ℝ} (hη : 0 < η)
    (hx0 : (Real.sqrt (A*B*loss K) * 2 ^ (1/12 : ℝ)) ^ (1/η) ≤ P.x) :
    shellContribution S a I σ X Y L ≤
      (P.x : ℝ) ^ (PreTV.exponent S (.density j (flag S a)) a + η) := by
  exact density_term_le (v := Leg.v S a.h) (s := s) (d := sixthE H u s l m)
    j (flag S a) (datum S a) (base_gt_one P).le
    (mul_nonneg (mul_nonneg hb.ha hb.hb) (loss_nonneg K)) hη hx0
    (branch_bound _) le_rfl (tv_moving S a I σ X Y L K A B j h hb)

theorem tv_paid (j : RoughPeel.Row)
    (h : TVGlobal S a I σ X Y L K ((P.x : ℝ)^dExp S a j))
    (hb : TVRanges S a I σ A B) {η : ℝ} (hη : 0 < η)
    (hx0 : (Real.sqrt (A*B*loss K) * 2 ^ (1/12 : ℝ)) ^ (1/η) ≤ P.x)
    (hg : MicroGap H l) (hq : P.q ≤ l+0.000004) (hm : m ≤ u+micro)
    (hw : RoughContinuous.Shape H u s) :
    shellContribution S a I σ X Y L ≤
      (P.x : ℝ) ^ (-saving - paidOf (.density j (flag S a)) (datum S a) + η) :=
  (tv_density S a I σ X Y L K A B j h hb hη hx0).trans
    (Real.rpow_le_rpow_of_exponent_le (base_gt_one P).le
      (add_le_add_left (PreTV.pointwise S hg hq hm hw (.density j (flag S a)) a) η))

end PrimeGap37.PreRows
end
