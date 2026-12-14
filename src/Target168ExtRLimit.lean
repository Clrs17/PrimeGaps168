import Target168ExtRSums

/-! target168_rough_colouring.md §2 (1) and target168_rough_inverse.md §9.
The finite F inequality applies at a single x. All eventual wheel, mother
and ratio bounds are obtained here, for the actual root and trial. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.ExtR
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale Roots shift)
open Local (Index)
open Mass (W fullMass)
open GateAuditFrozen (H)
open GateAuditCenter (Test analytic Item coeff key amp discrepancy ratio)
open GateAuditSel (smallSlot)
open GateAuditOrdinary (mother)
open RoughWitness (trial)
open RoughChoice (root distributed)

variable {i : Owner} {T : Test} {j k x w : ℕ}

/-- The fixed conditions under which F is applied, all proved eventually below. -/
structure AtWheel (i : Owner) (x : ℕ) : Prop where
  large : 1 < x
  pos : 0 < W H x
  small : (W H x : ℝ) ≤ Real.log x
  root_lt : root x < W H x
  unit : (root x + shift i).Coprime (W H x)
  outside : ∀ p : Index x (W H x), 168 < p.val
  unit_many : ∀ m, GateAuditSel.many x m → Nat.Coprime m (W H x)

theorem atWheel_eventually (i : Owner) : ∀ᶠ x : ℕ in atTop, AtWheel i x := by
  filter_upwards [eventually_gt_atTop 1, Interval.W_log H, Period.eventually_large H,
    GateAuditSel.coprime_eventually H] with x hx hw hp hm
  obtain ⟨hr,hu⟩ := RoughChoice.root_spec x
  exact ⟨hx, Mass.W_positive H x, hw, hr, hu i, hp, hm⟩

/-- The outside factor after taking the absolute values on each fibre. -/
def scale (C : ℝ) (x w : ℕ) : ℝ :=
  C^2 * ratio x w ^ 74 * BR x w ^ 36 * (w.totient:ℝ) * (Real.log x / x)

def rawSum (T : Test) (i : Owner) (j k x w r : ℕ) : ℝ :=
  ∑ u : Item i x w, ∑ v : Item i x w,
    coeff trial (smallSlot j) u * coeff trial (smallSlot k) v *
      ∑ e, amp (key u) (key v) e * discrepancy T i r (key u) (key v) e

/-- The optional unnormalised interface. The two coefficients have cost
(C*ratio)^2. The independent-prime contraction gives fullMass^72. -/
def BeforeScale (T : Test) (i : Owner) (j k : ℕ) : Prop :=
  ∀ x : ℕ, AtWheel i x → ∀ C : ℝ, 0 ≤ C →
    (∀ r : Roots x, |mother trial (W H x) r| ≤ C) →
    |rawSum T i j k x (W H x) (root x)| ≤
      (C * ratio x (W H x))^2 * fullMass x (W H x)^72 *
        average T i j k x (W H x) (root x)

/-- Exact finite statement (1) from F. It contains no asymptotic assumption. -/
def FiniteBound (T : Test) (i : Owner) (j k : ℕ) : Prop :=
  ∀ x : ℕ, AtWheel i x → ∀ C : ℝ, 0 ≤ C →
    (∀ r : Roots x, |mother trial (W H x) r| ≤ C) →
    |analytic T trial i j k x (W H x) (root x)| ≤
      scale C x (W H x) * average T i j k x (W H x) (root x)

theorem inverse_scale (hx : 1 < x) (hw : 0 < w) :
    (Pscale x w)⁻¹ = BR x w ^ 36 * (w.totient:ℝ) * (Real.log x / x) := by
  have hb := Harmonic.BR_pos hx hw
  have ht : (0:ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr hw
  have hp := Harmonic.Pscale_pos hx hw
  rw [← GateAuditCenter.normalization hx hw, inv_pow]
  field_simp

theorem BeforeScale.normalized (h : BeforeScale T i j k) : FiniteBound T i j k := by
  intro x hx C hc hm
  have hb := Harmonic.BR_pos hx.large hx.pos
  have hd := Harmonic.Pscale_pos hx.large hx.pos
  have he : (BR x (W H x))⁻¹ ^ 72 * fullMass x (W H x) ^ 72 =
      ratio x (W H x) ^ 72 := by rw [← mul_pow, inv_mul_eq_div, GateAuditCenter.ratio]
  change |(BR x (W H x))⁻¹ ^ 72 * rawSum T i j k x (W H x) (root x) /
      Pscale x (W H x)| ≤ _
  rw [abs_div, abs_mul, abs_of_pos hd, abs_of_pos (pow_pos (inv_pos.mpr hb) 72)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h x hx C hc hm) (pow_pos (inv_pos.mpr hb) 72).le) hd.le).trans_eq ?_
  rw [div_eq_mul_inv, inverse_scale hx.large hx.pos, scale]
  generalize average T i j k x (W H x) (root x) = E
  generalize Real.log x / (x : ℝ) = L
  linear_combination C^2 * (ratio x (W H x))^2 * E *
    (BR x (W H x)^36 * ((W H x).totient:ℝ) * L) * he

theorem br_le_log (hx : 1 < x) (hw : 0 < w) : BR x w ≤ Real.log x := by
  refine le_trans ?_ (Interval.B_log hx hw)
  exact mul_le_of_le_one_left (Harmonic.Bx_pos hx hw).le (by norm_num [Bridge.rho])

theorem scale_nonneg (C : ℝ) (hx : 1 < x) (hw : 0 < w) : 0 ≤ scale C x w := by
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hb := Harmonic.BR_pos hx hw
  have hr := GateAuditCenter.ratio_pos hx hw
  unfold scale
  positivity

/-- 36 powers of log from BR, one from φ(W), one from the external
normalization. The exponent 39 leaves precisely the stated inverse log. -/
theorem pay39 (C B : ℝ) (hB : 0 ≤ B) (hx : 1 < x) (hw : 0 < w)
    (hs : (w:ℝ) ≤ Real.log x) :
    scale C x w * (B * x / (Real.log x)^39) ≤
      C^2 * ratio x w ^ 74 * B / Real.log x := by
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hx' : 0 < (x:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hx
  have ht : (w.totient:ℝ) ≤ Real.log x :=
    (Nat.cast_le.mpr (Nat.totient_le w)).trans hs
  have hb := pow_le_pow_left₀ (Harmonic.BR_pos hx hw).le (br_le_log hx hw) 36
  have hr := GateAuditCenter.ratio_pos hx hw
  unfold scale
  calc
    _ ≤ C^2 * ratio x w ^ 74 * (Real.log x)^36 * Real.log x *
        (Real.log x / x) * (B * x / (Real.log x)^39) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) ht
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- A single positive constant, independent of x and of all colourings. -/
def ratioCap : ℝ := Real.exp Real.eulerMascheroniConstant / Bridge.rho + 1

theorem ratio_bounded :
    ∀ᶠ x : ℕ in atTop, ratio x (W H x) ≤ ratioCap := by
  have he : Real.exp Real.eulerMascheroniConstant / Bridge.rho < ratioCap :=
    lt_add_of_pos_right _ zero_lt_one
  exact ((GateAuditCenter.ratio_limit H).eventually_lt_const he).mono fun _ h => h.le

theorem analytic_rate (hF : FiniteBound T i j k) (hY : Uniform39 T i j k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x : ℕ in atTop,
      |analytic T trial i j k x (W H x) (root x)| ≤ K / Real.log x := by
  obtain ⟨C,hC,hm⟩ := GateAuditCRT.mother_uniform trial
  obtain ⟨B,hB,hu⟩ := hY.to_average
  refine ⟨C^2 * ratioCap^74 * B, by positivity, ?_⟩
  filter_upwards [atWheel_eventually i, hu, ratio_bounded] with x hx havg hratio
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx.large)
  refine (hF x hx C hC (hm x (W H x))).trans ?_
  refine (mul_le_mul_of_nonneg_left havg (scale_nonneg C hx.large hx.pos)).trans ?_
  refine (pay39 C B hB.le hx.large hx.pos hx.small).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (GateAuditCenter.ratio_pos hx.large hx.pos).le hratio 74)
      (sq_nonneg C)) hB.le) hl.le

theorem distributed_of_bounds (hF : FiniteBound T i j k) (hY : Uniform39 T i j k) :
    distributed root i j k T := by
  obtain ⟨K,_,hp⟩ := analytic_rate hF hY
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun x : ℕ => K / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  unfold distributed
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => abs_nonneg _) hp

#print axioms atWheel_eventually
#print axioms inverse_scale
#print axioms BeforeScale.normalized
#print axioms br_le_log
#print axioms scale_nonneg
#print axioms pay39
#print axioms ratio_bounded
#print axioms analytic_rate
#print axioms distributed_of_bounds
end PrimeGap37.ExtR
end
