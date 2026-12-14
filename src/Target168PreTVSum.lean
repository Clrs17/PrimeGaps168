import Target168PreTVCharges

/-! Charge g,e before taking the common square root. The cost below concerns
the monomials from target168_rough_continuous.md §2. The analytic estimate of
T₂ by those monomials is a separate statement, not an axiom of this file. -/
open Finset
noncomputable section
namespace PrimeGap37.PreTV
open ExtT ExtV

variable {M : Physical} {H u s l m : ℝ}
  (S : SixthSelection M H u s l m (lossD H l))

def key (a : Packet) : ℕ × ℕ :=
  (Leg.g S a.h a.partner, Leg.e S a.h a.partner a.c)

/-- Common exponent after the square root on a fixed ordered triple. -/
def retained (M : Physical) (h : Fourier) :=
  -saving - 14 * M.index (h.b M) / 9 - 17 * (M.index (h.P M) - M.index (h.A M)) / 36

def fixedTriple (M : Physical) (h k : Fourier) : Prop :=
  h.b₁ M = k.b₁ M ∧ h.b₂ M = k.b₂ M ∧ h.b₃ M = k.b₃ M

theorem retained_eq {h k : Fourier} (hf : fixedTriple M h k) :
    retained M h = retained M k := by
  simp only [retained, Fourier.b, Fourier.P, Fourier.A, hf.1, hf.2.1, hf.2.2]

theorem key_range (a : Packet) :
    0 < (key S a).1 ∧ 0 < (key S a).2 ∧ (key S a).1 ≤ M.Q ∧ (key S a).2 ≤ M.Q := by
  have hQ := Nat.pos_of_ne_zero M.squarefree.ne_zero
  have hw : Leg.w S a.h a.partner ∣ M.Q :=
    ⟨a.h.b M * Leg.U S a.h a.partner, by rw [← Leg.product S a.h a.partner]; ring⟩
  exact ⟨Leg.g_pos S a.h a.partner, Leg.e_pos S a.h a.partner a.c,
    Nat.le_of_dvd hQ ((dvd_mul_left _ _).trans hw),
    Nat.le_of_dvd hQ ((Nat.gcd_dvd_right _ _).trans hw)⟩

theorem key_cost (a : Packet) :
    geCost (key S a) =
      (M.x : ℝ) ^ ((datum S a).G * (-5/3) + -(datum S a).Es) := by
  have hx := base_pos M
  dsimp only [datum, key, Leg.peeled]
  rw [Real.rpow_add hx, Real.rpow_mul hx.le, index_rpow M (Leg.g_pos S a.h a.partner),
    Real.rpow_neg hx.le, index_rpow M (Leg.es_pos S a.h a.partner a.c)]
  rfl

theorem es_le_e (a : Packet) : (datum S a).Es ≤ (datum S a).E := by
  exact index_dvd M (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    (Leg.e_pos S a.h a.partner a.c)

section
variable (hg : MicroGap H l) (hq : M.q ≤ l+0.000004) (hm : m ≤ u+micro)
    (hw : RoughContinuous.Shape H u s)
include hg hq hm hw

theorem density_charge (a : Packet) (j : RoughPeel.Row) (r : Bool) :
    (M.x : ℝ) ^ (2 * exponent S (.density j r) a) ≤
      (M.x : ℝ) ^ (2 * retained M a.h - 5 * |(datum S a).z| / 6) * geCost (key S a) := by
  rw [key_cost, ← Real.rpow_add (base_pos M)]
  apply Real.rpow_le_rpow_of_exponent_le (base_gt_one M).le
  have ht := pointwise S hg hq hm hw (.density j r) a
  have he := es_le_e S a
  let p := datum S a
  have h2 := pre_sqrt_loss p.A p.B p.P p.G p.E p.Es p.z
  change 2 * exponent S (.density j r) a ≤
    2 * (-saving - 14 * p.B / 9 - 17 * (p.P - p.A) / 36) - 5 * |p.z| / 6 +
      (p.G * (-5/3) + -p.Es)
  change exponent S (.density j r) a ≤ -saving - RoughPeel.paid p.A p.B p.P p.G p.E p.Es p.z at ht
  change p.Es ≤ p.E at he
  linarith only [h2, he, ht]

/-- At a fixed triple the g,e sum is performed on the squared terms. This
estimate retains the actual multiplicities. For multiple shells one may use
density_charge directly to keep the geometric shell factor. -/
theorem density_sum {ι : Type*} (I : Finset ι) (a : ι → Packet) (h : Fourier)
    (j : RoughPeel.Row) (r : Bool) {K : ℝ} (hK : 0 ≤ K)
    (hfix : ∀ i ∈ I, fixedTriple M (a i).h h)
    (hcount : ∀ k ∈ I.image (fun i => key S (a i)),
      ((I.filter (fun i => key S (a i) = k)).card : ℝ) ≤ K) :
    ∑ i ∈ I, (M.x : ℝ) ^ (2 * exponent S (.density j r) (a i)) ≤
      (M.x : ℝ) ^ (2 * retained M h) * (K * geBound M.Q) := by
  calc
    _ ≤ ∑ i ∈ I, (M.x : ℝ) ^ (2 * retained M h) * geCost (key S (a i)) := by
      apply sum_le_sum
      intro i hi
      apply (density_charge S hg hq hm hw (a i) j r).trans
      apply mul_le_mul_of_nonneg_right _ (geCost_nonneg _)
      apply Real.rpow_le_rpow_of_exponent_le (base_gt_one M).le
      rw [retained_eq (hfix i hi)]
      exact sub_le_self _ (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (charge_fibers I (fun i => key S (a i)) M.Q hK (fun i _ => key_range S (a i)) hcount)
        (Real.rpow_nonneg (base_pos M).le _)

theorem density_sqrt {ι : Type*} (I : Finset ι) (a : ι → Packet) (h : Fourier)
    (j : RoughPeel.Row) (r : Bool) {K : ℝ} (hK : 0 ≤ K)
    (hfix : ∀ i ∈ I, fixedTriple M (a i).h h)
    (hcount : ∀ k ∈ I.image (fun i => key S (a i)),
      ((I.filter (fun i => key S (a i) = k)).card : ℝ) ≤ K) :
    Real.sqrt (∑ i ∈ I, (M.x : ℝ) ^ (2 * exponent S (.density j r) (a i))) ≤
      (M.x : ℝ) ^ (retained M h) * Real.sqrt (K * geBound M.Q) := by
  apply (Real.sqrt_le_sqrt (density_sum S hg hq hm hw I a h j r hK hfix hcount)).trans_eq
  rw [Real.sqrt_mul (Real.rpow_nonneg (base_pos M).le _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (base_pos M).le]
  rw [show 2 * retained M h * (1 / 2 : ℝ) = retained M h by ring]

end
end PrimeGap37.PreTV
end
