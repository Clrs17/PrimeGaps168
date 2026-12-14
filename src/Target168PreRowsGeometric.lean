import Target168PreRowsDyadScale
/-! Nonzero-frequency dyadic summation in the squared quantity.
Both signs of c and both directions away from K are counted. -/
noncomputable section
open Finset
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT ExtV
variable {H u s l m η : ℝ} {Y : Physical}
  (S : SixthSelection Y H u s l m (lossD H l)) (a : Packet) {n : ℕ}
set_option maxHeartbeats 2500000

def ratio : ℝ := (2:ℝ)^(-(1:ℝ)/2)
theorem ratio_pos : 0 < ratio := by unfold ratio; positivity
theorem ratio_lt : ratio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem decay (h : dyadic ((Y.x:ℝ)^Leg.logK S a.h a.partner) a.C n) :
    (Y.x:ℝ)^(-|(datum S a).z|/2) = ratio^n := by
  rw [show -|(datum S a).z|/2 = |(datum S a).z| * (-1/2) by ring,Real.rpow_mul (base_pos Y).le,
    geometric S a h,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rfl

theorem squared_charge (h : dyadic ((Y.x:ℝ)^Leg.logK S a.h a.partner) a.C n)
    (hη : η ≤ 1/6) :
    ((Y.x:ℝ)^(-saving - RoughPeel.paid (datum S a).A (datum S a).B (datum S a).P
        (datum S a).G (datum S a).E (datum S a).Es (datum S a).z + η*(1+|(datum S a).z|)))^2 ≤
    (Y.x:ℝ)^(2*(retained Y a.h + η)) * (geCost (key S a) * ratio^n) := by
  have hx := base_pos Y
  rw [← Real.rpow_mul_natCast hx.le,← decay S a h,key_cost,← Real.rpow_add hx,← Real.rpow_add hx]
  apply Real.rpow_le_rpow_of_exponent_le (base_gt_one Y).le
  have he := es_le_e S a
  have hz := mul_le_mul_of_nonneg_right hη (abs_nonneg (datum S a).z)
  rw [show retained Y a.h = -saving - 14*(datum S a).B/9 -
    17*((datum S a).P-(datum S a).A)/36 from rfl]
  push_cast
  linarith only [he,hz,pre_sqrt_loss (datum S a).A (datum S a).B (datum S a).P
    (datum S a).G (datum S a).E (datum S a).Es (datum S a).z]

abbrev ShellKey := (ℕ × ℕ) × ℕ × Bool × Bool

def charge (k : ShellKey) := geCost k.1 * ratio^k.2.1
def geoFee (x : ℕ) := geBound x * ((1-ratio)⁻¹*4)

theorem charge_nn (k : ShellKey) : 0 ≤ charge k :=
  mul_nonneg (geCost_nonneg _) (pow_nonneg ratio_pos.le _)

theorem charge_total (K : Finset ShellKey) (x : ℕ)
    (h : ∀ k ∈ K, 0 < k.1.1 ∧ 0 < k.1.2 ∧ k.1.1 ≤ x ∧ k.1.2 ≤ x) :
    ∑ k ∈ K, charge k ≤ geoFee x := by
  let A := K.image Prod.fst
  let B := K.image (fun k => k.2.1)
  let D := A ×ˢ (B ×ˢ (univ : Finset (Bool × Bool)))
  have hs : K ⊆ D := fun k hk => mem_product.mpr ⟨mem_image_of_mem _ hk,
    mem_product.mpr ⟨mem_image_of_mem (fun k => k.2.1) hk,mem_univ _⟩⟩
  have h₁ : (∑ a ∈ A, geCost a) ≤ geBound x := by
    apply charge_pairs
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact h i hi
  have h₂ := (summable_geometric_of_lt_one ratio_pos.le ratio_lt).sum_le_tsum B
    (fun _ _ => pow_nonneg ratio_pos.le _)
  rw [tsum_geometric_of_lt_one ratio_pos.le ratio_lt] at h₂
  apply (sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => charge_nn k)).trans
  have hz : 0 ≤ geBound x := (sum_nonneg (fun _ _ => geCost_nonneg _)).trans h₁
  have hp := ratio_pos
  have heq : (∑ k ∈ D, charge k) = (∑ a ∈ A, geCost a)*((∑ b ∈ B, ratio^b)*4) := by
    simp only [D,charge,sum_product,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,← mul_sum,← sum_mul]
    ring
  rw [heq]
  exact mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₂ (by norm_num)) (by positivity) hz

end PrimeGap37.PreMoving
end
