import Target168PreUJoinedEighth

/-! target168_rough_inverse.md §6, target168_rough_colouring.md §§1-2.
Recover any fixed power of the divisor weight on the actual moduli.
Use 186:109368 and 116008 for log growth, then 186:50737 for interpolation.
Auxiliary masks, primitive representatives and modulus subsets are quantified
after the common constants and threshold. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped Classical
namespace PrimeGap37.PreU

theorem low_cutoff (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ)^(0.49999:ℝ) ≤ Real.sqrt x / (Real.log x)^B := by
  have h := (isLittleO_log_rpow_rpow_atTop B
    (by norm_num : (0:ℝ) < 1/2 - 0.49999)).eventuallyLE
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h,
    eventually_gt_atTop 1] with x hB hx
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hlog := Real.rpow_pos_of_pos (Real.log_pos hx1) B
  have hp : (Real.log x)^B ≤ (x:ℝ)^((1:ℝ)/2-0.49999) := by
    simpa only [Real.norm_of_nonneg hlog.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] using hB
  apply (le_div_iff₀ hlog).mpr
  refine (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hx0.le (0.49999:ℝ))).trans_eq ?_
  rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]
  norm_num

theorem primitive_le_sup (f : ℕ →₀ ℂ) (q b : ℕ) (hq : 0 < q) (hb : b.Coprime q) :
    ‖fullDiscrepancy f q b‖ ≤
      ⨆ a : (ZMod q)ˣ, ‖fullDiscrepancy f q (a:ZMod q).val‖ := by
  let : NeZero q := ⟨hq.ne'⟩
  have he : fullDiscrepancy f q (ZMod.unitOfCoprime b hb : ZMod q).val =
      fullDiscrepancy f q b := by
    simp only [fullDiscrepancy, progressionMass, ZMod.coe_unitOfCoprime,
      ZMod.val_natCast, Nat.mod_mod]
  exact Finite.le_ciSup_of_le (ZMod.unitOfCoprime b hb) (le_of_eq (congrArg norm he.symm))

theorem subset_le_sup (f : ℕ →₀ ℂ) {U : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Ioc 0 U) (a : ℕ → ℕ) (ha : ∀ q ∈ S, (a q).Coprime q) :
    (∑ q ∈ S, ‖fullDiscrepancy f q (a q)‖) ≤
      ∑ q ∈ Ioc 0 U, ⨆ b : (ZMod q)ˣ, ‖fullDiscrepancy f q (b:ZMod q).val‖ := by
  refine le_trans (sum_le_sum (s:=S) (fun q hq =>
    primitive_le_sup f q (a q) (mem_Ioc.mp (hS hq)).1 (ha q hq))) ?_
  exact sum_le_sum_of_subset_of_nonneg hS fun q hq _ =>
    (norm_nonneg _).trans (primitive_le_sup f q 1 (mem_Ioc.mp hq).1 (Nat.coprime_one_left q))

variable {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
  {α β : ℕ → ι → ℕ →₀ ℂ} {k s : ℕ} {c C W : ℝ}

theorem masked_growth_data {x m n : ℝ} {f g : ℕ →₀ ℂ}
    (hx : 1 ≤ x) (hc : 0 < c) (hC : 1 ≤ C) (hW : 0 ≤ W)
    (v : validEighth x m n c C W k f g) (h : ℕ) :
    (∀ b ∈ ((finiteConvolution f g).filter (fun t => t.Coprime h)).support,
      0 < b ∧ (b:ℝ) ≤ C^3*x) ∧
    (∀ b ∈ ((finiteConvolution f g).filter (fun t => t.Coprime h)).support,
      ‖((finiteConvolution f g).filter (fun t => t.Coprime h)) b‖ ≤
        W^2 * (b.divisors.card:ℝ)^(2*k+1) * (Real.log x)^((2*k:ℕ):ℝ)) := by
  obtain ⟨_,hu,hm,hn,hf,hg⟩ := v
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) ((1:ℝ)/8)
  obtain ⟨hs,hb⟩ := finiteConvolution_support_and_divisor_bound
    f g x m n c C W k hx (hp.trans_le hm) (hp.trans_le hn) hc hC hW hu
    (fun j hj => ⟨(hf j hj).1,(hf j hj).2.1⟩)
    (fun j hj => ⟨(hg j hj).1,(hg j hj).2.1⟩)
    (fun j hj => (hf j hj).2.2) (fun j hj => (hg j hj).2.2)
  simp only [Finsupp.support_filter, mem_filter]
  refine ⟨fun b hv => hs b hv.1, fun b hv => ?_⟩
  rw [Finsupp.filter_apply, ite_eq_left hv.2, Real.rpow_natCast]
  exact hb b

set_option maxHeartbeats 1200000 in
theorem weighted_low (u : EitherEighth active M N α β c C W k s)
    (J : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ h : ℕ, 0 < h → ∀ S : Finset ℕ, S ⊆ Icc 1 ⌊(x:ℝ)^(0.49999:ℝ)⌋₊ →
      ∀ a : ℕ → ℕ, (∀ q ∈ S, (a q).Coprime q) →
      (∑ q ∈ S, (q.divisors.card:ℝ)^J *
        ‖fullDiscrepancy ((finiteConvolution (α x i) (β x i)).filter
          (fun n => n.Coprime h)) q (a q)‖) ≤ K*(h.divisors.card:ℝ)^s*x/(Real.log x)^A := by
  have hC : 1 ≤ C^3 := one_le_pow₀ u.upper
  obtain ⟨P,G,hG,growth⟩ := weighted_fullDiscrepancy_positiveSupport_log_growth
    0.49999 (by norm_num) (by norm_num) (2*k+1) (2*J) ((2*k:ℕ):ℝ) (C^3) hC
  obtain ⟨B,D,_,hD,hbv⟩ := low_segment_bv u (2*A+P) (by positivity)
  refine ⟨D + (G*W^2+1),by positivity,?_⟩
  filter_upwards [hbv,low_cutoff B,u.data,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Real.exp 1))]
      with x hv hcut hdata hx
  intro i hi h hh S hS a ha
  have hx1 : (1:ℝ) < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  have ht : 1 ≤ (h.divisors.card:ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hh.ne'⟩
  have ht' : 1 ≤ (h.divisors.card:ℝ)^s := one_le_pow₀ ht
  let f := (finiteConvolution (α x i) (β x i)).filter (fun n => n.Coprime h)
  have hsubset : S ⊆ Ioc 0 ⌊Real.sqrt x / (Real.log x)^B⌋₊ := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hS hq)
    exact mem_Ioc.mpr ⟨h1,h2.trans (Nat.floor_mono hcut)⟩
  have hsmall := (subset_le_sup f S hsubset a ha).trans (hv i hi h hh)
  obtain ⟨hs,hc⟩ := masked_growth_data hx1.le u.lower u.upper u.bound (hdata i hi) h
  have hg := growth x hx (W^2) (sq_nonneg W) S hS a ha f hs hc
  have hlarge : (∑ q ∈ S, (q.divisors.card:ℝ)^(2*J) * ‖fullDiscrepancy f q (a q)‖) ≤
      (G*W^2+1) * x * (Real.log x)^P :=
    hg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx0.le) (by positivity))
  have hK := sum_divisor_weighted_log_saving_of_two_bounds S J
    (fun q => ‖fullDiscrepancy f q (a q)‖) (fun _ _ => norm_nonneg _)
    x (Real.log x) A (D*(h.divisors.card:ℝ)^s) (G*W^2+1) P hx0.le hl
    (mul_pos hD (zero_lt_one.trans_le ht')) (by positivity) hsmall hlarge
  refine hK.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ hx0.le) (by positivity))
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) ht')

#print axioms low_cutoff
#print axioms primitive_le_sup
#print axioms subset_le_sup
#print axioms masked_growth_data
#print axioms weighted_low
end PrimeGap37.PreU
