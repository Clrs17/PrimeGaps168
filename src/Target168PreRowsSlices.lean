import Target168PreRowsArithmetic

/-! Fixed (f,f',t) on the nondegenerate sector. The selected-divisor theorem
is used separately on both enclosing families. No summation over actual
labels is suppressed. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows

theorem one_family (I : Finset ℕ) (A : Finset ℕ+) {U M D B F F' K C : ℝ}
    (hu : 0 < U) (hm : 0 < M) (hd : 0 < D) (hb : 0 ≤ B)
    (hf : 1 ≤ F) (hf' : 1 ≤ F') (hk : 1 ≤ K) (hc : 0 ≤ C)
    (hcost : D⁻¹+(D/M)^6 ≤ K * F * B)
    (hsy : selectedMoment I A ≤ C * syMoment (U/F) M D) :
    selectedMoment I A ≤ C * K * (F*F') * baseMoment U M B := by
  have hF : 0 < F := zero_lt_one.trans_le hf
  have hK : 0 < K := zero_lt_one.trans_le hk
  have hbase : 0 ≤ baseMoment U M B := by unfold baseMoment; positivity
  apply hsy.trans
  apply (mul_le_mul_of_nonneg_left (sy_to_base hu hm hf hd hk hcost) hc).trans
  apply (le_mul_of_one_le_right (by positivity) hf').trans_eq
  ring

theorem both_families (I : Finset ℕ) (A B : Finset ℕ+) {U M D D' R F F' K C : ℝ}
    (hu : 0 < U) (hm : 0 < M) (hd : 0 < D) (hd' : 0 < D') (hr : 0 ≤ R)
    (hf : 1 ≤ F) (hf' : 1 ≤ F') (hk : 1 ≤ K) (hc : 0 ≤ C)
    (hcost : D⁻¹+(D/M)^6 ≤ K * F * R) (hcost' : D'⁻¹+(D'/M)^6 ≤ K * F' * R)
    (hsy : selectedMoment I A ≤ C * syMoment (U/F) M D)
    (hsy' : selectedMoment I B ≤ C * syMoment (U/F') M D') :
    Real.sqrt (selectedMoment I A * selectedMoment I B) ≤ C*K*(F*F') * baseMoment U M R := by
  have ha := one_family I A hu hm hd hr hf hf' hk hc hcost hsy
  have hb := one_family I B hu hm hd' hr hf' hf hk hc hcost' hsy'
  rw [mul_comm F' F] at hb
  have hn : 0 ≤ selectedMoment I B := sum_nonneg (fun _ _ => sq_nonneg _)
  have h := Real.sqrt_le_sqrt (mul_le_mul ha hb hn (hn.trans hb))
  rwa [← sq, Real.sqrt_sq (hn.trans hb)] at h

theorem direction_inflate {C0 t E U W F : ℝ} (hc : 0 < C0) (ht : 1 ≤ t)
    (he : 0 < E) (hu : 0 < U) (hf : 1 ≤ F) :
    directionFactor (C0/t) (E*F) U W ≤ F * directionFactor C0 E U W := by
  have hp := zero_lt_one.trans_le ht
  have hf0 := zero_lt_one.trans_le hf
  have h := div_le_self hc.le ht
  unfold directionFactor
  calc
    _ ≤ F + C0^3 * (E*F) * U / W^2 := by gcongr
    _ = _ := by ring

theorem slice_factorization {C0 t Z U R B F N K J : ℝ}
    (hc : 0 < C0) (ht : 0 < t) (hz : 0 < Z)
    (hr : 0 < R) (hb : 0 < B) (hf : 0 < F) (hk : 0 ≤ K) (hj : 0 ≤ J) :
    ((C0/t)^2*Z)^(2/3 : ℝ) * (F*R)^(1/3 : ℝ) * (J*U^2)^(2/3 : ℝ) *
        (K*F*B)^(1/3 : ℝ) / (F^3*N) =
      (J^(2/3 : ℝ)*K^(1/3 : ℝ)) * t^(-(4:ℝ)/3) * F^(-(7:ℝ)/3) *
        ((C0^2*Z)^(2/3 : ℝ)*R^(1/3 : ℝ)*(U^2)^(2/3 : ℝ)*B^(1/3 : ℝ)/N) := by
  have hf' : F^(1/3 : ℝ)*F^(1/3 : ℝ)/F^3 = F^(-(7:ℝ)/3) := by
    rw [← Real.rpow_add hf, ← Real.rpow_natCast F 3, ← Real.rpow_sub hf]
    norm_num
  have ht' : ((C0/t)^2*Z)^(2/3 : ℝ) = (C0^2*Z)^(2/3 : ℝ)*t^(-(4:ℝ)/3) := by
    rw [div_pow, div_mul_eq_mul_div, Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    norm_num
  rw [ht', Real.mul_rpow hf.le hr.le, Real.mul_rpow hj (sq_nonneg _),
    Real.mul_rpow (by positivity) hb.le, Real.mul_rpow hk hf.le, ← hf']
  ring

theorem fixed_slice {ι : Type*} (I : Finset ℕ) (f f' : ℕ) (A B : Finset ℕ+)
    (J : ℕ+ × ℕ+ → Finset ι) (z : ∀ a, ι → Both a)
    {C0 V U W M b g E δ H Z t F K Kγ Kdir : ℝ}
    (hc : 0 < C0) (hv : 0 < V) (hu : 0 < U) (hw : 0 < W) (hm : 0 < M)
    (hb : 0 < b) (hg : 0 < g) (he : 0 < E) (hd : 0 < δ) (hh : 0 < H)
    (hz : Z = U^2/W) (hvz : V*H^2 = Z/g)
    (ht : 1 ≤ t) (hf : 1 ≤ F) (hff : F = (f:ℝ)*f')
    (hk : 0 ≤ K) (hγ : 0 ≤ Kγ) (hdir : 0 ≤ Kdir)
    (hn : ∀ a ∈ A ×ˢ B, norm32 (J a) (z a) ≤
      Kdir * ((C0/t)^2*Z)^(2/3 : ℝ) * (directionFactor (C0/t) (E*F) U W)^(1/3 : ℝ) *
        (gamma f f' a : ℝ)^(1/3 : ℝ))
    (hgamma : ∑ a ∈ A ×ˢ B, Real.sqrt (gamma f f' a) ≤ Kγ*U^2)
    (hsel : Real.sqrt (selectedMoment I A * selectedMoment I B) ≤
      K*F*baseMoment U M (b*g*δ*M^(-(6:ℝ)/7))) :
    paired I f f' A B J z / (((f:ℝ)*f')^3 * normalizer V U C0 H) ≤
      Kdir * (Kγ^(2/3 : ℝ)*K^(1/3 : ℝ)) * t^(-(4:ℝ)/3) * F^(-(7:ℝ)/3) *
        regular M C0 U W b g E δ := by
  have ht0 := zero_lt_one.trans_le ht
  have hf0 := zero_lt_one.trans_le hf
  have hz0 : 0 < Z := by rw [hz]; positivity
  have hr : 0 < directionFactor C0 E U W := by unfold directionFactor; positivity
  have hm0 : 0 < baseMoment U M (b*g*δ*M^(-(6:ℝ)/7)) := by unfold baseMoment; positivity
  have hn0 : 0 < normalizer V U C0 H := by unfold normalizer; positivity
  have hR := direction_inflate (W := W) hc ht he hu hf
  have hr0 : 0 < directionFactor (C0/t) (E*F) U W := by unfold directionFactor; positivity
  have hpair := ordered_pairs I f f' A B J z (by positivity) hn
  rw [← hff]
  apply le_trans (b := Kdir * (((C0/t)^2*Z)^(2/3 : ℝ) *
    (F*directionFactor C0 E U W)^(1/3 : ℝ) * (Kγ*U^2)^(2/3 : ℝ) *
    (K*F*baseMoment U M (b*g*δ*M^(-(6:ℝ)/7)))^(1/3 : ℝ) /
    (F^3*normalizer V U C0 H)))
  · rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply hpair.trans
    gcongr
  · rw [slice_factorization hc ht0 hz0 hr hm0 hf0 hk hγ, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (normalize_regular hc hv hu hw hm hb hg he hd hh hz hvz)
      (by positivity)

end PrimeGap37.PreRows
end
