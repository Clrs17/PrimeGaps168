import Target168PreRowsOrdered

/-! Exact normalization of the nondegenerate contribution. SY 80:1655--1663
and target168_periodfront_rows.md:64--75. δ denotes x to the second width. -/
noncomputable section
namespace PrimeGap37.PreRows

def syMoment (X M D : ℝ) := X^4*M^3 + X^3*M^6*(D⁻¹+(D/M)^6)
def baseMoment (U M B : ℝ) := U^2 * (U^2*M^3 + U*M^6*B)

theorem sy_to_base {U M F D B K : ℝ} (hu : 0 < U) (hm : 0 < M)
    (hf : 1 ≤ F) (hd : 0 < D) (hk : 1 ≤ K)
    (hc : D⁻¹+(D/M)^6 ≤ K*F*B) :
    syMoment (U/F) M D ≤ K * F * baseMoment U M B := by
  have hp : 0 < F := zero_lt_one.trans_le hf
  have hf' := div_le_self hu.le hf
  have hKF := one_le_mul_of_one_le_of_one_le hk hf
  have hK := zero_lt_one.trans_le hk
  have hcmp := le_mul_of_one_le_left (show 0 ≤ U^4*M^3 by positivity) hKF
  unfold syMoment
  calc
    _ ≤ U^4*M^3 + U^3*M^6*(K*F*B) := by gcongr
    _ ≤ K*F*(U^4*M^3) + U^3*M^6*(K*F*B) := add_le_add_left hcmp _
    _ = _ := by unfold baseMoment; ring

def directionFactor (C0 E U W : ℝ) := 1 + C0^3*E*U/W^2
def normalizer (V U C0 H : ℝ) := V * U^2 * C0^2 * H^2

theorem two_thirds {x : ℝ} (hx : 0 ≤ x) : x^(2/3 : ℝ) = (x^2)^(1/3 : ℝ) := by
  rw [← Real.rpow_natCast_mul hx]
  norm_num

theorem cube_root {x : ℝ} (hx : 0 ≤ x) : (x^3)^(1/3 : ℝ) = x := by
  rw [← Real.rpow_natCast_mul hx]
  norm_num

theorem moment_root {M B U : ℝ} (hm : 0 < M) (hb : 0 < B) (hu : 0 < U) :
    (M^3 + M^6*B/U)^(1/3 : ℝ) ≤ M + M^2 * (B/U)^(1/3 : ℝ) := by
  apply (Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num)
    (by norm_num)).trans_eq
  rw [cube_root hm.le, show M^6*B/U = (M^2)^3 * (B/U) by ring,
    Real.mul_rpow (by positivity) (by positivity), cube_root (sq_nonneg _)]

/-- Z=U²/W and VH²=Z/g. This uses the actual normalization VU²C₀²H²
of the collision trace, before the final square root. -/
theorem normalize_regular {C0 V U W M b g E δ H Z : ℝ}
    (hc : 0 < C0) (hv : 0 < V) (hu : 0 < U) (hw : 0 < W) (hm : 0 < M)
    (hb : 0 < b) (hg : 0 < g) (he : 0 < E) (hd : 0 < δ) (hh : 0 < H)
    (hz : Z = U^2/W) (hvz : V*H^2 = Z/g) :
    (C0^2*Z)^(2/3 : ℝ) * (directionFactor C0 E U W)^(1/3 : ℝ) *
      (U^2)^(2/3 : ℝ) * (baseMoment U M (b*g*δ*M^(-(6:ℝ)/7)))^(1/3 : ℝ) /
      normalizer V U C0 H ≤ regular M C0 U W b g E δ := by
  let B := b*g*δ*M^(-(6:ℝ)/7)
  let R := directionFactor C0 E U W
  let N := normalizer V U C0 H
  have hB : 0 < B := by unfold B; positivity
  have hR : 0 < R := by unfold R directionFactor; positivity
  have hn : 0 < N := by unfold N normalizer; positivity
  have hZ : 0 < Z := hz.symm ▸ (show 0 < U^2/W by positivity)
  have hbase : 0 < baseMoment U M B := by unfold baseMoment; positivity
  have hN : N = Z/g * U^2 * C0^2 := by rw [← hvz]; unfold N normalizer; ring
  have hbox : (C0^2*Z)^2 * R * (U^2)^2 * baseMoment U M B / N^3 =
      g^3 * (W/C0^2) * (M^3 + M^6*B/U) * R := by
    rw [hN, hz, baseMoment]
    field_simp
  change (C0^2*Z)^(2/3 : ℝ) * R^(1/3 : ℝ) * (U^2)^(2/3 : ℝ) *
      (baseMoment U M B)^(1/3 : ℝ) / N ≤ _
  have hroot : (N^3)^(1/3 : ℝ) = N := cube_root hn.le
  rw [two_thirds (by positivity), two_thirds (by positivity), ← hroot,
    ← Real.mul_rpow (by positivity) hR.le,
    ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) hbase.le,
    ← Real.div_rpow (by positivity) (by positivity), hbox,
    Real.mul_rpow (by positivity) hR.le,
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), cube_root hg.le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (moment_root hm hB hu) (by positivity)) (by positivity)

end PrimeGap37.PreRows
end
