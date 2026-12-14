import Target168PreSLive

/-! Bilinear §1, stopping §§2–3. Transfer the exact PreUX common
single-crossing keys to high_separated. Use the actual orientation of
the SW leg and true shorter length N. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Outer
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
variable {T : Test} {j k : ℕ}

theorem boosted (hl : Legal T j k) (i : Owner) (e : ℕ) (l : Bool) :
    Uniform (active T i e l) (markScale l) (restScale l)
      (markedSide T e) (rest T e) (1/2) 4 1 3 1 := by
  have u := uniform_cells hl i e l
  refine ⟨u.lower,u.upper,u.bound,?_,u.sw⟩
  filter_upwards [u.data,eventually_ge_atTop 168] with x hd hx
  intro w hw
  obtain ⟨h1,h2,_,_,h5,h6⟩ := hd w hw
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hsmall := Real.rpow_le_rpow_of_exponent_le hx1
    (show (0.3:ℝ) ≤ height T by linarith [(height_range hl).1])
  obtain ⟨_,_,hm,hn,_⟩ := cell_range hl hx hw
  refine ⟨h1,h2,?_,?_,h5,h6⟩
  · cases l
    · exact hsmall.trans hn
    exact hsmall.trans hm
  · cases l
    · exact hsmall.trans hm
    exact hsmall.trans hn

theorem crossing_side (hl : Legal T j k) (i : Owner) (e : ℕ) (l : Bool) :
    EitherSide (active T i e l) M N (left T e l) (right T e l) (1/2) 4 1 3 1 := by
  cases l
  · exact Or.inr (boosted hl i e false)
  exact Or.inl (boosted hl i e true)

theorem crossing_keys (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j k) (i : Owner) (e κ : ℕ) (l : Bool) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) col a →
      ∀ w, active T i e l x w →
      (∑ q ∈ PreX.aboveB1 i j k x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (vals T x (resolution e x) w.key) q a|) ≤ D*x/(Real.log x)^(39+κ) := by
  obtain ⟨D,hD,h⟩ := high_separated hDK (crossing_side hl i e l) κ
  refine ⟨D,hD,?_⟩
  filter_upwards [h,panel_size hl i e,eventually_ge_atTop 168] with x hd hr hx
  intro col a ha w hw
  obtain ⟨_,_,_,hn,hN,_⟩ := cell_range hl hx hw
  have hx1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx0 := zero_lt_one.trans hx1
  have hp := (Real.rpow_pos_of_pos hx0 _).trans_le hn
  have hγ := (Real.le_logb_iff_rpow_le hx1 hp).mpr hn
  have hγ' := (Real.logb_le_iff_le_rpow hx1 hp).mpr hN
  rw [height_row] at hγ
  exact hd T i j k hl col a ha w hw (Real.logb x (N x w))
    (Real.rpow_logb hx0 hx1.ne' hp).symm (by linarith only [hγ])
    (by linarith only [hγ']) _ _ (cell_conv hr.1 hx hw)

theorem crossing_high (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j k) (i : Owner) (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (ω : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) ω a →
    PreX.crossingCost T i x (resolution e x) a (PreX.aboveB1 i j k x) ≤
        C*x/(Real.log x)^39 := by
  obtain ⟨D,hD,hf⟩ := crossing_keys hDK hl i e (precision e) false
  obtain ⟨C,_,hg⟩ := crossing_keys hDK hl i e (precision e) true
  refine ⟨max D C,lt_max_of_lt_left hD,?_⟩
  filter_upwards [hf,hg,panel_size hl i e,eventually_gt_atTop 1] with x hd hc hr hx
  intro col a ha
  have hlog := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)
  have hkey (b : ℕ) (hb : b ∈ allKeys T i x (resolution e x)) :
      (∑ q ∈ PreX.aboveB1 i j k x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (vals T x (resolution e x) b) q a|) ≤ max D C*x/(Real.log x)^(39+precision e) := by
    obtain ⟨l,w,hw,rfl⟩ := witness_of_key hb
    cases l
    · exact (hd col a ha w hw).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left D C) (Nat.cast_nonneg _)) (by positivity))
    exact (hc col a ha w hw).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right D C) (Nat.cast_nonneg _)) (by positivity))
  refine (sum_le_sum hkey).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hr.2 (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

#print axioms PreUX.uniform_cells
#print axioms PreUX.cell_conv
#print axioms boosted
#print axioms crossing_side
#print axioms crossing_keys
#print axioms crossing_high
end PrimeGap37.PreS
end
