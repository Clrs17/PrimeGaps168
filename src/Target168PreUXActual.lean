import Target168PreUXCell

/-! Actual crossed boxes through the B1 endpoint. The witness only
determines the scale and orientation. It does not create more copies
of any key or change the convolution. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert ExtY PreU GateAuditFrozen RoughChoice
open Helmert.Box (Owner)
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
variable {T : Test} {i : Owner} {e x b j k : ℕ} {l : Bool} {w : Witness}

theorem cell_data (hl : Legal T j k) (i : Owner) (e : ℕ) (l : Bool) :
    ∀ᶠ x : ℕ in atTop, ∀ w, active T i e l x w →
    validEighth x (markScale l x w) (restScale l x w) (1/2) 4 1 3
      (markedSide T e x w) (rest T e x w) := by
  filter_upwards [actual_head hl,panel_size hl i e,eventually_ge_atTop 168,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with x hf hr hx hlog
  intro w hw
  obtain ⟨h1,h2,h3,h4,_,hy,hy',hz,hz'⟩ := cell_range hl hx hw
  have hR : 4 ≤ resolution e x := le_trans (by norm_num) hr.1
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hsmall := Real.rpow_le_rpow_of_exponent_le hx1
    (show (1:ℝ)/8 ≤ height T by linarith [(height_range hl).1])
  have hm := hsmall.trans h3
  have hn := hsmall.trans h4
  have ha : markScale l x w * restScale l x w = M x w * N x w := by
    cases l
    · exact mul_comm _ _
    rfl
  refine ⟨h1.trans ha.ge,ha.le.trans h2,?_,?_,?_,?_⟩
  · cases l
    · exact hn
    exact hm
  · cases l
    · exact hm
    exact hn
  · exact slab_support hR hw.2.1 hy hy' (fun _ h =>
      head_axis hlog (decoded hw.1).1 hf h)
  exact slab_support hR hw.2.2.1 hz hz' (fun _ h => after_axis hlog h)

theorem uniform_cells (hl : Legal T j k) (i : Owner) (e : ℕ) (l : Bool) :
    UniformEighth (active T i e l) (markScale l) (restScale l)
      (markedSide T e) (rest T e) (1/2) 4 1 3 1 := by
  have hd := cell_data hl i e l
  refine ⟨by norm_num,by norm_num,by norm_num,hd,?_⟩
  intro A hA
  obtain ⟨K,hK,hs⟩ := residue_sw A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [hd,hs,panel_size hl i e,eventually_ge_atTop 168] with x hdata hsw hr hx
  intro w hw
  obtain ⟨_,hp,hm,hn,_,hf⟩ := hdata w hw
  have hx4 : (4:ℝ) ≤ x := by exact_mod_cast (show 4 ≤ x by omega)
  have h0 := Real.one_le_rpow (show (1:ℝ) ≤ x by linarith) (show (0:ℝ) ≤ 1/8 by norm_num)
  have hu : restScale l x w ≤ (x:ℝ)^2 := calc
    _ ≤ markScale l x w * restScale l x w :=
      le_mul_of_one_le_left (zero_le_one.trans (h0.trans hn)) (h0.trans hm)
    _ ≤ 4*x := hp
    _ ≤ (x:ℝ)^2 := by rw [sq]; gcongr
  have hR : 4 ≤ resolution e x := le_trans (by norm_num) hr.1
  have hz := (cell_range hl hx hw).2.2.2.2.2.2.2.2
  exact hsw _ hn hu (resolution e x) (decode w.key).1 (decode w.key).2.2
    (cutoff T x) hf (fun _ h => slab_ub hR hw.2.2.1 hz h)

theorem either_cells (hl : Legal T j k) (i : Owner) (e : ℕ) (l : Bool) :
    EitherEighth (active T i e l) M N (left T e l) (right T e l) (1/2) 4 1 3 1 := by
  cases l
  · exact Or.inr (uniform_cells hl i e false)
  exact Or.inl (uniform_cells hl i e true)

theorem b1_sizes (hl : Legal T j k) (i : Owner) (e : ℕ) (l : Bool) :
    BOneSize (active T i e l) N (ExtT.b1Sigma0 (RoughSchedule.read (actualRow T).2.1)) := by
  filter_upwards [eventually_ge_atTop 168] with x hx
  intro w hw
  have h := (cell_range hl hx hw).2.2.2
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hx1 (size_slack T)).trans h.1,h.2.1⟩

theorem crossing_b1 (hl : Legal T j k) (i : Owner) (e κ : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) col a →
      ∀ b ∈ allKeys T i x (resolution e x),
      (∑ q ∈ b1Moduli i j k x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (vals T x (resolution e x) b) q a|) ≤ D*x/(Real.log x)^(39+κ) := by
  obtain ⟨D,hD,hf⟩ := through_b1 hl (either_cells hl i e false) (b1_sizes hl i e false) κ
  obtain ⟨C,_,hg⟩ := through_b1 hl (either_cells hl i e true) (b1_sizes hl i e true) κ
  refine ⟨max D C,lt_max_of_lt_left hD,?_⟩
  filter_upwards [hf,hg,panel_size hl i e,eventually_ge_atTop 168] with x hd hc hr hx
  intro col a ha b hb
  obtain ⟨l,w,hw,rfl⟩ := witness_of_key hb
  have hlog := Real.log_pos (show (1:ℝ) < x by exact_mod_cast (show 1 < x by omega))
  have hcv := cell_conv hr.1 hx hw
  cases l
  · refine (hd i col a ha w hw _ _ hcv).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left D C)
      (Nat.cast_nonneg _)) (by positivity)
  refine (hc i col a ha w hw _ _ hcv).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right D C)
    (Nat.cast_nonneg _)) (by positivity)

#print axioms cell_data
#print axioms uniform_cells
#print axioms either_cells
#print axioms b1_sizes
#print axioms crossing_b1
end PrimeGap37.PreUX
