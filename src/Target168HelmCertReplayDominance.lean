import Target168HelmCertReplayDensity

section


/-! target168_helmcert_smalltail.md §5. The second coordinate now
records the large prime mass T_b itself. Its insertion law uses the
weighted sample, so a selected appearance receives u/T_b exactly. -/
open MeasureTheory PrimeGap186
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config added added_coe fresh weighted Test)
def large (b : ℝ) (X : Config) : ℝ := (X : Measure ℝ).real (Set.Ioi b)
def pair (b : ℝ) (X : Config) : ℝ × ℝ := (small b X,large b X)
def part (b c : ℝ) (k : ℕ) (F : Response) :=
  ∫⁻ X in level b k, F (pair b X) ∂law c
def weightedTest (b : ℝ) (G : Config → ℝ≥0∞) : Test :=
  fun z => (Set.Ioi b).indicator (1 : ℝ → ℝ≥0∞) z.2 * G z.1
variable {b c u : ℝ} {F : Response} {G : Config → ℝ≥0∞}

theorem large_meas (b : ℝ) : Measurable (large b) :=
  ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe).ennreal_toReal
theorem pair_meas (b : ℝ) : Measurable (pair b) :=
  (small_meas b).prodMk (large_meas b)
theorem large_nonneg (b : ℝ) (X : Config) : 0 ≤ large b X := measureReal_nonneg

theorem large_coe (b : ℝ) (X : Config) :
    ENNReal.ofReal (large b X) = (X : Measure ℝ) (Set.Ioi b) :=
  ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem pair_sum (b : ℝ) (X : Config) : small b X + large b X = length X := by
  have he := measure_add_measure_compl (μ:=(X : Measure ℝ)) (measurableSet_Iic (a:=b))
  rw [Set.compl_Iic] at he
  exact (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)).symm.trans
    (congrArg ENNReal.toReal he)

theorem large_pos (hb : 0 < b) {k : ℕ} {X : Config} (hx : X ∈ level b (k+1)) :
    0 < large b X := by
  rw [←ENNReal.ofReal_pos,large_coe]
  exact pos_of_ne_zero fun h =>
    Set.disjoint_left.mp (level_disjoint b (Nat.succ_ne_zero k)) hx ((zero_iff hb X).mpr h)

theorem large_insert (X : Config) (hb : 0 < b) (hu : b < u) :
    large b (added X u) = large b X + u := by
  rw [large,large,Measure.real,Measure.real,added_coe,Measure.add_apply,Measure.smul_apply,
    Measure.dirac_apply_of_mem (show u ∈ Set.Ioi b from hu),smul_eq_mul,mul_one,
    ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (hb.trans hu).le]

theorem weightedTest_meas (b : ℝ) (hg : Measurable G) : Measurable (weightedTest b G) :=
  ((measurable_const.indicator measurableSet_Ioi).comp measurable_snd).mul
    (hg.comp measurable_fst)
theorem weighted_read (b : ℝ) (G : Config → ℝ≥0∞) (X : Config) :
    weighted (weightedTest b G) X = ENNReal.ofReal (large b X) * G X := by
  change (∫⁻ u, (Set.Ioi b).indicator (1 : ℝ → ℝ≥0∞) u * G X ∂(X : Measure ℝ)) = _
  rw [lintegral_mul_const (G X) (f:=(Set.Ioi b).indicator (1 : ℝ → ℝ≥0∞))
      (measurable_const.indicator measurableSet_Ioi),
    lintegral_indicator_one measurableSet_Ioi,large_coe]

theorem fresh_read (hb : 0 < b) (c : ℝ) (G : Config → ℝ≥0∞) (X : Config) :
    fresh c (weightedTest b G) X =
      ∫⁻ u in Set.Ioc b c, G (added X u) ∂volume := by
  have he : Set.Ioi b ∩ Set.Ioc 0 c = Set.Ioc b c := by
    ext u
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hb.trans h.1,h.2⟩⟩
  have h (u : ℝ) : weightedTest b G (added X u,u) =
      (Set.Ioi b).indicator (fun q => G (added X q)) u := by
    by_cases h : u ∈ Set.Ioi b <;> simp [weightedTest,h]
  unfold fresh
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,he]

theorem large_integral (hb : 0 < b) (c : ℝ) (hg : Measurable G) :
    (∫⁻ X, ENNReal.ofReal (large b X) * G X ∂law c) =
    ∫⁻ X, ∫⁻ u in Set.Ioc b c, G (added X u) ∂volume ∂law c := by
  have he := insert_law c (weightedTest_meas b hg)
  simp_rw [weighted_read,fresh_read hb] at he
  exact he

#print axioms large_meas
#print axioms pair_meas
#print axioms large_nonneg
#print axioms large_coe
#print axioms pair_sum
#print axioms large_pos
#print axioms large_insert
#print axioms weightedTest_meas
#print axioms weighted_read
#print axioms fresh_read
#print axioms large_integral
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §5. Size-biasing the large mass
converts the recursion to an operator without an occurrence factor k. -/
open MeasureTheory
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config added)
def fee (F : Response) : Response := fun z => price z.2 * F z
def jump (b c : ℝ) (F : Response) : Response := fun z =>
  ∫⁻ u in Set.Ioc b c, fee F (z.1,z.2+u) ∂volume
variable {b c : ℝ} {F : Response}

theorem fee_meas (hf : Measurable F) : Measurable (fee F) :=
  (price_meas.comp measurable_snd).mul hf
theorem jump_meas (b c : ℝ) (hf : Measurable F) : Measurable (jump b c F) :=
  Measurable.lintegral_prod_right' ((fee_meas hf).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)))

theorem part_zero (hb : 0 < b) (hc : b ≤ c) (hf : Measurable F) :
    part b c 0 F = ∫⁻ r in Set.Ici (0:ℝ), profile b r * F (r,0) ∂volume := by
  let g : Response := fun z => F (z.2,0)
  have hg : Measurable g := hf.comp (measurable_snd.prodMk measurable_const)
  refine Eq.trans ?_ (slice_zero hb hc hg)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (level_meas b 0)] with X hX
  have he : large b X = 0 := by
    rw [large,Measure.real,(zero_iff hb X).mp hX,ENNReal.toReal_zero]
  rw [pair,he]
  rfl

theorem part_paid (hb : 0 < b) (k : ℕ) (F : Response) (X : Config) :
    ENNReal.ofReal (large b X) * (level b (k+1)).indicator (fee F ∘ pair b) X =
      (level b (k+1)).indicator (F ∘ pair b) X := by
  by_cases hx : X ∈ level b (k+1)
  · have hp := large_pos hb hx
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,Function.comp_apply,fee,pair]
    change ENNReal.ofReal (large b X) *
      (ENNReal.ofReal (1/large b X) * F (pair b X)) = F (pair b X)
    rw [←mul_assoc,←ENNReal.ofReal_mul hp.le,mul_one_div_cancel hp.ne',
      ENNReal.ofReal_one,one_mul]
  simp [hx]

theorem part_moved (hb : 0 < b) (c : ℝ) (k : ℕ) (F : Response) (X : Config) :
    (∫⁻ u in Set.Ioc b c, (level b (k+1)).indicator (fee F ∘ pair b) (added X u) ∂volume) =
      (level b k).indicator (jump b c F ∘ pair b) X := by
  by_cases hx : X ∈ level b k
  · rw [Set.indicator_of_mem hx,Function.comp_apply,jump]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Set.indicator_of_mem ((level_insert X k hb hu.1).mpr hx),Function.comp_apply,pair,
      small_insert X hu.1,large_insert X hb hu.1]
    rfl
  rw [Set.indicator_of_notMem hx]
  refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact Set.indicator_of_notMem (mt (level_insert X k hb hu.1).mp hx) _

theorem part_succ (hb : 0 < b) (c : ℝ) (k : ℕ) (hf : Measurable F) :
    part b c (k+1) F = part b c k (jump b c F) := by
  have he := large_integral hb c
    (((fee_meas hf).comp (pair_meas b)).indicator (level_meas b (k+1)))
  simp_rw [part_paid hb,part_moved hb,lintegral_indicator (level_meas b _)] at he
  exact he

theorem part_sum (hb : 0 < b) (c : ℝ) (F : Response) :
    (∫⁻ X, F (pair b X) ∂law c) = ∑' k, part b c k F := by
  have he := lintegral_iUnion (μ:=law c) (level_meas b) (fun _ _ => level_disjoint b)
    (fun X => F (pair b X))
  rw [Measure.restrict_eq_self_of_ae_mem (all_levels hb c)] at he
  exact he

#print axioms fee_meas
#print axioms jump_meas
#print axioms part_zero
#print axioms part_paid
#print axioms part_moved
#print axioms part_succ
#print axioms part_sum
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §5. Exact triangle integral in
the physical coordinates s,u with w=s+u. The enlarged background starts
at zero, so each vertical section has length (w-b)₊. -/
open MeasureTheory
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
variable {g : ℝ → ℝ≥0∞}

theorem shift_Ioi (s b : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ u in Set.Ioi b, g (s+u) ∂volume) =
      ∫⁻ w in Set.Ioi (s+b), g w ∂volume := by
  rw [←lintegral_indicator measurableSet_Ioi,←lintegral_indicator measurableSet_Ioi,
    ←lintegral_add_left_eq_self ((Set.Ioi (s+b)).indicator g) s]
  apply lintegral_congr
  intro u
  by_cases hu : b < u
  · rw [Set.indicator_of_mem (show u ∈ Set.Ioi b from hu),
      Set.indicator_of_mem (show s+u ∈ Set.Ioi (s+b) from by exact add_lt_add_right hu _)]
  rw [Set.indicator_of_notMem (show u ∉ Set.Ioi b from hu),
    Set.indicator_of_notMem (show s+u ∉ Set.Ioi (s+b) from by simpa using hu)]

theorem inner_triangle (b w : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ s in Set.Ici (0:ℝ), (Set.Ioi (s+b)).indicator g w ∂volume) =
      ENNReal.ofReal (w-b) * g w := by
  have he (s : ℝ) : (Set.Ioi (s+b)).indicator g w =
      (Set.Iio (w-b)).indicator (fun _ => g w) s := by
    by_cases h : s < w-b
    · rw [Set.indicator_of_mem (show w ∈ Set.Ioi (s+b) from (lt_sub_iff_add_lt.mp h)),
        Set.indicator_of_mem (show s ∈ Set.Iio (w-b) from h)]
    rw [Set.indicator_of_notMem (show w ∉ Set.Ioi (s+b) from fun he => h (lt_sub_iff_add_lt.mpr he)),
      Set.indicator_of_notMem (show s ∉ Set.Iio (w-b) from h)]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    Set.inter_comm,Set.Ici_inter_Iio,setLIntegral_const,Real.volume_Ico,sub_zero,mul_comm]

theorem triangle_meas (b : ℝ) (hg : Measurable g) :
    Measurable (fun z : ℝ × ℝ => (Set.Ioi (z.1+b)).indicator g z.2) := by
  let A := {z : ℝ × ℝ | z.1+b < z.2}
  have ha : MeasurableSet A :=
    measurableSet_lt (measurable_fst.add_const b) measurable_snd
  have he : (fun z : ℝ × ℝ => (Set.Ioi (z.1+b)).indicator g z.2) = A.indicator (g ∘ Prod.snd) := by
    funext z
    by_cases h : z.1+b < z.2 <;> simp [A,h,Set.indicator]
  rw [he]
  exact (hg.comp measurable_snd).indicator ha

theorem triangle (b : ℝ) (hg : Measurable g) :
    (∫⁻ s in Set.Ici (0:ℝ), ∫⁻ u in Set.Ioi b, g (s+u) ∂volume ∂volume) =
      ∫⁻ w in Set.Ioi b, ENNReal.ofReal (w-b) * g w ∂volume := by
  simp_rw [shift_Ioi,←lintegral_indicator measurableSet_Ioi]
  rw [lintegral_lintegral_swap (f:=fun s w => (Set.Ioi (s+b)).indicator g w)
    (triangle_meas b hg).aemeasurable]
  apply lintegral_congr
  intro w
  rw [inner_triangle]
  by_cases h : w ∈ Set.Ioi b
  · rw [Set.indicator_of_mem h]
  rw [Set.indicator_of_notMem h,ENNReal.ofReal_eq_zero.mpr
    (sub_nonpos.mpr (not_lt.mp h)),zero_mul]

#print axioms shift_Ioi
#print axioms inner_triangle
#print axioms triangle_meas
#print axioms triangle
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §5. A uniform upper measure for
one physical band. The full zero atom is kept separately and the
nonempty sector has density at most 1/b. -/
open MeasureTheory
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
def major (b : ℝ) (F : Response) (r : ℝ) :=
  F (r,0) + price b * ∫⁻ s in Set.Ioi b, F (r,s) ∂volume
variable {F : Response} {b w : ℝ}

theorem major_meas (b : ℝ) (hf : Measurable F) : Measurable (major b F) :=
  (hf.comp (measurable_id.prodMk measurable_const)).add
    (measurable_const.mul (Measurable.lintegral_prod_right' hf))

theorem price_balance (hb : 0 < b) (hw : b < w) :
    price w + price b * (ENNReal.ofReal (w-b) * price w) = price b := by
  have hp := hb.trans hw
  unfold price
  rw [←ENNReal.ofReal_mul (sub_nonneg.mpr hw.le),
    ←ENNReal.ofReal_mul (one_div_pos.mpr hb).le,
    ←ENNReal.ofReal_add (one_div_pos.mpr hp).le
      (mul_nonneg (one_div_pos.mpr hb).le
        (mul_nonneg (sub_nonneg.mpr hw.le) (one_div_pos.mpr hp).le))]
  congr 1
  field_simp
  ring

theorem price_cancel (hb : 0 < b) (F : Response) (r : ℝ) (hw : b < w) :
    fee F (r,w) + price b * (ENNReal.ofReal (w-b) * fee F (r,w)) = price b * F (r,w) := by
  change price w * F (r,w) + price b * (ENNReal.ofReal (w-b) * (price w * F (r,w))) = _
  rw [←mul_assoc _ (price w),←mul_assoc (price b),←add_mul,price_balance hb hw]

theorem full_step (hb : 0 < b) (hf : Measurable F) (r : ℝ) :
    (∫⁻ u in Set.Ioi b, fee F (r,u) ∂volume) +
     price b * (∫⁻ s in Set.Ici (0:ℝ), ∫⁻ u in Set.Ioi b, fee F (r,s+u) ∂volume ∂volume) =
       price b * ∫⁻ s in Set.Ioi b, F (r,s) ∂volume := by
  have hm : Measurable (fun w => fee F (r,w)) := (fee_meas hf).comp measurable_prodMk_left
  have hp : price b ≠ ∞ := ENNReal.ofReal_ne_top
  rw [triangle b hm,←lintegral_const_mul' _ _ hp,←lintegral_const_mul' _ _ hp,
    ←lintegral_add_left hm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  exact price_cancel hb F r hw

theorem major_step (hb : 0 < b) (c : ℝ) (hf : Measurable F) (r : ℝ) :
    major b (jump b c F) r ≤ price b * ∫⁻ s in Set.Ioi b, F (r,s) ∂volume := by
  rw [major,←full_step hb hf r]
  refine add_le_add ?_ (mul_le_mul' le_rfl ?_)
  · simp only [jump,zero_add]
    exact lintegral_mono_set Set.Ioc_subset_Ioi_self
  refine le_trans (lintegral_mono_set
    (show Set.Ioi b ⊆ Set.Ici (0:ℝ) from fun s hs => (hb.trans hs).le)) ?_
  exact lintegral_mono fun s => lintegral_mono_set Set.Ioc_subset_Ioi_self

#print axioms major_meas
#print axioms price_balance
#print axioms price_cancel
#print axioms full_step
#print axioms major_step
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §5. The upper measure survives
the exact insertion of every possible occurrence and passage to the
unrestricted sum of all count levels. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
variable {b c : ℝ} {F : Response}

theorem partial_major (hb : 0 < b) (hc : b ≤ c) (K : ℕ) (hf : Measurable F) :
    (∑ k ∈ range K, part b c k F) ≤
    ∫⁻ r in Set.Ici (0:ℝ), profile b r * major b F r ∂volume := by
  induction K generalizing F with
  | zero => rw [range_zero,sum_empty]; exact zero_le
  | succ K ih =>
    rw [sum_range_succ',add_comm,part_zero hb hc hf]
    simp_rw [part_succ hb c _ hf]
    refine le_trans (add_le_add le_rfl (ih (jump_meas b c hf))) ?_
    refine le_trans (le_lintegral_add _ _) (lintegral_mono ?_)
    intro r
    dsimp only
    rw [←mul_add]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (major_step hb c hf r))

theorem joint_major (hb : 0 < b) (hc : b ≤ c) (hf : Measurable F) :
    (∫⁻ X, F (pair b X) ∂law c) ≤
    ∫⁻ r in Set.Ici (0:ℝ), profile b r * major b F r ∂volume := by
  rw [part_sum hb c,ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun K => partial_major hb hc K hf

theorem simple_major (hb : 0 < b) (hc : b ≤ c) (hf : Measurable F) :
    (∫⁻ X, F (pair b X) ∂law c) ≤ ∫⁻ r in Set.Ici (0:ℝ), major b F r ∂volume := by
  refine (joint_major hb hc hf).trans (lintegral_mono fun r => ?_)
  exact (mul_le_mul' (profile_le b r) le_rfl).trans_eq (one_mul _)

#print axioms partial_major
#print axioms joint_major
#print axioms simple_major
end
end PrimeGap37.Helmert.SmallTail

end
