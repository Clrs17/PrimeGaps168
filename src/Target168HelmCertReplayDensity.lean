import Target168HelmCertReplayTiny

section


/-! target168_helmcert_smalltail.md §§2–3. The physical occurrence count
is integer almost everywhere. This follows from the actual insertion
identity, with no lower cut imposed on the unmarked fragments. -/
open MeasureTheory
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config added)
variable {b c : ℝ}

theorem count_bound (hb : 0 < b) (X : Config) :
    count b X ≤ ENNReal.ofReal (1/b) * (X : Measure ℝ) Set.univ := by
  have hm : Measurable (fun _ : ℝ => ENNReal.ofReal (1/b)) := measurable_const
  have he : count b X ≤ ∫⁻ _ in Set.Ioi b, ENNReal.ofReal (1/b) ∂(X : Measure ℝ) :=
    setLIntegral_mono hm (fun _ hu => ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le hb (le_of_lt hu)))
  rw [setLIntegral_const] at he
  exact he.trans (mul_le_mul' le_rfl (measure_mono (Set.subset_univ _)))

theorem count_finite (hb : 0 < b) (X : Config) : count b X ≠ ∞ :=
  (lt_of_le_of_lt (count_bound hb X)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne

theorem count_length (hb : 0 < b) (X : Config) :
    (count b X).toReal ≤ length X / b := by
  have he := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (count_bound hb X)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (one_div_pos.mpr hb).le,one_div,mul_comm,
    ←div_eq_mul_inv] at he
  exact he

theorem level_length (hb : 0 < b) {X : Config} {k : ℕ} (hx : X ∈ level b k) :
    k * b ≤ length X := by
  have he := count_length hb X
  rw [show count b X = k from hx,ENNReal.toReal_natCast] at he
  exact (le_div_iff₀ hb).mp he

def gap (b : ℝ) (k : ℕ) := {X : Config | (k:ℝ≥0∞) < count b X ∧ count b X < (k:ℝ≥0∞)+1}

theorem gap_meas (b : ℝ) (k : ℕ) : MeasurableSet (gap b k) :=
  (measurableSet_lt measurable_const (count_meas b)).inter
    (measurableSet_lt (count_meas b) measurable_const)

theorem gap_zero (hb : 0 < b) (c : ℝ) (k : ℕ)
    (hh : ∀ u ∈ Set.Ioc b c, ∀ᵐ X ∂law c, added X u ∉ gap b k) :
    ∀ᵐ X ∂law c, X ∉ gap b k := by
  let G := (gap b k).indicator (1 : Config → ℝ≥0∞)
  have hm : Measurable G := measurable_const.indicator (gap_meas b k)
  have he : (∫⁻ X, count b X * G X ∂law c) = 0 := by
    rw [count_integral hb c hm]
    refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hq : (∫⁻ X, G (added X u) ∂law c) = 0 := by
      refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
      filter_upwards [hh u hu] with X hX
      exact Set.indicator_of_notMem hX _
    rw [hq,mul_zero]
  have hw := (lintegral_eq_zero_iff ((count_meas b).mul hm)).mp he
  filter_upwards [hw] with X hX
  intro hx
  change count b X * G X = 0 at hX
  have hg : G X = 1 := Set.indicator_of_mem hx _
  rw [hg,mul_one] at hX
  exact (lt_of_le_of_lt zero_le hx.1).ne' hX

theorem no_gap (hb : 0 < b) (c : ℝ) (k : ℕ) : ∀ᵐ X ∂law c, X ∉ gap b k := by
  induction k with
  | zero =>
    refine gap_zero hb c 0 fun u hu => ae_of_all _ fun X h => ?_
    have he := h.2
    rw [count_insert X hb hu.1,Nat.cast_zero,zero_add] at he
    exact he.not_ge le_add_self
  | succ k ih =>
    refine gap_zero hb c (k+1) fun u hu => ?_
    filter_upwards [ih] with X hX
    intro he
    apply hX
    simpa only [gap,Set.mem_ofPred_eq,count_insert X hb hu.1,Nat.cast_succ,
      ENNReal.add_lt_add_iff_right ENNReal.one_ne_top] using he

theorem all_levels (hb : 0 < b) (c : ℝ) : ∀ᵐ X ∂law c, X ∈ ⋃ k, level b k := by
  filter_upwards [ae_all_iff.mpr (no_gap hb c)] with X hX
  let k := ⌊(count b X).toReal⌋₊
  have hf := count_finite hb X
  have hl : (k:ℝ≥0∞) ≤ count b X := by
    rw [←ENNReal.toReal_le_toReal (by finiteness) hf,ENNReal.toReal_natCast]
    exact Nat.floor_le ENNReal.toReal_nonneg
  have hu : count b X < (k:ℝ≥0∞)+1 := by
    rw [←Nat.cast_succ,←ENNReal.toReal_lt_toReal hf (by finiteness),ENNReal.toReal_natCast,
      Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  exact Set.mem_iUnion.mpr ⟨k,le_antisymm (le_of_not_gt fun h => hX k ⟨h,hu⟩) hl⟩

theorem level_disjoint (b : ℝ) {i j : ℕ} (h : i ≠ j) : Disjoint (level b i) (level b j) := by
  refine Set.disjoint_left.mpr fun X hi hj => h ?_
  have he : (i:ℝ≥0∞) = j := Eq.trans (Eq.symm hi) hj
  exact_mod_cast he

theorem slice_sum (hb : 0 < b) (c : ℝ) (f : Response) :
    (∫⁻ X, f (read b X) ∂law c) = ∑' k, slice b c k f := by
  have he := lintegral_iUnion (μ:=law c) (level_meas b) (fun _ _ => level_disjoint b)
    (fun X => f (read b X))
  rw [Measure.restrict_eq_self_of_ae_mem (all_levels hb c)] at he
  exact he

#print axioms count_bound
#print axioms count_finite
#print axioms count_length
#print axioms level_length
#print axioms gap_meas
#print axioms gap_zero
#print axioms no_gap
#print axioms all_levels
#print axioms level_disjoint
#print axioms slice_sum
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §3. A column is the actual k-fold
Lebesgue integral in (b,c], before division by k!, including the whole
small-fragment profile. All marks remain distinct positions. -/
open MeasureTheory PrimeGap186 Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
abbrev Marks (k : ℕ) := Fin k → ℝ
def box (b c : ℝ) (k : ℕ) : Measure (Marks k) :=
  Measure.pi fun _ => volume.restrict (Set.Ioc b c)
def column (b c : ℝ) (k : ℕ) (f : Response) (t : ℝ) :=
  ∫⁻ y, (∏ i, price (y i)) *
    (profile b (t - ∑ i, y i) * f (t,t - ∑ i, y i)) ∂box b c k

variable {k : ℕ} {f : Response}
instance (b c : ℝ) (k : ℕ) : IsFiniteMeasure (box b c k) := by
  unfold box
  infer_instance

theorem cost_meas (k : ℕ) : Measurable (fun y : Marks k => ∏ i, price (y i)) :=
  Finset.measurable_fun_prod _ fun i _ => price_meas.comp (measurable_pi_apply i)

theorem sum_meas (k : ℕ) : Measurable (fun y : Marks k => ∑ i, y i) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i

theorem column_meas (b c : ℝ) (k : ℕ) (hf : Measurable f) :
    Measurable (column b c k f) := by
  have he : Measurable (fun z : ℝ × Marks k => z.1 - ∑ i, z.2 i) :=
    measurable_fst.sub ((sum_meas k).comp measurable_snd)
  exact Measurable.lintegral_prod_right' (((cost_meas k).comp measurable_snd).mul
    (((profile_meas b).comp he).mul (hf.comp (measurable_fst.prodMk he))))

theorem column_zero (b c : ℝ) (f : Response) (t : ℝ) :
    column b c 0 f t = profile b t * f (t,t) := by
  simp [column,box,Measure.pi_empty_univ]

theorem column_succ (b c : ℝ) (k : ℕ) (hf : Measurable f) (t : ℝ) :
    column b c (k+1) f t =
      ∫⁻ u in Set.Ioc b c, price u * column b c k (shift u f) (t-u) ∂volume := by
  let g : ℝ × Marks k → ℝ≥0∞ := fun z =>
    price z.1 * ((∏ i, price (z.2 i)) * (profile b (t - z.1 - ∑ i, z.2 i) *
      f (t,t - z.1 - ∑ i, z.2 i)))
  have hr : Measurable (fun z : ℝ × Marks k => t - z.1 - ∑ i, z.2 i) :=
    (measurable_const.sub measurable_fst).sub ((sum_meas k).comp measurable_snd)
  have hg : Measurable g := (price_meas.comp measurable_fst).mul
    (((cost_meas k).comp measurable_snd).mul
      (((profile_meas b).comp hr).mul (hf.comp (measurable_const.prodMk hr))))
  have he := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (k+1) => volume.restrict (Set.Ioc b c)) 0).lintegral_comp hg
  rw [lintegral_prod g hg.aemeasurable] at he
  refine Eq.trans (Eq.trans ?_ he) ?_
  · apply lintegral_congr
    intro y
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ,←sub_sub,mul_assoc]
    rfl
  apply lintegral_congr
  intro u
  have hu : price u ≠ ∞ := ENNReal.ofReal_ne_top
  rw [column,←lintegral_const_mul' _ _ hu]
  apply lintegral_congr
  intro y
  simp only [g,shift,sub_add_cancel]

theorem column_pair_meas (b c : ℝ) (k : ℕ) (hf : Measurable f) :
    Measurable (fun z : ℝ × ℝ => price z.1 * column b c k (shift z.1 f) (z.2-z.1)) := by
  let r : (ℝ × ℝ) × Marks k → ℝ := fun z => z.1.2-z.1.1 - ∑ i, z.2 i
  have hr : Measurable r :=
    (measurable_fst.snd.sub measurable_fst.fst).sub ((sum_meas k).comp measurable_snd)
  have hg : Measurable (fun z : (ℝ × ℝ) × Marks k =>
      (∏ i, price (z.2 i)) * (profile b (r z) * f (z.1.2,r z))) :=
    ((cost_meas k).comp measurable_snd).mul
      (((profile_meas b).comp hr).mul (hf.comp (measurable_fst.snd.prodMk hr)))
  simp only [column,shift,sub_add_cancel]
  exact (price_meas.comp measurable_fst).mul (Measurable.lintegral_prod_right' hg)

#print axioms cost_meas
#print axioms sum_meas
#print axioms column_meas
#print axioms column_zero
#print axioms column_succ
#print axioms column_pair_meas
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §3. From the zero level and
one-mark recursion to the k-fold physical density with its exact factorial. -/
open MeasureTheory PrimeGap186
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
variable {b c : ℝ} {f : Response}

theorem profile_neg (hb : 0 < b) {t : ℝ} (ht : t < 0) : profile b t = 0 := by
  rw [profile,dickmanRho_analytic.1 _ (div_neg_of_neg_of_pos ht hb),ENNReal.ofReal_zero]

theorem profile_le (b t : ℝ) : profile b t ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (dickmanRho_analytic.2.2.2.2.2.1 _).2

theorem base_density (hb : 0 < b) (hc : b ≤ c) (hf : Measurable f) :
    slice b c 0 f = ∫⁻ t, column b c 0 f t ∂volume := by
  rw [slice_zero hb hc hf,←lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro t
  rw [column_zero]
  by_cases ht : t ∈ Set.Ici (0:ℝ)
  · exact Set.indicator_of_mem ht _
  rw [Set.indicator_of_notMem ht,profile_neg hb (lt_of_not_ge ht),zero_mul]

theorem step_density (b c : ℝ) (k : ℕ) (hf : Measurable f) :
    (∫⁻ t, column b c (k+1) f t ∂volume) =
      ∫⁻ u in Set.Ioc b c, price u * (∫⁻ t, column b c k (shift u f) t ∂volume) ∂volume := by
  simp_rw [column_succ b c k hf]
  rw [←lintegral_lintegral_swap
    (f:=fun u t => price u * column b c k (shift u f) (t-u))
    (column_pair_meas b c k hf).aemeasurable]
  apply lintegral_congr
  intro u
  rw [lintegral_const_mul' _ _ (show price u ≠ ∞ from ENNReal.ofReal_ne_top),
    lintegral_sub_right_eq_self]

theorem factorial_density (hb : 0 < b) (hc : b ≤ c) (k : ℕ) (hf : Measurable f) :
    (k.factorial : ℝ≥0∞) * slice b c k f = ∫⁻ t, column b c k f t ∂volume := by
  induction k generalizing f with
  | zero => simpa only [Nat.factorial_zero,Nat.cast_one,one_mul] using base_density hb hc hf
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm _ (k.factorial : ℝ≥0∞),
      mul_assoc,slice_succ hb c k hf,step_density b c k hf,←lintegral_const_mul' _ _
        (ENNReal.natCast_ne_top k.factorial)]
    apply lintegral_congr
    intro u
    rw [←ih (shift_meas u hf),mul_left_comm]

theorem slice_density (hb : 0 < b) (hc : b ≤ c) (k : ℕ) (hf : Measurable f) :
    slice b c k f =
      (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ t, column b c k f t ∂volume := by
  have hk : (k.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [←factorial_density hb hc k hf,ENNReal.inv_mul_cancel_left hk (by finiteness)]

theorem complete_density (hb : 0 < b) (hc : b ≤ c) (hf : Measurable f) :
    (∫⁻ X, f (read b X) ∂law c) =
      ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ * ∫⁻ t, column b c k f t ∂volume := by
  rw [slice_sum hb c f]
  exact tsum_congr fun k => slice_density hb hc k hf

#print axioms PrimeGap186.dickmanRho_analytic
#print axioms profile_neg
#print axioms profile_le
#print axioms base_density
#print axioms step_density
#print axioms factorial_density
#print axioms slice_density
#print axioms complete_density
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §3. Integrate over the complete
physical cells of width .00020. The first cell includes a full interval.
The multiplier reads exactly the mass in (0,b] on the original sample. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
def step : ℝ := 0.00020
def cell (j : ℕ) := Set.Ico ((j:ℝ)*step) (((j:ℝ)+1)*step)
def tilt (θ : ℝ) : Response := fun z => ENNReal.ofReal (Real.exp (-θ*z.2))
def probe (j : ℕ) (θ : ℝ) : Response := {z : ℝ × ℝ | z.1 ∈ cell j}.indicator (tilt θ)
def density (b c θ : ℝ) (k : ℕ) (t : ℝ) :=
  (k.factorial : ℝ≥0∞)⁻¹ * column b c k (tilt θ) t
variable {b c : ℝ}

theorem tilt_meas (θ : ℝ) : Measurable (tilt θ) :=
  (measurable_const.mul measurable_snd).exp.ennreal_ofReal
theorem probe_meas (j : ℕ) (θ : ℝ) : Measurable (probe j θ) :=
  (tilt_meas θ).indicator (measurableSet_Ico.preimage measurable_fst)

theorem probe_on (j : ℕ) (θ t r : ℝ) (ht : t ∈ cell j) :
    probe j θ (t,r) = tilt θ (t,r) :=
  Set.indicator_of_mem (show (t,r) ∈ {z : ℝ × ℝ | z.1 ∈ cell j} from ht) _
theorem probe_off (j : ℕ) (θ t r : ℝ) (ht : t ∉ cell j) :
    probe j θ (t,r) = 0 :=
  Set.indicator_of_notMem (show (t,r) ∉ {z : ℝ × ℝ | z.1 ∈ cell j} from ht) _

theorem probe_column (b c : ℝ) (j : ℕ) (θ : ℝ) (k : ℕ) (t : ℝ) :
    column b c k (probe j θ) t = (cell j).indicator (column b c k (tilt θ)) t := by
  by_cases ht : t ∈ cell j
  · rw [Set.indicator_of_mem ht]
    simp only [column,probe_on _ _ _ _ ht]
  rw [Set.indicator_of_notMem ht]
  simp only [column,probe_off _ _ _ _ ht,mul_zero,lintegral_zero]

theorem density_zero (b c θ t : ℝ) :
    density b c θ 0 t = profile b t * ENNReal.ofReal (Real.exp (-θ*t)) := by
  rw [density,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,column_zero]
  rfl

theorem cell_slice (hb : 0 < b) (hc : b ≤ c) (j : ℕ) (θ : ℝ) (k : ℕ) :
    slice b c k (probe j θ) = ∫⁻ t in cell j, density b c θ k t ∂volume := by
  rw [slice_density hb hc k (probe_meas j θ)]
  simp_rw [probe_column]
  rw [lintegral_indicator (show MeasurableSet (cell j) from measurableSet_Ico)]
  exact (lintegral_const_mul _ (column_meas b c k (tilt_meas θ))).symm

theorem cell_vanish (hb : 0 < b) (c : ℝ) (j : ℕ) (θ : ℝ) (k : ℕ)
    (hk : ((j:ℝ)+1)*step ≤ k*b) : slice b c k (probe j θ) = 0 := by
  refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
  filter_upwards [ae_restrict_mem (level_meas b k)] with X hX
  exact probe_off j θ (length X) (small b X) (fun h => h.2.not_ge
    (hk.trans (level_length hb hX)))

theorem cell_total (hb : 0 < b) (hc : b ≤ c) (j : ℕ) (θ : ℝ) (K : ℕ)
    (hk : ((j:ℝ)+1)*step ≤ K*b) :
    (∫⁻ X, probe j θ (read b X) ∂law c) =
      ∑ k ∈ range K, ∫⁻ t in cell j, density b c θ k t ∂volume := by
  rw [slice_sum hb c _]
  refine (tsum_eq_sum (s:=range K) ?_).trans
    (sum_congr rfl fun k _ => cell_slice hb hc j θ k)
  intro k h
  have hK : K ≤ k := le_of_not_gt fun hh => h (mem_range.mpr hh)
  exact cell_vanish hb c j θ k
    (hk.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hb.le))

#print axioms tilt_meas
#print axioms probe_meas
#print axioms probe_on
#print axioms probe_off
#print axioms probe_column
#print axioms density_zero
#print axioms cell_slice
#print axioms cell_vanish
#print axioms cell_total
end
end PrimeGap37.Helmert.SmallTail

end
