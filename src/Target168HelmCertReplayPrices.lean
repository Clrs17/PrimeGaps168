import Target168HelmCertReplayCurve

section


/-! target168_helmcert_smalltail.md §9. The true single-mark bin fee
in the four marked physical bands. All 1422 labels of the program are
kept. A bin disjoint from (b,c] has zero cost. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
abbrev Label := Fin 1422
abbrev Codes (k : ℕ) := Fin k → Label
def lo (b : ℝ) (l : Label) := max b ((l.val:ℝ)*step)
def hi (l : Label) := min cap (((l.val:ℝ)+1)*step)
def rate (b : ℝ) (l : Label) : ℝ≥0∞ :=
  if lo b l < hi l then ENNReal.ofReal (Real.log (hi l/lo b l)) else 0
def item (l : Label) := (cell l.val).indicator price
def label (u : ℝ) : Label := ⟨min ⌊u/step⌋₊ 1421,by omega⟩
variable {b u : ℝ}

theorem item_meas (l : Label) : Measurable (item l) :=
  price_meas.indicator (cell_meas _)

theorem one_over {a z : ℝ} (ha : 0 < a) (hz : a < z) :
    (∫⁻ x in Set.Ioc a z, price x ∂volume) = ENNReal.ofReal (Real.log (z/a)) := by
  have hc : ContinuousOn (fun x : ℝ => 1/x) (Set.Icc a z) :=
    continuousOn_const.div continuousOn_id fun _ hx => (ha.trans_le hx.1).ne'
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioc a z)] (fun x : ℝ => 1/x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (one_div_pos.mpr (ha.trans hx.1)).le
  have he := ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hn
  rw [←intervalIntegral.integral_of_le hz.le,integral_one_div_of_pos ha (ha.trans hz)] at he
  exact he.symm

theorem item_rate (hb : 0 < b) (l : Label) :
    (∫⁻ u in Set.Ioc b cap, item l u ∂volume) = rate b l := by
  rw [item,lintegral_indicator (cell_meas _),cell,
    Measure.restrict_congr_set Ico_ae_eq_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    Set.Ioc_inter_Ioc,max_comm _ b,min_comm _ cap]
  change (∫⁻ u in Set.Ioc (lo b l) (hi l), price u ∂volume) = _
  by_cases h : lo b l < hi l
  · rw [rate,ite_eq_left h]
    exact one_over (hb.trans_le (le_max_left _ _)) h
  rw [rate,ite_eq_right h,Set.Ioc_eq_empty h,setLIntegral_empty]

theorem rate_zero {d : ℕ} (hd : b = d*step) {l : Label} (hl : l.val < d) :
    rate b l = 0 := by
  have he : ((l.val:ℝ)+1)*step ≤ b := by
    rw [hd]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) step_pos.le
  have hm : hi l ≤ lo b l := (min_le_right _ _).trans (he.trans (le_max_left _ _))
  rw [rate,ite_eq_right hm.not_gt]

theorem label_val (hu : u ≤ cap) : (label u).val = ⌊u/step⌋₊ := by
  have hm : u/step < (1422:ℕ) := by
    rw [div_lt_iff₀ step_pos]
    exact hu.trans_lt (by norm_num [cap,step])
  have ht : ⌊u/step⌋₊ < 1422 := (Nat.floor_lt' (by decide : 1422 ≠ 0)).mpr hm
  exact min_eq_left (Nat.le_of_lt_succ ht)

theorem label_mem (hu : u ≤ cap) (hp : 0 < u) :
    u ∈ cell (label u).val := by
  rw [cell,label_val hu]
  exact ⟨(le_div_iff₀ step_pos).mp (Nat.floor_le (div_pos hp step_pos).le),
    (div_lt_iff₀ step_pos).mp (Nat.lt_floor_add_one _)⟩

theorem item_label (hu : u ≤ cap) (hp : 0 < u) : item (label u) u = price u :=
  Set.indicator_of_mem (label_mem hu hp) _

#print axioms item_meas
#print axioms one_over
#print axioms item_rate
#print axioms rate_zero
#print axioms label_val
#print axioms label_mem
#print axioms item_label
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §9. The true sum of all marked
lengths is covered by a grade. The free remainder is tested before
relaxing the Dickman factor. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
def radix (d w : ℕ) := (1421 + 1421/d + w - 1)/w + 1421/d + 1
def grade (w r k : ℕ) := (r+k+w-1)/w
def ceilingAt (w g : ℕ) : ℝ := (w:ℝ)*g*step
def size {k : ℕ} (p : Codes k) := ∑ i, (p i).val
def tag {k : ℕ} (y : Marks k) : Codes k := fun i => label (y i)
def response (H : ℝ → ℝ≥0∞) (j : ℕ) : Response :=
  fun z => (cell j).indicator (fun t => H (t-z.2)) z.1

variable {b t : ℝ} {w j k d : ℕ} {y : Marks k}

theorem response_meas {H : ℝ → ℝ≥0∞} (hH : Measurable H) (j : ℕ) :
    Measurable (response H j) := by
  have he : response H j = {z : ℝ × ℝ | z.1 ∈ cell j}.indicator
      (fun z => H (z.1-z.2)) := by
    funext z
    by_cases h : z.1 ∈ cell j <;> simp [response,h]
  rw [he]
  exact (hH.comp (measurable_fst.sub measurable_snd)).indicator
    ((cell_meas j).preimage measurable_fst)

theorem response_on (H : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ∈ cell j) (s : ℝ) :
    response H j (t,t-s) = H s := by
  simp [response,ht]

theorem grade_le {r g : ℕ} (hw : 0 < w) :
    grade w r k ≤ g ↔ r+k ≤ w*g := by
  change (r+k) ⌈/⌉ w ≤ g ↔ _
  exact ceilDiv_le_iff_le_mul hw

theorem grade_radix {r : ℕ} (hw : 0 < w) (hj : j ≤ 1421) (hr : r ≤ j) (hk : k ≤ j/d) :
    grade w r k < radix d w := by
  have ht := Nat.div_le_div_right (c:=d) hj
  have ha := (grade_le (r:=1421) (k:=1421/d) hw).mp le_rfl
  have he := (grade_le (r:=r) (k:=k) hw).mpr
    ((Nat.add_le_add (hr.trans hj) (hk.trans ht)).trans ha)
  change grade w r k < grade w 1421 (1421/d) + 1421/d + 1
  omega

theorem marks_ae (b : ℝ) (k : ℕ) :
    ∀ᵐ y ∂box b cap k, ∀ i, y i ∈ Set.Ioc b cap :=
  ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin k =>
      (volume : Measure ℝ).restrict (Set.Ioc b cap)) i).ae
      (ae_restrict_mem measurableSet_Ioc)

theorem tag_bounds (hb : 0 < b) (hy : ∀ i, y i ∈ Set.Ioc b cap) :
    (size (tag y):ℝ)*step ≤ ∑ i, y i ∧
    (∑ i, y i) ≤ ((size (tag y):ℝ)+k)*step := by
  have hm (i : Fin k) := label_mem (hy i).2 (hb.trans (hy i).1)
  constructor
  · rw [size,Nat.cast_sum,sum_mul]
    exact sum_le_sum fun i _ => (hm i).1
  have he := sum_le_sum (s:=univ)
    (fun i _ => (hm i).2.le)
  rw [←sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at he
  rw [size,Nat.cast_sum]
  exact he

theorem tag_size (hb : 0 < b) (hy : ∀ i, y i ∈ Set.Ioc b cap)
    (ht : t ∈ cell j) (hs : (∑ i, y i) ≤ t) : size (tag y) ≤ j := by
  have he := lt_of_le_of_lt ((tag_bounds hb hy).1.trans hs) ht.2
  have hd : size (tag y) < j+1 := by
    exact_mod_cast (mul_lt_mul_iff_left₀ step_pos).mp he
  exact Nat.le_of_lt_succ hd

theorem tag_grade (hb : 0 < b) (hw : 0 < w) (hy : ∀ i, y i ∈ Set.Ioc b cap) :
    (∑ i, y i) ≤ ceilingAt w (grade w (size (tag y)) k) := by
  have he := (grade_le (r:=size (tag y)) (k:=k) hw).mp le_rfl
  exact (tag_bounds hb hy).2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) step_pos.le)

#print axioms response_meas
#print axioms response_on
#print axioms grade_le
#print axioms grade_radix
#print axioms marks_ae
#print axioms tag_bounds
#print axioms tag_size
#print axioms tag_grade
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §9. Dominating the exact physical
integrand by a positive sum over ordered vectors of the original bins. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
def items {k : ℕ} (p : Codes k) (y : Marks k) := ∏ i, item (p i) (y i)
def rates (b : ℝ) {k : ℕ} (p : Codes k) := ∏ i, rate b (p i)
def pay (H : ℝ → ℝ≥0∞) (w j k r : ℕ) : ℝ≥0∞ :=
  if r ≤ j then H (ceilingAt w (grade w r k)) else 0
def ordered (b : ℝ) (H : ℝ → ℝ≥0∞) (w j k : ℕ) :=
  ∑ p : Codes k, pay H w j k (size p) * rates b p
variable {b t : ℝ} {w j k : ℕ} {H : ℝ → ℝ≥0∞}

theorem items_meas {k : ℕ} (p : Codes k) : Measurable (items p) :=
  Finset.measurable_fun_prod _ fun i _ => (item_meas _).comp (measurable_pi_apply i)

theorem items_exact (hb : 0 < b) (p : Codes k) :
    (∫⁻ y, items p y ∂box b cap k) = rates b p := by
  induction k with
  | zero => simp [items,rates,box,Measure.pi_empty_univ]
  | succ k ih =>
    let a : Codes k := fun i => p i.succ
    let g : ℝ × Marks k → ℝ≥0∞ := fun z => item (p 0) z.1 * items a z.2
    have hg : Measurable g := ((item_meas (p 0)).comp measurable_fst).mul
      ((items_meas a).comp measurable_snd)
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) =>
      (volume : Measure ℝ).restrict (Set.Ioc b cap)) 0).lintegral_comp hg
    rw [lintegral_prod g hg.aemeasurable] at he
    refine Eq.trans (Eq.trans ?_ he) ?_
    · apply lintegral_congr
      intro y
      rw [items,Fin.prod_univ_succ]
      rfl
    have hw (u : ℝ) :
        (∫⁻ y, g (u,y) ∂box b cap k) = item (p 0) u * ∫⁻ y, items a y ∂box b cap k :=
      lintegral_const_mul (item (p 0) u) (items_meas a)
    change (∫⁻ u in Set.Ioc b cap, ∫⁻ y, g (u,y) ∂box b cap k ∂volume) = _
    simp_rw [hw]
    rw [lintegral_mul_const _ (item_meas _),item_rate hb,ih]
    conv_rhs => rw [rates,Fin.prod_univ_succ]
    rfl

theorem items_tag {y : Marks k} (hb : 0 < b) (hy : ∀ i, y i ∈ Set.Ioc b cap) :
    items (tag y) y = ∏ i, price (y i) :=
  prod_congr rfl fun i _ => item_label (hy i).2 (hb.trans (hy i).1)

theorem items_cover (hb : 0 < b) (hw : 0 < w) (ht : t ∈ cell j)
    (hH : Monotone H) {y : Marks k} (hy : ∀ i, y i ∈ Set.Ioc b cap) :
    (∏ i, price (y i)) * (profile b (t-∑ i, y i) * response H j (t,t-∑ i, y i)) ≤
    ∑ p : Codes k, pay H w j k (size p) * items p y := by
  by_cases hs : (∑ i, y i) ≤ t
  · refine le_trans ?_ (single_le_sum (f:=fun p : Codes k => pay H w j k (size p) * items p y)
      (fun _ _ => zero_le) (mem_univ (tag y)))
    rw [items_tag hb hy,pay,ite_eq_left (tag_size hb hy ht hs),response_on H ht,mul_comm _ (∏ i, price (y i))]
    exact mul_le_mul' le_rfl ((mul_le_mul' (profile_le _ _) (hH (tag_grade hb hw hy))).trans_eq
      (one_mul _))
  rw [profile_neg hb (sub_neg.mpr (lt_of_not_ge hs)),zero_mul,mul_zero]
  exact zero_le

theorem column_le (hb : 0 < b) (hw : 0 < w) (j k : ℕ) (hH : Monotone H) (t : ℝ) :
    column b cap k (response H j) t ≤ (cell j).indicator (fun _ => ordered b H w j k) t := by
  by_cases ht : t ∈ cell j
  · rw [Set.indicator_of_mem ht]
    refine le_trans (lintegral_mono_ae ((marks_ae b k).mono fun _ hy =>
      items_cover hb hw ht hH hy)) ?_
    have hm (p : Codes k) : Measurable (fun y => pay H w j k (size p) * items p y) :=
      measurable_const.mul (items_meas p)
    rw [lintegral_finsetSum _ (f:=fun p : Codes k => fun y =>
      pay H w j k (size p) * items p y) (fun p _ => hm p)]
    refine le_of_eq (sum_congr rfl fun p _ => ?_)
    rw [lintegral_const_mul _ (items_meas _),items_exact hb]
  simp [column,response,ht]

theorem fixed_order (hb : 0 < b) (hc : b ≤ cap) (hw : 0 < w) (j k : ℕ) (hH : Monotone H) :
    slice b cap k (response H j) ≤
      ENNReal.ofReal step * ((k.factorial:ℝ≥0∞)⁻¹ * ordered b H w j k) := by
  rw [slice_density hb hc k (response_meas hH.measurable j)]
  refine le_trans (mul_le_mul' le_rfl (lintegral_mono (column_le hb hw j k hH))) ?_
  rw [lintegral_indicator (cell_meas _),setLIntegral_const,cell_volume]
  exact le_of_eq (by ac_rfl)

#print axioms items_meas
#print axioms items_exact
#print axioms items_tag
#print axioms items_cover
#print axioms column_le
#print axioms fixed_order
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §9. The coefficients are ordinary
powers of the program's genuine single-mark polynomial. The k ordered
slots are summed before inserting 1/k!. -/
open Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
def A (b : ℝ) : Polynomial ℝ≥0∞ :=
  ∑ l : Label, Polynomial.monomial l.val (rate b l)
def coeff (b : ℝ) (k r : ℕ) := ((A b)^k).coeff r
variable {b : ℝ} {k d r : ℕ}

theorem mono_product (b : ℝ) (p : Codes k) (s : Finset (Fin k)) :
    (∏ i ∈ s, Polynomial.monomial (p i).val (rate b (p i))) =
      Polynomial.monomial (∑ i ∈ s, (p i).val) (∏ i ∈ s, rate b (p i)) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,prod_empty,Polynomial.monomial_zero_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi,ih,Polynomial.monomial_mul_monomial]

theorem expand (b : ℝ) (k : ℕ) :
    (A b)^k = ∑ p : Codes k, Polynomial.monomial (size p) (rates b p) := by
  have he : (A b)^k = ∏ _i : Fin k, ∑ l : Label, Polynomial.monomial l.val (rate b l) := by
    rw [prod_const,card_univ,Fintype.card_fin]
    rfl
  rw [he,Fintype.prod_sum (fun _ : Fin k => fun l : Label =>
    Polynomial.monomial l.val (rate b l))]
  exact sum_congr rfl fun p _ => mono_product b p univ

theorem coeff_sum (b : ℝ) (k r : ℕ) :
    coeff b k r = ∑ p : Codes k, if size p = r then rates b p else 0 := by
  rw [coeff,expand,Polynomial.finsetSum_coeff]
  exact sum_congr rfl fun _ _ => Polynomial.coeff_monomial

theorem min_size (hd : b = d*step) {p : Codes k} (hp : rates b p ≠ 0) :
    d*k ≤ size p := by
  have he (i : Fin k) : d ≤ (p i).val := by
    by_contra! h
    exact hp (prod_eq_zero (mem_univ i) (rate_zero hd h))
  have ha := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at ha
  exact ha

theorem coeff_zero (hd : b = d*step) (hr : r < d*k) : coeff b k r = 0 := by
  rw [coeff_sum]
  apply sum_eq_zero
  intro p _
  split
  · rename_i h
    exact by_contra fun hn => hr.not_ge ((min_size hd hn).trans_eq h)
  rfl

theorem ordered_eq (b : ℝ) (H : ℝ → ℝ≥0∞) (w j k : ℕ) :
    ordered b H w j k = ∑ r ∈ range (j+1), coeff b k r * H (ceilingAt w (grade w r k)) := by
  simp_rw [coeff_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  by_cases hr : size p ≤ j
  · rw [sum_eq_single_of_mem (size p) (mem_range.mpr (Nat.lt_succ_of_le hr)),
      pay,ite_eq_left hr,ite_eq_left rfl,mul_comm]
    intro r _ hn
    rw [ite_eq_right hn.symm,zero_mul]
  rw [pay,ite_eq_right hr,zero_mul]
  symm
  exact sum_eq_zero fun r hr' => by
    have h : size p ≠ r := fun h => hr (h.trans_le (Nat.le_of_lt_succ (mem_range.mp hr')))
    rw [ite_eq_right h,zero_mul]

#print axioms mono_product
#print axioms expand
#print axioms coeff_sum
#print axioms min_size
#print axioms coeff_zero
#print axioms ordered_eq
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §9 and target168_rough_tail.py.
The actual cap and height, order cutoff and grade radix are all kept.
A monotone test of the true large sum includes the two tail indicators
and the positive-mark test required on the erased axis. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
def byGrade (b : ℝ) (w j k g : ℕ) :=
  ∑ r ∈ range (j+1), if grade w r k = g then coeff b k r else 0
def C (b : ℝ) (d w j g : ℕ) :=
  ∑ k ∈ range (j/d+1), (k.factorial:ℝ≥0∞)⁻¹ * byGrade b w j k g
def tableValue (b : ℝ) (d w j : ℕ) (H : ℝ → ℝ≥0∞) :=
  ∑ g ∈ range (radix d w), C b d w j g * H (ceilingAt w g)
variable {b : ℝ} {d w j k : ℕ} {H : ℝ → ℝ≥0∞}

theorem byGrade_eq (b : ℝ) (H : ℝ → ℝ≥0∞) (hw : 0 < w) (hj : j ≤ 1421) (hk : k ≤ j/d) :
    (∑ g ∈ range (radix d w), byGrade b w j k g * H (ceilingAt w g)) =
      ordered b H w j k := by
  simp_rw [byGrade,sum_mul]
  rw [sum_comm,ordered_eq]
  refine sum_congr rfl fun r hr => ?_
  have hg := grade_radix hw hj (Nat.le_of_lt_succ (mem_range.mp hr)) hk
  rw [sum_eq_single_of_mem (grade w r k) (mem_range.mpr hg),ite_eq_left rfl]
  intro g _ hn
  rw [ite_eq_right hn.symm,zero_mul]

theorem table_eq (b : ℝ) (d : ℕ) (H : ℝ → ℝ≥0∞) (hw : 0 < w) (hj : j ≤ 1421) :
    tableValue b d w j H = ∑ k ∈ range (j/d+1), (k.factorial:ℝ≥0∞)⁻¹ * ordered b H w j k := by
  simp_rw [tableValue,C,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [←byGrade_eq b H hw hj (Nat.le_of_lt_succ (mem_range.mp hk)),mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem beyond_order (hd : b = d*step) (hd₀ : 0 < d) (hk : j/d < k) :
    ((j:ℝ)+1)*step ≤ k*b := by
  have hm := (Nat.div_lt_iff_lt_mul hd₀).mp hk
  rw [hd,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) step_pos.le

theorem response_vanish (hb : 0 < b) (hd : b = d*step) (hd₀ : 0 < d)
    (H : ℝ → ℝ≥0∞) (hk : j/d < k) :
    slice b cap k (response H j) = 0 := by
  refine Eq.trans (lintegral_congr_ae ?_) lintegral_zero
  filter_upwards [ae_restrict_mem (level_meas b k)] with X hX
  have ht : length X ∉ cell j := fun h =>
    h.2.not_ge ((beyond_order hd hd₀ hk).trans (level_length hb hX))
  simp [response,read,ht]

theorem response_integral (b : ℝ) (j : ℕ) (H : ℝ → ℝ≥0∞) :
    (∫⁻ X, response H j (read b X) ∂law cap) =
    ∫⁻ X in boxAt j, H (large b X) ∂law cap := by
  rw [←lintegral_indicator (boxAt_meas j)]
  apply lintegral_congr
  intro X
  by_cases hx : X ∈ boxAt j
  · rw [Set.indicator_of_mem hx,read,response,
      Set.indicator_of_mem (show length X ∈ cell j from hx)]
    have h : length X-small b X = large b X := by linarith only [pair_sum b X]
    rw [h]
  rw [Set.indicator_of_notMem hx,read,response,
    Set.indicator_of_notMem (show length X ∉ cell j from hx)]

theorem table_major (hb : 0 < b) (hc : b ≤ cap) (hd : b = d*step) (hd₀ : 0 < d)
    (hw : 0 < w) (hj : j ≤ 1421) (hH : Monotone H) :
    (∫⁻ X in boxAt j, H (large b X) ∂law cap) ≤ ENNReal.ofReal step * tableValue b d w j H := by
  rw [←response_integral,slice_sum hb cap,table_eq b d H hw hj,mul_sum]
  refine le_trans (le_of_eq (tsum_eq_sum (s:=range (j/d+1)) ?_))
    (sum_le_sum fun k _ => fixed_order hb hc hw j k hH)
  intro k hk
  exact response_vanish hb hd hd₀ H (lt_of_not_ge fun h => hk
    (mem_range.mpr (Nat.lt_succ_of_le h)))

#print axioms byGrade_eq
#print axioms table_eq
#print axioms beyond_order
#print axioms response_vanish
#print axioms response_integral
#print axioms table_major
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_rough_tail.py GATES, with units in millionths.
The physical mass estimate is instantiated at all four integer widths.
The grid threshold counts completed physical grades. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
abbrev Row := Fin 4
def cutD : Row → ℕ := ![235,165,90,45]
def cutW : Row → ℕ := ![34,29,28,28]
def cutT : Row → ℕ := ![178000,191900,212900,235400]
def cutB (p : Row) : ℝ := cutD p * step
def threshold (p : Row) : ℝ := cutT p / (1000000:ℝ)
def minimum (p : Row) := cutT p / (200*cutW p) + 1
def base (p : Row) := radix (cutD p) (cutW p)
def priceAt (p : Row) := C (cutB p) (cutD p) (cutW p)
def encoded (p : Row) (j g : ℕ) := base p*j+g

theorem cut_ok (p : Row) :
    0 < cutB p ∧ cutB p ≤ cap ∧ 0 < cutD p ∧ 0 < cutW p ∧ cap < threshold p := by
  fin_cases p <;> norm_num [cutB,cutD,cutW,cutT,step,cap,threshold]

theorem cut_values (p : Row) :
    cutB p = (![0.047,0.033,0.018,0.009] : Row → ℝ) p := by
  fin_cases p <;> norm_num [cutB,cutD,step]

theorem base_ok (p : Row) : 0 < minimum p ∧ minimum p < base p ∧ 1421/cutD p ≤ 37 := by
  fin_cases p <;> decide

theorem threshold_grade (p : Row) (g : ℕ) :
    threshold p < ceilingAt (cutW p) g ↔ minimum p ≤ g := by
  have hw := (cut_ok p).2.2.2.1
  have hd : 0 < 200 * cutW p := by positivity
  rw [minimum,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hd]
  have he : threshold p < ceilingAt (cutW p) g ↔
      (cutT p : ℝ) < (g:ℝ)*(200*cutW p) := by
    unfold threshold ceilingAt step
    constructor <;> intro h <;> linarith only [h]
  rw [he]
  norm_cast

theorem grade_pos (p : Row) (g : ℕ) : 0 < ceilingAt (cutW p) g ↔ 0 < g := by
  have hw : (0 : ℝ) < cutW p := by exact_mod_cast (cut_ok p).2.2.2.1
  rw [ceilingAt,mul_pos_iff_of_pos_right step_pos,mul_pos_iff_of_pos_left hw,Nat.cast_pos]

theorem actual_major (p : Row) {j : ℕ} (hj : j ≤ 1421) {H : ℝ → ℝ≥0∞} (hH : Monotone H) :
    (∫⁻ X in boxAt j, H (large (cutB p) X) ∂law cap) ≤
      ENNReal.ofReal step *
        ∑ g ∈ range (base p), priceAt p j g * H (ceilingAt (cutW p) g) := by
  obtain ⟨hb,hc,hd,hw,_⟩ := cut_ok p
  exact table_major hb hc (d:=cutD p) rfl hd hw hj hH

#print axioms cut_ok
#print axioms cut_values
#print axioms base_ok
#print axioms threshold_grade
#print axioms grade_pos
#print axioms actual_major
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_rough_tail.py Kronecker substitution. The total high
label of every nonzero term lies below the actual row radix. Terms
above total cell 1421 cannot enter a retained exponent. -/
open Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
variable {j g : ℕ} {p : Row}

theorem priced_term (h : priceAt p j g ≠ 0) :
    ∃ k ≤ j/cutD p, ∃ r ≤ j, grade (cutW p) r k = g ∧
      coeff (cutB p) k r ≠ 0 := by
  unfold priceAt C at h
  obtain ⟨k,hk,hn⟩ := exists_ne_zero_of_sum_ne_zero h
  have hw : byGrade (cutB p) (cutW p) j k g ≠ 0 := right_ne_zero_of_mul hn
  unfold byGrade at hw
  obtain ⟨r,hr,ha⟩ := exists_ne_zero_of_sum_ne_zero hw
  by_cases he : grade (cutW p) r k = g
  · rw [ite_eq_left he] at ha
    exact ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),r,Nat.le_of_lt_succ (mem_range.mp hr),he,ha⟩
  exact (ha (ite_eq_right he)).elim

theorem paid_length (h : priceAt p j g ≠ 0) :
    cutW p * g ≤ j + (cutW p + 1) * (j/cutD p) := by
  obtain ⟨k,hk,r,hr,rfl,ha⟩ := priced_term h
  by_cases hz : k = 0
  · subst k
    have he : r = 0 := by
      by_contra hn
      exact ha (by simp [coeff,Polynomial.coeff_one,hn])
    subst r
    have h₀ : grade (cutW p) 0 0 = 0 :=
      Nat.eq_zero_of_le_zero ((grade_le (cut_ok p).2.2.2.1).mpr (by simp))
    rw [h₀,mul_zero]
    exact Nat.zero_le _
  have hw : cutW p * grade (cutW p) r k ≤ r+k+cutW p-1 :=
    Nat.mul_div_le _ _
  have hp := Nat.mul_le_mul_left (cutW p) (show 1 ≤ k by omega)
  have hu := Nat.mul_le_mul_left (cutW p + 1) hk
  rw [Nat.add_mul,Nat.one_mul] at hu
  omega

theorem sum_grade {n : ℕ} (x y : Fin n → ℕ) (hx : (∑ i, x i) ≤ 1421)
    (hy : ∀ i, priceAt p (x i) (y i) ≠ 0) :
    (∑ i, y i) < base p := by
  have hd := (cut_ok p).2.2.1
  have hw := (cut_ok p).2.2.2.1
  have he := sum_le_sum (s:=univ) fun i _ => paid_length (hy i)
  rw [←mul_sum,sum_add_distrib,←mul_sum] at he
  have hm : ∑ i, x i / cutD p ≤ 1421 / cutD p := by
    rw [Nat.le_div_iff_mul_le hd,mul_comm,Finset.mul_sum]
    exact (sum_le_sum fun i _ => Nat.mul_div_le (x i) _).trans hx
  have hδ := (grade_le (r:=1421) (k:=1421/cutD p) hw).mp le_rfl
  change (∑ i, y i) < grade (cutW p) 1421 (1421/cutD p) + 1421/cutD p + 1
  apply Nat.lt_succ_of_le
  apply Nat.le_of_mul_le_mul_left _ hw
  rw [Nat.mul_add]
  refine he.trans ((Nat.add_le_add hx (Nat.mul_le_mul_left _ hm)).trans ?_)
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem pack_sum {n : ℕ} (p : Row) (x y : Fin n → ℕ) :
    (∑ i, encoded p (x i) (y i)) = base p * ∑ i, x i + ∑ i, y i := by
  simp only [encoded,sum_add_distrib,mul_sum]

theorem pack_exact {n : ℕ} (x y : Fin n → ℕ) (hx : (∑ i, x i) ≤ 1421)
    (hy : ∀ i, priceAt p (x i) (y i) ≠ 0) :
    (∑ i, encoded p (x i) (y i))/base p = ∑ i, x i ∧
    (∑ i, encoded p (x i) (y i))%base p = ∑ i, y i := by
  have hb := (base_ok p).1.trans (base_ok p).2.1
  have hr := sum_grade x y hx hy
  rw [pack_sum,add_comm, Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hr,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  exact ⟨rfl,rfl⟩

theorem pack_large {n : ℕ} (p : Row) (x y : Fin n → ℕ) (hx : 1421 < ∑ i, x i) :
    1422 * base p ≤ ∑ i, encoded p (x i) (y i) := by
  rw [pack_sum,mul_comm]
  exact le_trans (Nat.mul_le_mul_left (base p) hx) (Nat.le_add_right _ _)

#print axioms priced_term
#print axioms paid_length
#print axioms sum_grade
#print axioms pack_sum
#print axioms pack_exact
#print axioms pack_large
end
end PrimeGap37.Helmert.SmallTail

end
