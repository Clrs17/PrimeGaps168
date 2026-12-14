import Target168HelmCertReplayPrices

section


/-! target168_helmcert_smalltail.md §9.1. The actual field law restricted
to a physical cell with arbitrary labels. All sums keep owner order. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)

abbrev Slots (n : ℕ) := Fin n → ℕ
abbrev Grades (p : Row) (n : ℕ) := Fin n → Fin (base p)
variable {n : ℕ}
def sector (x : Slots n) := Set.pi Set.univ fun i => boxAt (x i)
def gridLaw (x : Slots n) : Measure (Fin n → Config) :=
  Measure.pi fun i => (law cap).restrict (boxAt (x i))
instance (x : Slots n) : IsFiniteMeasure (gridLaw x) := by unfold gridLaw; infer_instance
def jointTail (p : Row) (U : Fin n → Config) : ℝ := ∑ i, large (cutB p) (U i)
def integrated (p : Row) (x : Slots n) (H : ℝ → ℝ≥0∞) :=
  ∫⁻ U, H (jointTail p U) ∂gridLaw x
def packedCost (p : Row) (x : Slots n) (e : Grades p n) :=
  ∏ i, priceAt p (x i) (e i).val
def totalGrade (p : Row) (e : Grades p n) := ∑ i, (e i).val
def boundary (p : Row) (e : Grades p n) := ceilingAt (cutW p) (totalGrade p e)
def bill (p : Row) (x : Slots n) (H : ℝ → ℝ≥0∞) :=
  ∑ e : Grades p n, packedCost p x e * H (boundary p e)

theorem sector_meas (x : Slots n) : MeasurableSet (sector x) :=
  MeasurableSet.univ_pi fun _ => boxAt_meas _
theorem gridLaw_eq (x : Slots n) : (fieldLaw n).restrict (sector x) = gridLaw x :=
  Measure.restrict_pi_pi (fun _ => law cap) (fun i => boxAt (x i))
theorem jointTail_meas (p : Row) : Measurable (@jointTail n p) :=
  Finset.measurable_fun_sum _ fun i _ => (large_meas _).comp (measurable_pi_apply i)
theorem ceilingAt_add (p : Row) (u v : ℕ) :
    ceilingAt (cutW p) (u+v) = ceilingAt (cutW p) u + ceilingAt (cutW p) v := by
  unfold ceilingAt
  rw [Nat.cast_add,mul_add,add_mul]
theorem one_upper (p : Row) {j : ℕ} (hj : j ≤ 1421) {H : ℝ → ℝ≥0∞} (hH : Monotone H) :
    (∫⁻ X in boxAt j, H (large (cutB p) X) ∂law cap) ≤
      ENNReal.ofReal step *
        ∑ a : Fin (base p), priceAt p j a.val * H (ceilingAt (cutW p) a.val) := by
  refine (actual_major p hj hH).trans_eq ?_
  rw [←Fin.sum_univ_eq_sum_range]
theorem integrated_empty (p : Row) (x : Slots 0) (H : ℝ → ℝ≥0∞) :
    integrated p x H = H 0 := by
  simp [integrated,jointTail,gridLaw,Measure.pi_empty_univ]
theorem bill_empty (p : Row) (x : Slots 0) (H : ℝ → ℝ≥0∞) :
    bill p x H = H 0 := by
  simp [bill,packedCost,boundary,ceilingAt,totalGrade,Grades]

#print axioms sector_meas
#print axioms gridLaw_eq
#print axioms jointTail_meas
#print axioms ceilingAt_add
#print axioms one_upper
#print axioms integrated_empty
#print axioms bill_empty
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §9.1. Selection of a real physical
axis in the 37-fold law, including the erased coordinate. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)

variable {n : ℕ}
def leave {α : Type} (i : Fin (n+1)) (x : Fin (n+1) → α) : Fin n → α :=
  fun j => x (i.succAbove j)
def splitIntegral (p : Row) (x : Slots n) (j : ℕ) (F : ℝ → ℝ → ℝ≥0∞) :=
  ∫⁻ X in boxAt j, integrated p x (F (large (cutB p) X)) ∂law cap

theorem jointTail_leave (p : Row) (i : Fin (n+1)) (U : Fin (n+1) → Config) :
    jointTail p U = large (cutB p) (U i) + jointTail p (leave i U) :=
  Fin.sum_univ_succAbove (fun a => large (cutB p) (U a)) i

theorem grid_split (p : Row) (x : Slots (n+1)) (i : Fin (n+1))
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) :
    (∫⁻ U, F (large (cutB p) (U i)) (jointTail p (leave i U)) ∂gridLaw x) =
      splitIntegral p (leave i x) (x i) F := by
  let g : Config × (Fin n → Config) → ℝ≥0∞ :=
    fun z => F (large (cutB p) z.1) (jointTail p z.2)
  have hg : Measurable g := hF.comp
    (((large_meas _).comp measurable_fst).prodMk ((jointTail_meas _).comp measurable_snd))
  have he := (measurePreserving_piFinSuccAbove
    (fun a => (law cap).restrict (boxAt (x a))) i).lintegral_comp hg
  rw [lintegral_prod g hg.aemeasurable] at he
  exact he

theorem integrated_split (p : Row) (x : Slots (n+1)) (i : Fin (n+1))
    {H : ℝ → ℝ≥0∞} (hH : Monotone H) :
    integrated p x H = splitIntegral p (leave i x) (x i) (fun v t => H (v+t)) := by
  have hm : Measurable (Function.uncurry (fun v t : ℝ => H (v+t))) :=
    hH.measurable.comp (measurable_fst.add measurable_snd)
  rw [←grid_split p x i _ hm]
  exact lintegral_congr fun U => congrArg H (jointTail_leave p i U)

theorem costs_cons (p : Row) (x : Slots (n+1)) (a : Fin (base p)) (e : Grades p n) :
    packedCost p x (Fin.cons a e) =
      priceAt p (x 0) a.val * packedCost p (leave 0 x) e := by
  rw [packedCost,Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  rfl

theorem boundary_cons (p : Row) (a : Fin (base p)) (e : Grades p n) :
    boundary p (Fin.cons a e) = ceilingAt (cutW p) a.val + boundary p e := by
  rw [boundary,totalGrade,Fin.sum_univ_succ,Fin.cons_zero,ceilingAt_add]
  simp only [Fin.cons_succ]
  rfl

#print axioms jointTail_leave
#print axioms grid_split
#print axioms integrated_split
#print axioms costs_cons
#print axioms boundary_cons
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §9.1. Two monotonicity steps in
the true fibre. The cost can impose positivity on the selected axis. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)

variable {n : ℕ}

def splitBill (p : Row) (x : Slots n) (j : ℕ) (F : ℝ → ℝ → ℝ≥0∞) :=
  ∑ e : Grades p n, packedCost p x e *
    ∑ a : Fin (base p), priceAt p j a.val * F (ceilingAt (cutW p) a.val) (boundary p e)

theorem bill_split (p : Row) (x : Slots (n+1)) (H : ℝ → ℝ≥0∞) :
    bill p x H = splitBill p (leave 0 x) (x 0) (fun v t => H (v+t)) := by
  have he := (Fin.consEquiv (fun _ : Fin (n+1) => Fin (base p))).sum_comp
    (fun e => packedCost p x e * H (boundary p e))
  rw [Fintype.sum_prod_type,sum_comm] at he
  rw [bill,←he,splitBill]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change packedCost p x (Fin.cons a e) * H (boundary p (Fin.cons a e)) = _
  rw [costs_cons,boundary_cons,mul_comm (priceAt p (x 0) a.val),mul_assoc]

theorem bill_integral (p : Row) (x : Slots n) {j : ℕ} (hj : j ≤ 1421)
    (F : ℝ → ℝ → ℝ≥0∞) (hm : ∀ t, Monotone (fun v => F v t)) :
    (∫⁻ X in boxAt j, bill p x (F (large (cutB p) X)) ∂law cap) ≤
      ENNReal.ofReal step * splitBill p x j F := by
  have hF (e : Grades p n) :
      Measurable (fun X => F (large (cutB p) X) (boundary p e)) :=
    (hm _).measurable.comp (large_meas _)
  unfold bill splitBill
  rw [lintegral_finsetSum univ (f:=fun e : Grades p n => fun X =>
      packedCost p x e * F (large (cutB p) X) (boundary p e))
      (fun e _ => measurable_const.mul (hF e)),mul_sum]
  apply sum_le_sum
  intro e _
  rw [lintegral_const_mul _ (hF e),mul_left_comm]
  exact mul_le_mul' le_rfl (one_upper p hj (hm (boundary p e)))

theorem split_upper_of_row (p : Row) (x : Slots n) {j : ℕ} (hj : j ≤ 1421)
    (F : ℝ → ℝ → ℝ≥0∞) (hv : ∀ t, Monotone (fun v => F v t))
    (ht : ∀ v, Monotone (F v))
    (ih : ∀ H, Monotone H → integrated p x H ≤ ENNReal.ofReal step ^ n * bill p x H) :
    splitIntegral p x j F ≤ ENNReal.ofReal step ^ (n+1) * splitBill p x j F := by
  have hm : Measurable (fun X => bill p x (F (large (cutB p) X))) :=
    Finset.measurable_fun_sum _ fun e _ =>
      measurable_const.mul ((hv (boundary p e)).measurable.comp (large_meas _))
  refine (lintegral_mono (fun X => ih _ (ht (large (cutB p) X)))).trans ?_
  rw [lintegral_const_mul _ hm,pow_succ,mul_assoc]
  exact mul_le_mul' le_rfl (bill_integral p x hj F hv)

#print axioms bill_split
#print axioms bill_integral
#print axioms split_upper_of_row
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §9.1. The unnormalised measure
of a large-label event in the full and retained sectors. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)

variable {n : ℕ}
def hits (p : Row) (s : ℝ) : ℝ≥0∞ := if threshold p < s then 1 else 0
def overCut (p : Row) (x : Slots n) : Set (Fin n → Config) :=
  sector x ∩ {U | threshold p < jointTail p U}
def gradeBill (p : Row) (x : Slots n) :=
  ∑ e : Grades p n, if minimum p ≤ totalGrade p e then packedCost p x e else 0

theorem integrated_le (p : Row) (x : Slots n) (hx : ∀ i, x i ≤ 1421) (H : ℝ → ℝ≥0∞)
    (hH : Monotone H) :
    integrated p x H ≤ ENNReal.ofReal step ^ n * bill p x H := by
  induction n generalizing H with
  | zero => rw [integrated_empty,bill_empty,pow_zero,one_mul]
  | succ n ih =>
    rw [integrated_split p x 0 hH,bill_split]
    exact split_upper_of_row p (leave 0 x) (hx 0) _
      (fun _ _ _ h => hH (add_le_add h le_rfl))
      (fun _ _ _ h => hH (add_le_add le_rfl h))
      (ih (leave 0 x) fun j => hx (Fin.succ j))

theorem hits_mono (p : Row) : Monotone (hits p) := by
  intro s t h
  by_cases hs : threshold p < s
  · rw [hits,hits,ite_eq_left hs,ite_eq_left (hs.trans_le h)]
  rw [hits,ite_eq_right hs]
  exact zero_le

theorem hits_bill (p : Row) (x : Slots n) : bill p x (hits p) = gradeBill p x := by
  simp only [bill,gradeBill,boundary,hits,threshold_grade,mul_ite,mul_zero,mul_one]

theorem over_meas (p : Row) (x : Slots n) : MeasurableSet (overCut p x) :=
  (sector_meas x).inter (measurableSet_lt measurable_const (jointTail_meas p))

theorem over_value (p : Row) (x : Slots n) :
    fieldLaw n (overCut p x) = integrated p x (hits p) := by
  have hm : MeasurableSet {U : Fin n → Config | threshold p < jointTail p U} :=
    measurableSet_lt measurable_const (jointTail_meas p)
  rw [overCut,Set.inter_comm,←Measure.restrict_apply hm,gridLaw_eq,←lintegral_indicator_one hm]
  exact lintegral_congr fun U => by simp only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,hits]

theorem over_price (p : Row) (x : Slots n) (hx : ∀ i, x i ≤ 1421) :
    fieldLaw n (overCut p x) ≤ ENNReal.ofReal step ^ n * gradeBill p x := by
  rw [over_value,←hits_bill]
  exact integrated_le p x hx _ (hits_mono p)

theorem over_support (p : Row) (x : Slots n) (hx : ∑ i, x i ≤ 1421) :
    fieldLaw n (overCut p x) ≤ ENNReal.ofReal step ^ n * gradeBill p x :=
  over_price p x fun i => le_trans (single_le_sum (f:=x)
    (fun _ _ => Nat.zero_le _) (mem_univ i)) hx

#print axioms integrated_le
#print axioms hits_mono
#print axioms hits_bill
#print axioms over_meas
#print axioms over_value
#print axioms over_price
#print axioms over_support
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §9.1. The additional K event imposes
a positive large tail on the omitted position, even if W is reached already. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)

variable {n : ℕ}
def plusHits (p : Row) (v t : ℝ) : ℝ≥0∞ :=
  if 0 < v ∧ threshold p < v+t then 1 else 0
def firstLabel (p : Row) (g : ℕ) := max 1 (minimum p - g)
def suffixPrice (p : Row) (j f : ℕ) :=
  ∑ a : Fin (base p), if f ≤ a.val then priceAt p j a.val else 0
def positivePrice (p : Row) (x : Slots n) (j : ℕ) :=
  ∑ e : Grades p n, packedCost p x e * suffixPrice p j (firstLabel p (totalGrade p e))

theorem plusHits_iff (p : Row) (a g : ℕ) :
    (0 < ceilingAt (cutW p) a ∧
      threshold p < ceilingAt (cutW p) a + ceilingAt (cutW p) g) ↔ firstLabel p g ≤ a := by
  rw [grade_pos,←ceilingAt_add,threshold_grade,firstLabel,max_le_iff]
  omega

theorem plusHits_mono (p : Row) {v w s t : ℝ} (hv : v ≤ w) (hs : s ≤ t) :
    plusHits p v s ≤ plusHits p w t := by
  by_cases ha : 0 < v ∧ threshold p < v+s
  · have hb := And.intro (ha.1.trans_le hv) (ha.2.trans_le (add_le_add hv hs))
    rw [plusHits,plusHits,ite_eq_left ha,ite_eq_left hb]
  rw [plusHits,ite_eq_right ha]
  exact zero_le

theorem plusHits_meas (p : Row) : Measurable (Function.uncurry (plusHits p)) :=
  Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))
    measurable_const measurable_const

theorem positive_bill (p : Row) (x : Slots n) (j : ℕ) :
    splitBill p x j (plusHits p) = positivePrice p x j := by
  simp only [splitBill,boundary,positivePrice,suffixPrice,plusHits,plusHits_iff,
    mul_ite,mul_zero,mul_one]

theorem positive_le (p : Row) (x : Slots n) (hx : ∀ i, x i ≤ 1421) {j : ℕ} (hj : j ≤ 1421) :
    splitIntegral p x j (plusHits p) ≤ ENNReal.ofReal step ^ (n+1) * positivePrice p x j := by
  rw [←positive_bill]
  exact split_upper_of_row p x hj _
    (fun _ _ _ h => plusHits_mono p h le_rfl)
    (fun _ _ _ h => plusHits_mono p le_rfl h)
    (integrated_le p x hx)

#print axioms plusHits_iff
#print axioms plusHits_mono
#print axioms plusHits_meas
#print axioms positive_bill
#print axioms positive_le
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §9.1. Literal positive-label fibre
in the original 37 laws. Owners are separated by Fin.succAbove. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)

variable {n : ℕ}

def erasedOver (p : Row) (x : Slots (n+1)) (i : Fin (n+1)) :
    Set (Fin (n+1) → Config) :=
  sector x ∩ {U | 0 < large (cutB p) (U i) ∧ threshold p < jointTail p U}
def restoreCell (i : Fin (n+1)) (x : Slots n) (j : ℕ) : Slots (n+1) :=
  Fin.insertNth i j x

theorem erased_over_meas (p : Row) (x : Slots (n+1)) (i : Fin (n+1)) :
    MeasurableSet (erasedOver p x i) :=
  (sector_meas x).inter
    ((measurableSet_lt measurable_const ((large_meas _).comp (measurable_pi_apply i))).inter
      (measurableSet_lt measurable_const (jointTail_meas _)))

theorem erased_over_value (p : Row) (x : Slots (n+1)) (i : Fin (n+1)) :
    fieldLaw (n+1) (erasedOver p x i) = splitIntegral p (leave i x) (x i) (plusHits p) := by
  have hm : MeasurableSet {U : Fin (n+1) → Config |
      0 < large (cutB p) (U i) ∧ threshold p < jointTail p U} :=
    (measurableSet_lt measurable_const ((large_meas _).comp (measurable_pi_apply i))).inter
      (measurableSet_lt measurable_const (jointTail_meas _))
  rw [erasedOver,Set.inter_comm,←Measure.restrict_apply hm,gridLaw_eq,
    ←lintegral_indicator_one hm,←grid_split p x i _ (plusHits_meas p)]
  apply lintegral_congr
  intro U
  simp only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,plusHits,jointTail_leave p i U]

theorem leave_restore (i : Fin (n+1)) (x : Slots n) (j : ℕ) :
    leave i (restoreCell i x j) = x := by
  funext a
  simp [leave,restoreCell]

theorem at_restore (i : Fin (n+1)) (x : Slots n) (j : ℕ) :
    restoreCell i x j i = j := by simp [restoreCell]

theorem restore_total (i : Fin (n+1)) (x : Slots n) (j : ℕ) :
    (∑ a, restoreCell i x j a) = j + ∑ a, x a := by
  rw [Fin.sum_univ_succAbove _ i,at_restore]
  simp [restoreCell]

theorem erased_over_le (p : Row) (x : Slots n) (i : Fin (n+1)) (j : ℕ)
    (hx : ∀ a, x a ≤ 1421) (hj : j ≤ 1421) :
    fieldLaw (n+1) (erasedOver p (restoreCell i x j) i) ≤
      ENNReal.ofReal step ^ (n+1) * positivePrice p x j := by
  rw [erased_over_value,leave_restore,at_restore]
  exact positive_le p x hx hj

#print axioms erased_over_meas
#print axioms erased_over_value
#print axioms leave_restore
#print axioms at_restore
#print axioms restore_total
#print axioms erased_over_le
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_rough_tail.py Z. The erased cell index accumulates
in increasing order. Its required grade accumulates in reverse order. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)

variable {n : ℕ}
def zTable (p : Row) (y f : ℕ) :=
  ∑ j ∈ range (y+1), suffixPrice p j f
def prefixBill (p : Row) (x : Slots n) :=
  ∑ e : Grades p n, packedCost p x e *
    zTable p (1421 - ∑ a, x a) (firstLabel p (totalGrade p e))

theorem below_cost (p : Row) {j g : ℕ} (hj : j < cutD p) (hg : 0 < g) :
    priceAt p j g = 0 := by
  by_contra h
  obtain ⟨k,hk,r,_,he,ha⟩ := priced_term h
  rw [Nat.div_eq_of_lt hj] at hk
  obtain rfl := Nat.eq_zero_of_le_zero hk
  have hr : r = 0 := by
    by_contra hn
    exact ha (by simp [coeff,Polynomial.coeff_one,hn])
  subst r
  have hz := (grade_le (r:=0) (k:=0) (w:=cutW p) (g:=0) (cut_ok p).2.2.2.1).mpr (by simp)
  omega

theorem suffix_zero (p : Row) {j f : ℕ} (hj : j < cutD p) (hf : 0 < f) :
    suffixPrice p j f = 0 := by
  refine sum_eq_zero fun a _ => ?_
  split
  · rename_i h
    exact below_cost p hj (hf.trans_le h)
  rfl

theorem zTable_zero (p : Row) {y f : ℕ} (hy : y < cutD p) (hf : 0 < f) :
    zTable p y f = 0 :=
  sum_eq_zero fun _ hj => suffix_zero p ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt hy) hf

theorem prefix_zero (p : Row) (x : Slots n) (hx : 1421 - (∑ a, x a) < cutD p) :
    prefixBill p x = 0 := by
  refine sum_eq_zero fun e _ => ?_
  rw [zTable_zero p hx (show 0 < firstLabel p (totalGrade p e) from
    lt_of_lt_of_le Nat.one_pos (le_max_left _ _)),mul_zero]

theorem prefix_price (p : Row) (x : Slots n) :
    (∑ j ∈ range (1421 - (∑ a, x a) + 1), positivePrice p x j) = prefixBill p x := by
  unfold positivePrice prefixBill zTable
  rw [sum_comm]
  simp only [mul_sum]

theorem prefix_bound (p : Row) (x : Slots n) (i : Fin (n+1)) (hx : ∑ a, x a ≤ 1421) :
    (∑ j ∈ range (1421 - (∑ a, x a) + 1),
      fieldLaw (n+1) (erasedOver p (restoreCell i x j) i)) ≤
      ENNReal.ofReal step ^ (n+1) * prefixBill p x := by
  have h : ∀ a, x a ≤ 1421 := fun a => le_trans (single_le_sum (f:=x)
    (fun _ _ => Nat.zero_le _) (mem_univ a)) hx
  rw [←prefix_price,mul_sum]
  refine sum_le_sum fun j hj => erased_over_le p x i j h ?_
  have he := mem_range.mp hj
  omega

#print axioms below_cost
#print axioms suffix_zero
#print axioms zTable_zero
#print axioms prefix_zero
#print axioms prefix_price
#print axioms prefix_bound
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §10. Single-family nine-slot witness
on the physical grid, retaining each possible marked position. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

abbrev Slot := Fin 9
abbrev Entries := Slot → ℕ → ℝ
abbrev IntegerTable := Slot → ℕ → ℤ
def scaled (p : IntegerTable) : Entries := fun l j => (p l j : ℝ) / 2^42
variable {k : ℕ}
def active (l : Slot) (a i : Fin k) : Slot := if i = a then l else 0
def line (p : Entries) (l : Slot) (a : Fin k) (x : Slots k) :=
  ∏ i, p (active l a i) (x i)
def row (p : Entries) (l : Slot) (x : Slots k) := ∑ a, line p l a x
def trialAt (p θ : Entries) (x : Slots k) := ∑ l, θ l (∑ i, x i) * row p l x
def pureRow (p : Entries) (x : Slots k) := ∏ i, p 0 (x i)

theorem line_value (p : Entries) (l : Slot) (a : Fin k) (x : Slots k) :
    line p l a x = p l (x a) * ∏ i ∈ univ.erase a, p 0 (x i) := by
  rw [line,←mul_prod_erase _ _ (mem_univ a)]
  simp only [active,ite_true]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [ite_eq_right (mem_erase.mp hi).1]

theorem mother_value (p θ : IntegerTable) (x : Slots 37) :
    trialAt (scaled p) (scaled θ) x =
      ∑ l, ((θ l (∑ i, x i) : ℝ)/2^42) *
        ∑ a, ((p l (x a) : ℝ)/2^42) *
          ∏ i ∈ univ.erase a, ((p 0 (x i) : ℝ)/2^42) := by
  simp only [trialAt,row,line_value,scaled]

theorem row_zero (p : Entries) (x : Slots k) : row p 0 x = (k:ℝ) * pureRow p x := by
  simp [row,line,active,pureRow]

theorem line_restored (p : Entries) (l : Slot) (i : Fin (k+1)) (x : Slots k) (j : ℕ) :
    line p l i (restoreCell i x j) = p l j * pureRow p x := by
  rw [line,Fin.prod_univ_succAbove _ i]
  simp [active,restoreCell,pureRow,Fin.succAbove_ne]

theorem line_retained (p : Entries) (l : Slot) (i : Fin (k+1)) (x : Slots k) (j : ℕ)
    (a : Fin k) :
    line p l (i.succAbove a) (restoreCell i x j) = p 0 j * line p l a x := by
  rw [line,Fin.prod_univ_succAbove _ i]
  simp [active,restoreCell,line,(Fin.succAbove_ne i a).symm]

theorem row_restore (p : Entries) (l : Slot) (i : Fin (k+1)) (x : Slots k) (j : ℕ) :
    row p l (restoreCell i x j) = p l j * pureRow p x + p 0 j * row p l x := by
  rw [row,Fin.sum_univ_succAbove _ i,line_restored,row,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun a _ => line_retained p l i x j a)

#print axioms line_value
#print axioms mother_value
#print axioms row_zero
#print axioms line_restored
#print axioms line_retained
#print axioms row_restore
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_base.md §2. Physical one-axis erasure,
including the one in 37 labels carried by the omitted index. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

def erasedPart (p θ : Entries) (j y : ℕ) := ∑ l, p l j * θ l (y+j)
def localRows (p θ : Entries) (j : ℕ) (l : Slot) (y : ℕ) :=
  p 0 j * θ l (y+j) + if l = 0 then erasedPart p θ j y / 36 else 0
def erasedRows (p θ : Entries) : Entries := fun l y =>
  ∑ j ∈ range (1421-y+1), mass j * localRows p θ j l y
def realFibre (p θ : Entries) (i : Fin 37) (x : Slots 36) :=
  ∑ j ∈ range (1421-(∑ a, x a)+1),
    (law cap).real (boxAt j) * trialAt p θ (restoreCell i x j)

theorem restored_value (p θ : Entries) (i : Fin 37) (x : Slots 36) (j : ℕ) :
    trialAt p θ (restoreCell i x j) =
      erasedPart p θ j (∑ a, x a) * pureRow p x +
      ∑ l, p 0 j * θ l ((∑ a, x a)+j) * row p l x := by
  simp only [trialAt,restore_total,row_restore,erasedPart,sum_mul,←sum_add_distrib,
    add_comm j (∑ a, x a)]
  exact sum_congr rfl fun _ _ => by ring

theorem local_rows (p θ : Entries) (i : Fin 37) (x : Slots 36) (j : ℕ) :
    trialAt p θ (restoreCell i x j) = trialAt p (localRows p θ j) x := by
  rw [restored_value,trialAt]
  simp only [localRows,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,
    ite_true,row_zero]
  norm_num
  ring

theorem real_fibre (p θ : Entries) (i : Fin 37) (x : Slots 36) :
    realFibre p θ i x = step * trialAt p (erasedRows p θ) x := by
  unfold realFibre
  conv_rhs =>
    rw [trialAt]
    simp only [erasedRows,sum_mul]
    rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hu : j ≤ 1421 := by have := mem_range.mp hj; omega
  rw [mass_exact hu,local_rows,trialAt,mul_assoc,mul_sum]
  simp only [mul_assoc]

#print axioms restored_value
#print axioms local_rows
#print axioms real_fibre
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §10.1. The two types of
single-axis coefficients, with the actual integer label encoding. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

abbrev Mode := Option Row
def width : Mode → ℕ
  | none => 1
  | some p => base p
def unitMass : Mode → ℕ → ℕ → ℝ
  | none, j, _ => mass j
  | some p, j, g => (priceAt p j g).toReal
abbrev Mark (u : Mode) := Label × Fin (width u)
abbrev Pattern (u : Mode) (k : ℕ) := Fin k → Mark u
variable {k : ℕ} {u : Mode}
def labelAt (u : Mode) (z : Pattern u k) : Slots k := fun i => (z i).1.val
def costAt (u : Mode) (z : Pattern u k) : Slots k := fun i => (z i).2.val
def stamp (u : Mode) (a : Mark u) := width u * a.1.val + a.2.val
def amount (u : Mode) (a : Mark u) := unitMass u a.1.val a.2.val
def stamped (u : Mode) (z : Pattern u k) := ∑ i, stamp u (z i)
def volumeAt (u : Mode) (z : Pattern u k) := ∏ i, amount u (z i)
def cells (u : Mode) (z : Pattern u k) := ∑ i, labelAt u z i
def grades (u : Mode) (z : Pattern u k) := ∑ i, costAt u z i

theorem width_pos (u : Mode) : 0 < width u := by
  cases u with
  | none => exact Nat.one_pos
  | some p => exact (base_ok p).1.trans (base_ok p).2.1

theorem amount_nonneg (u : Mode) (a : Mark u) : 0 ≤ amount u a := by
  cases u with
  | none => exact (mass_bounds (j:=a.1.val) (Nat.le_of_lt_succ a.1.isLt)).1
  | some _ => exact ENNReal.toReal_nonneg

theorem volumeAt_nonneg (u : Mode) (z : Pattern u k) : 0 ≤ volumeAt u z :=
  prod_nonneg fun _ _ => amount_nonneg _ _

theorem stamped_eq (u : Mode) (z : Pattern u k) :
    stamped u z = width u * cells u z + grades u z := by
  simp only [stamped,cells,grades,stamp,labelAt,costAt,sum_add_distrib,mul_sum]

theorem grades_width (u : Mode) (z : Pattern u k) (hx : cells u z ≤ 1421)
    (hv : volumeAt u z ≠ 0) : grades u z < width u := by
  cases u with
  | none =>
    have h (i : Fin k) : costAt none z i = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (z i).2.isLt)
    simp [grades,h,width]
  | some p =>
    apply sum_grade (p:=p) (labelAt (some p) z) (costAt (some p) z) hx
    intro i he
    have hz : amount (some p) (z i) = 0 := by
      change (priceAt p (labelAt (some p) z i) (costAt (some p) z i)).toReal = 0
      rw [he,ENNReal.toReal_zero]
    exact hv (prod_eq_zero (mem_univ i) hz)

theorem stamped_iff (u : Mode) (z : Pattern u k) (hv : volumeAt u z ≠ 0)
    {y g : ℕ} (hy : y ≤ 1421) (hg : g < width u) :
    stamped u z = width u*y+g ↔ cells u z = y ∧ grades u z = g := by
  rw [stamped_eq]
  have hb := width_pos u
  constructor
  · intro h
    have hx : cells u z ≤ y := by
      by_contra! ho
      have hh := Nat.mul_le_mul_left (width u) ho
      rw [Nat.mul_succ] at hh
      omega
    have he := grades_width u z (hx.trans hy) hv
    have ha := congrArg (· / width u) h
    rw [add_comm _ (grades u z),add_comm _ g,Nat.add_mul_div_left _ _ hb,
      Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hg,Nat.div_eq_of_lt he,zero_add,zero_add] at ha
    exact ⟨ha,by rw [ha] at h; omega⟩
  rintro ⟨h,hg'⟩
  rw [h,hg']

#print axioms width_pos
#print axioms amount_nonneg
#print axioms volumeAt_nonneg
#print axioms stamped_eq
#print axioms grades_width
#print axioms stamped_iff
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_base.md §2 and target168_rough_tail.py poly.
The actual real Gram entries, before insertion of total-cell weights. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

open Polynomial
variable {k : ℕ}
def P (u : Mode) (p : Entries) (l t : Slot) : Polynomial ℝ :=
  ∑ a : Mark u, Polynomial.monomial (stamp u a)
    (amount u a * p l a.1.val * p t a.1.val)
def same (u : Mode) (p : Entries) (k : ℕ) (l t : Slot) :=
  P u p l t * P u p 0 0 ^ (k-1)
def different (u : Mode) (p : Entries) (k : ℕ) (l t : Slot) :=
  P u p l 0 * P u p 0 t * P u p 0 0 ^ (k-2)
def G (u : Mode) (p : Entries) (k : ℕ) (l t : Slot) :=
  same u p k l t + (k-1) • different u p k l t
def two (u : Mode) (p : Entries) (l t : Slot) (a d : Fin k) :=
  ∏ i, P u p (active l a i) (active t d i)

theorem mono_prod (f : Fin k → ℕ) (v : Fin k → ℝ) (s : Finset (Fin k)) :
    (∏ i ∈ s, Polynomial.monomial (f i) (v i)) =
    Polynomial.monomial (∑ i ∈ s, f i) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,prod_empty,Polynomial.monomial_zero_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi,ih,Polynomial.monomial_mul_monomial]

theorem two_expand (u : Mode) (p : Entries) (l t : Slot) (a d : Fin k) :
    two u p l t a d = ∑ z : Pattern u k, Polynomial.monomial (stamped u z)
      (volumeAt u z * line p l a (labelAt u z) * line p t d (labelAt u z)) := by
  unfold two P
  rw [Fintype.prod_sum (fun i => fun v : Mark u => Polynomial.monomial (stamp u v)
    (amount u v * p (active l a i) v.1.val * p (active t d i) v.1.val))]
  refine sum_congr rfl fun z _ => ?_
  simp only [stamped,volumeAt,line,labelAt,←prod_mul_distrib]
  exact mono_prod _ _ univ

theorem p_symm (u : Mode) (p : Entries) (l t : Slot) :
    P u p l t = P u p t l := by
  refine sum_congr rfl fun a _ => ?_
  rw [mul_right_comm]

theorem two_same (u : Mode) (p : Entries) (l t : Slot) (a : Fin k) :
    two u p l t a a = same u p k l t := by
  unfold two same
  generalize P u p = V
  rw [←mul_prod_erase _ _ (mem_univ a)]
  have he :
      (∏ i ∈ univ.erase a, V (active l a i) (active t a i)) =
        ∏ _i ∈ univ.erase a, V 0 0 := by
    refine prod_congr rfl fun i hi => ?_
    simp [active,(mem_erase.mp hi).1]
  rw [he,prod_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]
  simp [active]

theorem two_different (u : Mode) (p : Entries) (l t : Slot) {a d : Fin k} (h : d ≠ a) :
    two u p l t a d = different u p k l t := by
  have hd := mem_erase.mpr (And.intro h (mem_univ d))
  unfold two different
  generalize P u p = V
  rw [←mul_prod_erase _ _ (mem_univ a),←mul_prod_erase _ _ hd]
  have he :
      (∏ i ∈ (univ.erase a).erase d, V (active l a i) (active t d i)) =
        ∏ _i ∈ (univ.erase a).erase d, V 0 0 := by
    refine prod_congr rfl fun i hi => ?_
    simp [active,(mem_erase.mp hi).1,(mem_erase.mp (mem_erase.mp hi).2).1]
  rw [he,prod_const,card_erase_of_mem hd,card_erase_of_mem (mem_univ a),
    card_univ,Fintype.card_fin,Nat.sub_sub]
  simp [active,h,Ne.symm h,mul_assoc]

#print axioms mono_prod
#print axioms two_expand
#print axioms p_symm
#print axioms two_same
#print axioms two_different
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §10.1. The first marked position
retains its full multiplicity k. No entrywise inequalities are used. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

variable {k : ℕ}

attribute [local irreducible] P same different two G
theorem sum_second (u : Mode) (p : Entries) (l t : Slot) (a : Fin k) :
    ∑ d, two u p l t a d = G u p k l t := by
  have hs := two_same u p l t a
  unfold G
  have he :
      (∑ d ∈ univ.erase a, two u p l t a d) = ∑ _d ∈ univ.erase a, different u p k l t :=
    sum_congr rfl fun _ hd => two_different u p l t (mem_erase.mp hd).1
  generalize two u p l t a = F at *
  generalize same u p k l t = A at *
  generalize different u p k l t = D at *
  rw [←add_sum_erase _ _ (mem_univ a),hs,he,sum_const,card_erase_of_mem (mem_univ a),
    card_univ,Fintype.card_fin]

theorem sum_positions (u : Mode) (p : Entries) (l t : Slot) (k : ℕ) :
    (∑ a : Fin k, ∑ d, two u p l t a d) = k • G u p k l t := by
  simp only [sum_second,sum_const,card_univ,Fintype.card_fin]

theorem rows_expand (u : Mode) (p : Entries) (l t : Slot) (k : ℕ) :
    k • G u p k l t = ∑ z : Pattern u k, Polynomial.monomial (stamped u z)
      (volumeAt u z * row p l (labelAt u z) * row p t (labelAt u z)) := by
  rw [←sum_positions]
  simp_rw [two_expand]
  rw [sum_comm]
  have swap (d : Fin k) :
      (∑ a, ∑ z : Pattern u k, Polynomial.monomial (stamped u z)
        (volumeAt u z * line p l a (labelAt u z) * line p t d (labelAt u z))) =
      ∑ z : Pattern u k, ∑ a, Polynomial.monomial (stamped u z)
        (volumeAt u z * line p l a (labelAt u z) * line p t d (labelAt u z)) :=
    sum_comm
  simp_rw [swap]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [row,mul_sum,sum_mul,map_sum]

theorem rows_coeff (u : Mode) (p : Entries) (l t : Slot) (k r : ℕ) :
    (k:ℝ) * (G u p k l t).coeff r =
      ∑ z : Pattern u k, if stamped u z = r then
        volumeAt u z * row p l (labelAt u z) * row p t (labelAt u z) else 0 := by
  have he := congrArg (fun A : Polynomial ℝ => A.coeff r) (rows_expand u p l t k)
  rw [Polynomial.coeff_smul,Polynomial.finsetSum_coeff,nsmul_eq_mul] at he
  exact he.trans (sum_congr rfl fun _ _ => Polynomial.coeff_monomial)

theorem G_symm (u : Mode) (p : Entries) (l t : Slot) (k : ℕ) :
    G u p k l t = G u p k t l := by
  have he := p_symm u p
  unfold G same different
  generalize P u p = V at *
  rw [he l t,he l 0,he 0 t,mul_comm (V 0 l) (V t 0)]

theorem row_first (u : Mode) (p : Entries) (l : Slot) (k : ℕ) (hk : 2 ≤ k) :
    G u p k l 0 = k • same u p k l 0 := by
  have h : different u p k l 0 = same u p k l 0 := by
    unfold different same
    generalize P u p = V
    rw [show k - 1 = (k-2)+1 by omega,pow_succ',mul_assoc]
  unfold G
  generalize same u p k l 0 = A at *
  generalize different u p k l 0 = B at *
  rw [h,add_comm,←succ_nsmul,show k-1+1=k by omega]

#print axioms sum_second
#print axioms sum_positions
#print axioms rows_expand
#print axioms rows_coeff
#print axioms G_symm
#print axioms row_first
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §10.1. Identification of every
used real coefficient with a complete nonnegative square on the grid. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

variable {k : ℕ}
def contracted (u : Mode) (p α : Entries) (k y g : ℕ) :=
  ∑ l, ∑ t, α l y * α t y * (G u p k l t).coeff (width u * y + g)
def atCells (p α : Entries) (y : ℕ) (x : Slots k) :=
  ∑ l, α l y * row p l x

theorem square_expand (p α : Entries) (y : ℕ) (x : Slots k) (v : ℝ) :
    (∑ l, ∑ t, α l y * α t y * (v * row p l x * row p t x)) =
      v * atCells p α y x ^ 2 := by
  rw [atCells,sq,sum_mul,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem contracted_value (u : Mode) (p α : Entries) (k y g : ℕ) :
    (k:ℝ) * contracted u p α k y g = ∑ z : Pattern u k,
      if stamped u z = width u*y+g then
        volumeAt u z * atCells p α y (labelAt u z)^2 else 0 := by
  let r := width u*y+g
  let f := fun (l t : Slot) (z : Pattern u k) => α l y * α t y *
    (if stamped u z = r then volumeAt u z *
      row p l (labelAt u z) * row p t (labelAt u z) else 0)
  have he (l t : Slot) :
      (k:ℝ) * (α l y * α t y * (G u p k l t).coeff r) = ∑ z, f l t z := by
    rw [mul_left_comm,rows_coeff,mul_sum]
  have ho (l : Slot) : (∑ t, ∑ z, f l t z) = ∑ z, ∑ t, f l t z := sum_comm
  unfold contracted
  simp only [mul_sum]
  dsimp only [r] at he
  simp_rw [he,ho]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : stamped u z = width u*y+g
  · simp only [f,r,h,ite_true]
    exact square_expand p α y (labelAt u z) _
  simp [f,r,h]

theorem coefficient_square (u : Mode) (p α : Entries) (k : ℕ) {y g : ℕ} (hy : y ≤ 1421)
    (hg : g < width u) :
    (k:ℝ) * contracted u p α k y g =
      ∑ z : Pattern u k, if cells u z = y ∧ grades u z = g then
        volumeAt u z * trialAt p α (labelAt u z)^2 else 0 := by
  rw [contracted_value]
  refine sum_congr rfl fun z _ => ?_
  by_cases hv : volumeAt u z = 0
  · simp [hv]
  simp only [stamped_iff u z hv hy hg]
  split
  · rename_i h
    rw [←h.1]
    rfl
  rfl

theorem coefficient_nonneg (u : Mode) (p α : Entries) (k : ℕ) {y g : ℕ}
    (hy : y ≤ 1421) (hg : g < width u) : 0 ≤ (k:ℝ) * contracted u p α k y g := by
  rw [coefficient_square u p α k hy hg]
  apply sum_nonneg
  intro z _
  split
  · exact mul_nonneg (volumeAt_nonneg _ _) (sq_nonneg _)
  exact le_rfl

#print axioms square_expand
#print axioms contracted_value
#print axioms coefficient_square
#print axioms coefficient_nonneg
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §10.2. Physical h factors in
both dimensions, with the same common divisor 37 h^37. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

def divisor : ℝ := 37 * step^37
def motherCell (u : Mode) (p θ : Entries) (y g : ℕ) :=
  ∑ z : Pattern u 37, if cells u z = y ∧ grades u z = g then
    step^37 * volumeAt u z * trialAt p θ (labelAt u z)^2 else 0
def retainedCell (u : Mode) (p θ : Entries) (i : Fin 37) (y g : ℕ) :=
  ∑ z : Pattern u 36, if cells u z = y ∧ grades u z = g then
    step^36 * volumeAt u z * realFibre p θ i (labelAt u z)^2 else 0

theorem divisor_pos : 0 < divisor := by
  have hs := step_pos
  unfold divisor
  positivity

theorem mother_normalized (u : Mode) (p θ : Entries) {y g : ℕ} (hy : y ≤ 1421)
    (hg : g < width u) : motherCell u p θ y g / divisor = contracted u p θ 37 y g := by
  have h := coefficient_square u p θ 37 hy hg
  norm_num only [Nat.cast_ofNat] at h
  rw [div_eq_iff divisor_pos.ne']
  have he : contracted u p θ 37 y g * divisor =
      step^37 * (37 * contracted u p θ 37 y g) := by unfold divisor; ring
  rw [he,h,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_ite,mul_zero,mul_assoc (step^37) (volumeAt u z)]

theorem retained_value (u : Mode) (p θ : Entries) (i : Fin 37) {y g : ℕ} (hy : y ≤ 1421)
    (hg : g < width u) :
    retainedCell u p θ i y g = step^38 * (36 * contracted u p (erasedRows p θ) 36 y g) := by
  have h := coefficient_square u p (erasedRows p θ) 36 hy hg
  norm_num only [Nat.cast_ofNat] at h
  rw [h,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [real_fibre,mul_ite,mul_zero]
  split
  · ring
  rfl

theorem retained_normalized (u : Mode) (p θ : Entries) {y g : ℕ} (hy : y ≤ 1421)
    (hg : g < width u) :
    (∑ i, retainedCell u p θ i y g) / divisor =
      36 * step * contracted u p (erasedRows p θ) 36 y g := by
  rw [div_eq_iff divisor_pos.ne',divisor]
  simp only [fun i => retained_value u p θ i hy hg,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

#print axioms divisor_pos
#print axioms mother_normalized
#print axioms retained_value
#print axioms retained_normalized
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§9–10. Conversion to finite real
prices for exactly the four grids. No infinity may be read as a zero. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

variable {k : ℕ}

theorem coeff_finite (p : Row) (m r : ℕ) : coeff (cutB p) m r ≠ ∞ := by
  rw [coeff_sum,ENNReal.sum_ne_top]
  intro z _
  split
  · refine ENNReal.prod_ne_top fun i _ => ?_
    unfold rate
    split
    · exact ENNReal.ofReal_ne_top
    exact ENNReal.zero_ne_top
  exact ENNReal.zero_ne_top

theorem price_finite (p : Row) (j g : ℕ) : priceAt p j g ≠ ∞ := by
  rw [priceAt,C,ENNReal.sum_ne_top]
  intro m _
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ?_) ?_
  · exact_mod_cast (Nat.factorial_pos m).ne'
  rw [byGrade,ENNReal.sum_ne_top]
  intro r _
  split
  · exact coeff_finite p m r
  exact ENNReal.zero_ne_top

theorem suffix_finite (p : Row) (j f : ℕ) : suffixPrice p j f ≠ ∞ := by
  rw [suffixPrice,ENNReal.sum_ne_top]
  intro a _
  split
  · exact price_finite _ _ _
  exact ENNReal.zero_ne_top

theorem z_finite (p : Row) (y f : ℕ) : zTable p y f ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ => suffix_finite p _ _

theorem packed_finite (p : Row) (x : Slots k) (e : Grades p k) : packedCost p x e ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ => price_finite _ _ _

theorem grade_finite (p : Row) (x : Slots k) : gradeBill p x ≠ ∞ := by
  rw [gradeBill,ENNReal.sum_ne_top]
  intro e _
  split
  · exact packed_finite p _ _
  exact ENNReal.zero_ne_top

theorem prefix_finite (p : Row) (x : Slots k) : prefixBill p x ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top (packed_finite p _ _) (z_finite p _ _)

theorem over_real (p : Row) (x : Slots k) (hx : ∑ i, x i ≤ 1421) :
    (fieldLaw k).real (overCut p x) ≤ step^k * (gradeBill p x).toReal := by
  have he := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (grade_finite p x))
    (over_support p x hx)
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal step_pos.le] at he
  exact he

theorem prefix_real (p : Row) (x : Slots k) (i : Fin (k+1)) (hx : ∑ a, x a ≤ 1421) :
    (∑ j ∈ range (1421 - (∑ a, x a) + 1),
      (fieldLaw (k+1)).real (erasedOver p (restoreCell i x j) i)) ≤
      step^(k+1) * (prefixBill p x).toReal := by
  have he := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (prefix_finite p x))
    (prefix_bound p x i hx)
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal step_pos.le,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at he
  exact he

#print axioms coeff_finite
#print axioms price_finite
#print axioms suffix_finite
#print axioms z_finite
#print axioms packed_finite
#print axioms grade_finite
#print axioms prefix_finite
#print axioms over_real
#print axioms prefix_real
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §10.2. Three price selections:
the original cell, a positive cumulative label threshold, and the
charge after insertion of the mandatory positive label. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

inductive Use where
  | original
  | marked (p : Row)
  | inserted (p : Row)
def mode : Use → Mode
  | .original => none
  | .marked p => some p
  | .inserted p => some p
def selectGrade : Use → ℕ → ℕ → ℝ
  | .original, _, _ => 1
  | .marked p, _, g => if minimum p ≤ g then 1 else 0
  | .inserted p, y, g => step * (zTable p (1421-y) (firstLabel p g)).toReal

variable {k : ℕ}
def vector (x : Codes k) : Slots k := fun i => (x i).val
def couple (u : Mode) (x : Codes k) (e : Fin k → Fin (width u)) : Pattern u k :=
  fun i => (x i,e i)
def labelValue (r : Use) (x : Codes k) :=
  ∑ e : Fin k → Fin (width (mode r)),
    volumeAt (mode r) (couple (mode r) x e) *
      selectGrade r (size x) (∑ i, (e i).val)

theorem select_nonneg (r : Use) (y g : ℕ) : 0 ≤ selectGrade r y g := by
  cases r with
  | original => exact zero_le_one
  | marked p => simp only [selectGrade]; split <;> norm_num
  | inserted p => exact mul_nonneg step_pos.le ENNReal.toReal_nonneg

theorem sum_coupled (u : Mode) (f : Pattern u k → ℝ) :
    ∑ z, f z = ∑ x : Codes k, ∑ e, f (couple u x e) := by
  have he := (Equiv.arrowProdEquivProdArrow (Fin k)
    (fun _ => Label) (fun _ => Fin (width u))).symm.sum_comp f
  rw [Fintype.sum_prod_type] at he
  exact he.symm

theorem cost_coupled (p : Row) (x : Codes k) (e : Grades p k) :
    volumeAt (some p) (couple (some p) x e) = (packedCost p (vector x) e).toReal := by
  rw [packedCost,ENNReal.toReal_prod]
  rfl

theorem label_original (x : Codes k) :
    labelValue .original x = ∏ i, mass (vector x i) := by
  let _ : Unique (Fin (width (mode .original))) := (inferInstance : Unique (Fin 1))
  unfold labelValue
  rw [Fintype.sum_unique,selectGrade,mul_one]
  rfl

theorem label_marked (p : Row) (x : Codes k) :
    labelValue (.marked p) x = (gradeBill p (vector x)).toReal := by
  rw [gradeBill,ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (grade_finite p _))]
  change (∑ e : Grades p k, volumeAt (some p) (couple (some p) x e) *
      selectGrade (.marked p) (size x) (totalGrade p e)) = _
  apply sum_congr rfl
  intro e _
  rw [cost_coupled,selectGrade]
  split <;> simp

theorem label_inserted (p : Row) (x : Codes k) :
    labelValue (.inserted p) x = step * (prefixBill p (vector x)).toReal := by
  rw [prefixBill,ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (prefix_finite p _)),mul_sum]
  change (∑ e : Grades p k, volumeAt (some p) (couple (some p) x e) *
      selectGrade (.inserted p) (size x) (totalGrade p e)) = _
  refine sum_congr rfl fun e _ => ?_
  rw [cost_coupled,selectGrade,ENNReal.toReal_mul,mul_left_comm]
  rfl

#print axioms select_nonneg
#print axioms sum_coupled
#print axioms cost_coupled
#print axioms label_original
#print axioms label_marked
#print axioms label_inserted
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §10.2. The correct signed Gram
contraction for each total cell read by the pricing program. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

variable {k : ℕ}

def pricedGram (r : Use) (p α : Entries) (k y : ℕ) :=
  ∑ g : Fin (width (mode r)), selectGrade r y g.val * contracted (mode r) p α k y g.val

def priceSquare (r : Use) (p α : Entries) (y : ℕ) (z : Pattern (mode r) k) :=
  if cells (mode r) z = y then volumeAt (mode r) z *
    selectGrade r y (grades (mode r) z) * trialAt p α (labelAt (mode r) z)^2 else 0

theorem grade_once (r : Use) (p α : Entries) {y : ℕ} (hy : y ≤ 1421)
    (z : Pattern (mode r) k) :
    (∑ g : Fin (width (mode r)), selectGrade r y g.val *
      (if cells (mode r) z = y ∧ grades (mode r) z = g.val then
        volumeAt (mode r) z * trialAt p α (labelAt (mode r) z)^2 else 0)) =
      priceSquare r p α y z := by
  by_cases hx : cells (mode r) z = y
  · by_cases hv : volumeAt (mode r) z = 0
    · simp [priceSquare,hv]
    let a : Fin (width (mode r)) := ⟨grades (mode r) z,grades_width _ z (hx.trans_le hy) hv⟩
    rw [sum_eq_single_of_mem a (mem_univ a)]
    · simp only [a,priceSquare,hx,and_self,ite_true]
      ring
    intro g _ hg
    have h : grades (mode r) z ≠ g.val := fun he => hg (Fin.ext he.symm)
    simp [h]
  simp [priceSquare,hx]

theorem grade_total (r : Use) (p α : Entries) (k : ℕ) {y : ℕ} (hy : y ≤ 1421) :
    (k:ℝ) * pricedGram r p α k y =
      ∑ z : Pattern (mode r) k, priceSquare r p α y z := by
  have aux (g : Fin (width (mode r))) :
      (k:ℝ) * (selectGrade r y g.val * contracted (mode r) p α k y g.val) =
        ∑ z : Pattern (mode r) k, selectGrade r y g.val *
          (if cells (mode r) z = y ∧ grades (mode r) z = g.val then
            volumeAt (mode r) z * trialAt p α (labelAt (mode r) z)^2 else 0) := by
    rw [mul_left_comm,coefficient_square _ _ _ _ hy g.isLt,mul_sum]
  rw [pricedGram,mul_sum]
  simp_rw [aux]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => grade_once r p α hy z

theorem grade_group (r : Use) (p α : Entries) (x : Codes k) (y : ℕ) :
    (∑ e, priceSquare r p α y (couple (mode r) x e)) =
      if size x = y then labelValue r x * trialAt p α (vector x)^2 else 0 := by
  have h1 (e : Fin k → Fin (width (mode r))) :
      cells (mode r) (couple (mode r) x e) = size x := rfl
  by_cases h : size x = y
  · subst y
    rw [ite_eq_left rfl,labelValue,sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [priceSquare,ite_eq_left (h1 e)]
    rfl
  simp only [priceSquare,h1,h,ite_false,sum_const_zero]

theorem priced_formula (r : Use) (p α : Entries) (k : ℕ) {y : ℕ} (hy : y ≤ 1421) :
    (k:ℝ) * pricedGram r p α k y = ∑ x : Codes k,
      if size x = y then labelValue r x * trialAt p α (vector x)^2 else 0 := by
  rw [grade_total r p α k hy,sum_coupled]
  exact sum_congr rfl fun x _ => grade_group r p α x y

#print axioms grade_once
#print axioms grade_total
#print axioms grade_group
#print axioms priced_formula
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.md §2. Use the full and retained events
with the same physical law. These inequalities compare complete squares. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

variable {k : ℕ}
def retainedMass (r : Use) (i : Fin (k+1)) (x : Codes k) : ℝ :=
  match r with
  | .original => (fieldLaw k).real (sector (vector x))
  | .marked p => (fieldLaw k).real (overCut p (vector x))
  | .inserted p =>
    ∑ j ∈ range (1421 - size x + 1),
      (fieldLaw (k+1)).real (erasedOver p (restoreCell i (vector x) j) i)

def asUse (u : Mode) : Use :=
  match u with
  | none => .original
  | some p => .marked p

def fullMass (u : Mode) (x : Codes k) : ℝ :=
  match u with
  | none => (fieldLaw k).real (sector (vector x))
  | some p => (fieldLaw k).real (overCut p (vector x))

theorem original_value (x : Codes k) :
    (fieldLaw k).real (sector (vector x)) = step^k * labelValue .original x := by
  rw [Measure.real,fieldLaw,sector,Measure.pi_pi,ENNReal.toReal_prod,label_original]
  have hm (i : Fin k) : (law cap (boxAt (vector x i))).toReal = step * mass (vector x i) :=
    mass_exact (Nat.le_of_lt_succ (x i).isLt)
  simp only [hm,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem full_value (u : Mode) (x : Codes k) (hx : size x ≤ 1421) :
    fullMass u x ≤ step^k * labelValue (asUse u) x := by
  cases u with
  | none => exact (original_value x).le
  | some p =>
    rw [asUse,label_marked]
    exact over_real p (vector x) hx

theorem retained_bound (r : Use) (i : Fin (k+1)) (x : Codes k) (hx : size x ≤ 1421) :
    retainedMass r i x ≤ step^k * labelValue r x := by
  cases r with
  | original => exact (original_value x).le
  | marked p =>
    rw [label_marked]
    exact over_real p (vector x) hx
  | inserted p =>
    rw [label_inserted,←mul_assoc,←pow_succ]
    exact prefix_real p (vector x) i hx

theorem retained_original (i : Fin (k+1)) (x : Codes k) :
    retainedMass .original i x = step^k * labelValue .original x := original_value x

theorem ledger_for_one (r : Use) (p θ : Entries) (i : Fin 37) {y : ℕ} (hy : y ≤ 1421) :
    (∑ x : Codes 36, if size x = y then step^36 * labelValue r x *
      realFibre p θ i (vector x)^2 else 0) =
    step^38 * (36 * pricedGram r p (erasedRows p θ) 36 y) := by
  have he := priced_formula r p (erasedRows p θ) 36 hy
  norm_num only [Nat.cast_ofNat] at he
  rw [he,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [real_fibre,mul_ite,mul_zero]
  split
  · ring
  rfl

#print axioms original_value
#print axioms full_value
#print axioms retained_bound
#print axioms retained_original
#print axioms ledger_for_one
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_base.md §§1–3 and target168_rough_tail.md §2.
One common denominator for D, N and for all three positive price events. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

def fullSquare (u : Mode) (p θ : Entries) (y : ℕ) :=
  ∑ x : Codes 37, if size x = y then fullMass u x * trialAt p θ (vector x)^2 else 0
def jointSquare (r : Use) (p θ : Entries) (y : ℕ) :=
  ∑ i : Fin 37, ∑ x : Codes 36, if size x = y then
    retainedMass r i x * realFibre p θ i (vector x)^2 else 0
def jointUnit (r : Use) (p θ : Entries) (y : ℕ) :=
  36 * step * pricedGram r p (erasedRows p θ) 36 y

theorem ledger_for_mother (r : Use) (p θ : Entries) {y : ℕ} (hy : y ≤ 1421) :
    (∑ x : Codes 37, if size x = y then step^37 * labelValue r x *
      trialAt p θ (vector x)^2 else 0) = pricedGram r p θ 37 y * divisor := by
  have he := priced_formula r p θ 37 hy
  norm_num only [Nat.cast_ofNat] at he
  have h : pricedGram r p θ 37 y * divisor =
      step^37 * (37 * pricedGram r p θ 37 y) := by unfold divisor; ring
  rw [h,he,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_ite,mul_zero,mul_assoc (step^37) (labelValue r x)]

theorem ledger_for_all (r : Use) (p θ : Entries) {y : ℕ} (hy : y ≤ 1421) :
    (∑ i : Fin 37, ∑ x : Codes 36, if size x = y then step^36 * labelValue r x *
      realFibre p θ i (vector x)^2 else 0) = jointUnit r p θ y * divisor := by
  simp only [fun i => ledger_for_one r p θ i hy,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,jointUnit,divisor]
  ring

theorem original_mother (p θ : Entries) {y : ℕ} (hy : y ≤ 1421) :
    fullSquare none p θ y / divisor = pricedGram .original p θ 37 y := by
  rw [div_eq_iff divisor_pos.ne',←ledger_for_mother _ _ _ hy]
  simp only [fullSquare,fullMass,original_value]

theorem original_retained (p θ : Entries) {y : ℕ} (hy : y ≤ 1421) :
    jointSquare .original p θ y / divisor = jointUnit .original p θ y := by
  rw [div_eq_iff divisor_pos.ne',←ledger_for_all _ _ _ hy]
  simp only [jointSquare,retained_original]

theorem paid_I (a : Row) (p θ : Entries) {y : ℕ} (hy : y ≤ 1421) :
    fullSquare (some a) p θ y / divisor ≤ pricedGram (.marked a) p θ 37 y := by
  rw [div_le_iff₀ divisor_pos,←ledger_for_mother _ _ _ hy]
  refine sum_le_sum fun x _ => ?_
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_right (full_value (some a) x (h.trans_le hy)) (sq_nonneg _)
  exact le_rfl

theorem paid_JK (r : Use) (p θ : Entries) {y : ℕ} (hy : y ≤ 1421) :
    jointSquare r p θ y / divisor ≤ jointUnit r p θ y := by
  rw [div_le_iff₀ divisor_pos,←ledger_for_all _ _ _ hy]
  refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_right (retained_bound r i x (h.trans_le hy)) (sq_nonneg _)
  exact le_rfl

#print axioms ledger_for_mother
#print axioms ledger_for_all
#print axioms original_mother
#print axioms original_retained
#print axioms paid_I
#print axioms paid_JK
end
end PrimeGap37.Helmert.SmallGram

end
