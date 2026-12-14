import Target168HelmCertReplayDigits

section


/-! target168_helmcert_smalltail.md §13.1. Retain the physical
integer rounding for every marked location, including an empty one. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable {p : Row} {k j g : ℕ}

theorem exact_length (h : priceAt p j g ≠ 0) :
    cutW p * g ≤ j + cutW p * (j/cutD p) := by
  obtain ⟨a,ha,r,hr,rfl,hc⟩ := priced_term h
  by_cases hz : a = 0
  · subst a
    have he : r = 0 := by
      by_contra hn
      exact hc (by simp [coeff,Polynomial.coeff_one,hn])
    subst r
    have h₀ : grade (cutW p) 0 0 = 0 :=
      Nat.eq_zero_of_le_zero ((grade_le (cut_ok p).2.2.2.1).mpr (by simp))
    rw [h₀,mul_zero]
    exact Nat.zero_le _
  have hw : cutW p * grade (cutW p) r a ≤ r+a+cutW p-1 := Nat.mul_div_le _ _
  have hp := Nat.mul_le_mul_left (cutW p) ha
  have ha' := Nat.mul_le_mul_left (cutW p-1) (show 1 ≤ a by omega)
  have hv : (cutW p-1)*a + a = cutW p*a := by
    rw [←Nat.succ_mul,show (cutW p-1).succ = cutW p by
      have := (cut_ok p).2.2.2.1
      omega]
  rw [Nat.mul_one] at ha'
  omega

theorem upper_grade_ratio (h : priceAt p j g ≠ 0) :
    cutD p * (cutW p * g) ≤ (cutD p + cutW p) * j := by
  have hv := Nat.mul_le_mul_left (cutD p) (exact_length h)
  rw [Nat.mul_add,Nat.mul_left_comm (cutD p) (cutW p) (j / cutD p)] at hv
  refine hv.trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)) _

def lowerY : Row → ℕ := ![802,839,833,743]

theorem lowerY_values (p : Row) :
    743 ≤ lowerY p ∧
    (cutD p + cutW p)*(lowerY p-1) < cutD p*(cutW p*minimum p) := by
  fin_cases p <;> decide

theorem lowerY_support (x : Slots k) (e : Grades p k)
    (he : packedCost p x e ≠ 0) (hg : minimum p ≤ totalGrade p e) :
    lowerY p ≤ ∑ i, x i := by
  have hm (i : Fin k) : priceAt p (x i) (e i).val ≠ 0 := by
    intro hi
    exact he (prod_eq_zero (mem_univ i) hi)
  have h := sum_le_sum (s:=univ) fun i _ => upper_grade_ratio (hm i)
  rw [←mul_sum,←mul_sum,←mul_sum] at h
  have h' := (lowerY_values p).2.trans_le
    ((Nat.mul_le_mul_left (cutD p) (Nat.mul_le_mul_left (cutW p) hg)).trans h)
  by_contra! hn
  exact h'.not_ge (Nat.mul_le_mul_left _ (by omega))

#print axioms exact_length
#print axioms upper_grade_ratio
#print axioms lowerY_values
#print axioms lowerY_support
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.1. These bounds apply to the
actual Dickman cells. The cap-intersecting cell 749 is left untouched. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable {p : Row} {k y j : ℕ}
attribute [local irreducible] RoughPrice.physical

theorem grade_zero (x : Slots k) (h : (∑ i, x i) < lowerY p) :
    gradeBill p x = 0 := by
  unfold gradeBill
  apply sum_eq_zero
  intro e _
  split
  next he =>
    by_contra hn
    exact h.not_ge (lowerY_support x e hn he)
  rfl

theorem marked_zero (x : Codes k) (h : size x < lowerY p) :
    labelValue (.marked p) x = 0 := by
  rw [label_marked,grade_zero (vector x) h,ENNReal.toReal_zero]

theorem mass_unit (h : j ≤ 748) : mass j = 1 := by
  have hr : (j:ℝ) ≤ 748 := by exact_mod_cast h
  have hu : ((j:ℝ)+1)*step ≤ cap := by unfold step cap; linarith
  have hl : (j:ℝ)*step ≤ cap := by unfold step cap; linarith
  rw [mass,W,ite_eq_left hu,W,ite_eq_left hl,div_eq_iff step_pos.ne']
  ring

theorem inserted_unit (hy : 673 ≤ y) (hj : j ∈ range (1421-y+1)) :
    mass j = 1 := by
  apply mass_unit
  have := mem_range.mp hj
  omega

theorem all_low_unit (x : Codes k) (h : size x ≤ 672) :
    labelValue .original x = 1 := by
  rw [label_original]
  apply prod_eq_one
  intro i hi
  apply mass_unit
  have hx : (∑ a, vector x a) ≤ 672 := h
  have := (single_le_sum (f:=vector x) (fun _ _ => Nat.zero_le _) hi).trans hx
  omega

theorem cost_low_unit (h : y ≤ 672) : upperCost y = 1 := by
  have h0 : 0 < RoughPrice.physical (20*(y+36)) := by
    rw [RoughPrice.physical,ite_eq_left (by omega)]
    exact (RoughPrice.inner_range _).1
  rw [upperCost,max_eq_left (neg_nonpos.mpr h0.le)]
  norm_num

theorem j_insert_index {x : Codes k} (h : labelValue (.marked p) x ≠ 0)
    (hj : j ≤ 1421-size x) : 743 ≤ size x ∧ j ≤ 678 ∧ mass j = 1 := by
  have hs : lowerY p ≤ size x := le_of_not_gt fun ha => h (marked_zero x ha)
  have hl := (lowerY_values p).1.trans hs
  exact ⟨hl,by omega,mass_unit (by omega)⟩

#print axioms grade_zero
#print axioms marked_zero
#print axioms mass_unit
#print axioms inserted_unit
#print axioms all_low_unit
#print axioms cost_low_unit
#print axioms j_insert_index
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.1. The original four J charges
have strictly rational erased rows. No condition on a numerical table. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def integerRows : Entries := fun l y =>
  ∑ j ∈ range (1421-y+1), localRows phi theta j l y
attribute [local irreducible] phi theta

theorem erased_exact {y : ℕ} (hy : 673 ≤ y) (l : Slot) :
    erasedRows phi theta l y = integerRows l y := by
  unfold erasedRows integerRows
  exact sum_congr rfl fun _ hj => by rw [inserted_unit hy hj,one_mul]

theorem trial_exact {x : Codes 36} (h : 673 ≤ size x) :
    trialAt phi (erasedRows phi theta) (vector x) =
      trialAt phi integerRows (vector x) := by
  unfold trialAt
  apply sum_congr rfl
  intro l _
  rw [erased_exact (y:=∑ a, vector x a) h]

theorem retained_exact (p : Row) (x : Codes 36) :
    labelValue (.marked p) x * trialAt phi (erasedRows phi theta) (vector x)^2 =
    labelValue (.marked p) x * trialAt phi integerRows (vector x)^2 := by
  by_cases h : labelValue (.marked p) x = 0
  · simp only [h,zero_mul]
  have hs := (j_insert_index h (Nat.zero_le _)).1
  rw [trial_exact (x:=x) (by omega)]

theorem j_total_exact (p : Row) :
    tableJ p = ∑ y ∈ range 1422, 36 * step * pricedGram (.marked p) phi integerRows 36 y := by
  unfold tableJ jointUnit
  apply sum_congr rfl
  intro y hy
  have h := Nat.le_of_lt_succ (mem_range.mp hy)
  have he := priced_formula (.marked p) phi (erasedRows phi theta) 36 h
  have hf := priced_formula (.marked p) phi integerRows 36 h
  norm_num only [Nat.cast_ofNat] at he hf
  rw [mul_comm (36:ℝ) step,mul_assoc,mul_assoc,he,hf]
  simp_rw [retained_exact]

#print axioms erased_exact
#print axioms trial_exact
#print axioms retained_exact
#print axioms j_total_exact
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.2. Lower mass throughout
the true physical range, including the cell which intersects the cap. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open PrimeGap186 (dickmanRho dickmanRho_analytic)

theorem uniform_rho {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 2*cap) :
    1 / 4 ≤ dickmanRho (t/cap) := by
  have hn := div_nonneg ht cap_pos.le
  by_cases h : t/cap ≤ 1
  · rw [dickmanRho_analytic.2.1 _ ⟨hn,h⟩]
    norm_num
  have hz := (div_le_iff₀ cap_pos).mpr hu
  rw [dickman_log (lt_of_not_ge h) hz]
  have hl := Real.log_le_log (zero_lt_one.trans (lt_of_not_ge h)) hz
  linarith only [hl,Real.log_two_lt_d9]

theorem uniform_mass {j : ℕ} (hj : j ≤ 1421) : 1 / 4 ≤ mass j := by
  let x := (j:ℝ)*step
  let y := ((j:ℝ)+1)*step
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) step_pos.le
  have hy : x ≤ y := by unfold x y; rw [add_mul,one_mul]; exact le_add_of_nonneg_right step_pos.le
  have hu : y ≤ 2*cap := by
    have hj' : (j:ℝ) ≤ 1421 := by exact_mod_cast hj
    unfold y step cap
    linarith
  have hc : IntegrableOn (fun _ => (1/4:ℝ)) (Set.Ico x y) volume :=
    integrableOn_const (by simp)
  have he := setIntegral_mono_on hc (scaled_int hx) measurableSet_Ico fun t ht =>
    uniform_rho (hx.trans ht.1) (ht.2.le.trans hu)
  rw [setIntegral_const,Real.volume_real_Ico_of_le hy,smul_eq_mul,scaled_interval hx hy hu] at he
  have he' : y-x = step := by unfold y x; ring
  rw [he',mul_comm] at he
  exact (le_div_iff₀ step_pos).mpr he

#print axioms uniform_rho
#print axioms uniform_mass
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.2. A certified rational
upper enclosure only on the nontrivial physical cells. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def encloses (M : ℕ → ℚ) (δ : ℝ) : Prop :=
  (∀ j ≤ 1421, mass j ≤ (M j : ℝ) ∧ (M j : ℝ) - mass j ≤ δ) ∧
  (∀ j ≤ 748, M j = 1)
def withGrid (m : ℕ → ℝ) : Entries := fun l y =>
  ∑ j ∈ range (1421-y+1), m j * localRows phi theta j l y
def roundRows (M : ℕ → ℚ) : Entries := withGrid (fun j => (M j : ℝ))
def residual (M : ℕ → ℚ) (x : Codes 36) :=
  trialAt phi (roundRows M) (vector x) - trialAt phi (erasedRows phi theta) (vector x)
def restoredTerm (x : Codes 36) (j : ℕ) := trialAt phi theta (restoreCell 0 (vector x) j)
def genuineSlice (x : Codes 36) :=
  ∑ j ∈ range (1421-size x+1), labelValue .original x * mass j * restoredTerm x j ^ 2
attribute [local irreducible] phi theta
variable {M : ℕ → ℚ} {δ : ℝ}

theorem fibre_on_grid (m : ℕ → ℝ) (x : Codes 36) :
    trialAt phi (withGrid m) (vector x) =
    ∑ j ∈ range (1421-size x+1), m j * restoredTerm x j := by
  conv_lhs =>
    rw [trialAt]
    simp only [withGrid,sum_mul]
    rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [restoredTerm,local_rows,trialAt,mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem residual_sum (M : ℕ → ℚ) (x : Codes 36) :
    residual M x = ∑ j ∈ range (1421-size x+1),
      ((M j : ℝ) - mass j) * restoredTerm x j := by
  change trialAt phi (withGrid _) _ - trialAt phi (withGrid mass) _ = _
  rw [fibre_on_grid,fibre_on_grid,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm

theorem residual_out (h : encloses M δ) (x : Codes 36) (hs : 673 ≤ size x) :
    residual M x = 0 := by
  rw [residual_sum]
  apply sum_eq_zero
  intro j hj
  rw [inserted_unit hs hj,h.2 j (by have := mem_range.mp hj; omega)]
  simp

#print axioms fibre_on_grid
#print axioms residual_sum
#print axioms residual_out
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.2. On a fixed retained
cell, control the error by the original frozen mother square. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable {M : ℕ → ℚ} {δ : ℝ}

theorem original_nonneg {k : ℕ} (x : Codes k) : 0 ≤ labelValue .original x := by
  rw [label_original]
  exact prod_nonneg fun i _ => (mass_bounds (Nat.le_of_lt_succ (x i).isLt)).1

theorem genuine_nonneg (x : Codes 36) : 0 ≤ genuineSlice x := by
  refine sum_nonneg fun j hj => mul_nonneg (mul_nonneg (original_nonneg x) ?_) (sq_nonneg _)
  exact (mass_bounds (by have := mem_range.mp hj; omega)).1

theorem residual_term (h : encloses M δ) (x : Codes 36) (hs : size x ≤ 672)
    {j : ℕ} (hj : j ∈ range (1421-size x+1)) :
    (((M j : ℝ) - mass j) * restoredTerm x j)^2 ≤
    4 * δ^2 * (labelValue .original x * mass j * restoredTerm x j ^2) := by
  have hl : j ≤ 1421 := by have := mem_range.mp hj; omega
  have hu := h.1 j hl
  have hb := pow_le_pow_left₀ (sub_nonneg.mpr hu.1) hu.2 2
  have ht := mul_le_mul_of_nonneg_left (uniform_mass hl) (sq_nonneg δ)
  rw [all_low_unit x hs,one_mul,mul_pow]
  have hc : ((M j : ℝ)-mass j)^2 ≤ 4*δ^2*mass j := by linarith only [ht,hb]
  rw [←mul_assoc (4*δ^2)]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem residual_bound (h : encloses M δ) (x : Codes 36) :
    residual M x ^ 2 ≤ 1422 * 4 * δ^2 * genuineSlice x := by
  by_cases hs : size x ≤ 672
  · rw [residual_sum]
    refine (sq_sum_le_card_mul_sum_sq (s:=range (1421-size x+1))
      (f:=fun j => ((M j : ℝ)-mass j)*restoredTerm x j)).trans ?_
    have hm : ((range (1421-size x+1)).card:ℝ) ≤ 1422 := by
      rw [card_range]
      exact_mod_cast (show 1421 - size x + 1 ≤ 1422 by omega)
    refine (mul_le_mul_of_nonneg_right hm (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
    rw [mul_assoc (1422:ℝ) 4, mul_assoc (1422:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [genuineSlice,mul_sum]
    exact sum_le_sum fun j hj => residual_term h x hs hj
  rw [residual_out h x (by omega),zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by positivity) (genuine_nonneg x)

#print axioms original_nonneg
#print axioms genuine_nonneg
#print axioms residual_term
#print axioms residual_bound
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.2. Summing over the restored
slot. The retained total above 1421 is explicitly excluded. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def fullTerm (x : Codes 37) := if size x ≤ 1421 then
    labelValue .original x * trialAt phi theta (vector x)^2 else 0
def slicedTerm (x : Codes 36) (j : ℕ) :=
  if j + size x ≤ 1421 then labelValue .original x * mass j * restoredTerm x j ^ 2 else 0
def activeCells (k : ℕ) := Finset.univ.filter (fun x : Codes k => size x ≤ 1421)
attribute [local irreducible] phi theta trialAt

theorem first_vector (x : Codes 36) (j : Label) :
    vector (Fin.cons j x : Codes 37) = restoreCell 0 (vector x) j.val := by
  funext a
  refine Fin.cases ?_ (fun a => ?_) a
  · simp [vector,restoreCell]
  simp [vector,restoreCell]

theorem first_size (x : Codes 36) (j : Label) :
    size (Fin.cons j x : Codes 37) = j.val + size x := by
  change (∑ i, vector (Fin.cons j x : Codes 37) i) = j.val + ∑ i, vector x i
  rw [first_vector,restore_total]

theorem first_label (x : Codes 36) (j : Label) :
    labelValue .original (Fin.cons j x : Codes 37) = labelValue .original x * mass j.val := by
  rw [label_original,label_original,Fin.prod_univ_succ,mul_comm]
  simp [vector]

theorem first_slice (x : Codes 36) (j : Label) :
    fullTerm (Fin.cons j x) = slicedTerm x j.val := by
  rw [fullTerm,first_size,first_label,first_vector,slicedTerm,restoredTerm]

theorem slice_over (x : Codes 36) :
    (∑ j ∈ range 1422, slicedTerm x j) =
    if size x ≤ 1421 then genuineSlice x else 0 := by
  by_cases h : size x ≤ 1421
  · rw [ite_eq_left h,genuineSlice]
    have ht : (range 1422).filter (fun j => j + size x ≤ 1421) =
        range (1421-size x+1) := by ext j; simp; omega
    unfold slicedTerm
    rw [←sum_filter,ht]
  rw [ite_eq_right h]
  exact sum_eq_zero fun j _ => ite_eq_right (by omega)

theorem slice_identity :
    (∑ x : Codes 37, fullTerm x) =
    ∑ x ∈ activeCells 36, genuineSlice x := by
  have he := (Fin.consEquiv (fun _ : Fin 37 => Label)).sum_comp fullTerm
  rw [Fintype.sum_prod_type,sum_comm] at he
  rw [←he,activeCells,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  change (∑ j : Label, fullTerm (Fin.cons j x)) = _
  simp_rw [first_slice]
  rw [Fin.sum_univ_eq_sum_range (slicedTerm x),slice_over]

#print axioms first_vector
#print axioms first_size
#print axioms first_label
#print axioms first_slice
#print axioms slice_over
#print axioms slice_identity
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.2. Exact denominator
normalization for the sum of erased-weight errors. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

attribute [local irreducible] phi theta trialAt

theorem unscaled_D :
    37 * D = ∑ x : Codes 37, fullTerm x := by
  have hu (y : ℕ) (hy : y ∈ range 1422) :
      37 * pricedGram .original phi theta 37 y =
      ∑ x : Codes 37, if size x = y then
        labelValue .original x * trialAt phi theta (vector x)^2 else 0 := by
    simpa only [Nat.cast_ofNat] using priced_formula .original phi theta 37
      (Nat.le_of_lt_succ (mem_range.mp hy))
  rw [D,mul_sum]
  refine (sum_congr rfl hu).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]
  simp only [mem_range,fullTerm,show size x < 1422 ↔ size x ≤ 1421 by omega]

theorem sliced_D : (∑ x ∈ activeCells 36, genuineSlice x) = 37 * D :=
  slice_identity.symm.trans unscaled_D.symm

theorem D_nonneg : 0 ≤ D := by
  have h := sum_nonneg (s:=activeCells 36) fun x _ => genuine_nonneg x
  rw [sliced_D] at h
  linarith

theorem residual_D {M : ℕ → ℚ} {δ : ℝ} (h : encloses M δ) :
    (∑ x ∈ activeCells 36, residual M x ^ 2) ≤ 1422 * 4 * δ^2 * (37 * D) := by
  rw [←sliced_D,mul_sum]
  exact sum_le_sum fun x _ => residual_bound h x

#print axioms unscaled_D
#print axioms sliced_D
#print axioms D_nonneg
#print axioms residual_D
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.3. Keep all retained labels
and the exact active-cell constraint of tableK. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def Kweight (p : Row) (x : Codes 36) :=
  upperCost (size x) * step * labelValue (.inserted p) x
def Kcells (p : Row) (e : Entries) :=
  ∑ x ∈ activeCells 36, Kweight p x * trialAt phi e (vector x)^2
def Krate (p : Row) (e : Entries) :=
  ∑ y ∈ range 1422, upperCost y *
    (36 * step * pricedGram (.inserted p) phi e 36 y)
attribute [local irreducible] trialAt phi theta upperCost

theorem Kweight_nonneg (p : Row) (x : Codes 36) : 0 ≤ Kweight p x := by
  rw [Kweight,label_inserted]
  exact mul_nonneg (mul_nonneg (upperCost_nonneg _) step_pos.le)
    (mul_nonneg step_pos.le ENNReal.toReal_nonneg)

theorem K_rate_eq (p : Row) (e : Entries) : Krate p e = Kcells p e := by
  have hh (y : ℕ) (hy : y ∈ range 1422) :
      upperCost y * (36 * step * pricedGram (.inserted p) phi e 36 y) =
      ∑ x : Codes 36, if size x = y then Kweight p x * trialAt phi e (vector x)^2 else 0 := by
    have he := priced_formula (.inserted p) phi e 36 (Nat.le_of_lt_succ (mem_range.mp hy))
    norm_num only [Nat.cast_ofNat] at he
    rw [mul_comm (36:ℝ) step,mul_assoc,he,mul_sum,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Kweight]
    split
    next h => rw [h]; ring
    simp
  unfold Krate
  refine (sum_congr rfl hh).trans ?_
  rw [sum_comm,Kcells,activeCells,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]
  simp only [mem_range,show size x < 1422 ↔ size x ≤ 1421 by omega]

theorem K_true_eq (p : Row) : tableK p = Kcells p (erasedRows phi theta) :=
  K_rate_eq p _

#print axioms Kweight_nonneg
#print axioms K_rate_eq
#print axioms K_true_eq
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.3. Only cells at or
below 672 pay for the approximation of the erased row. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def prefixBound := 1422 * step * 10^14
def eCost (δ η : ℝ) :=
  (1 + η⁻¹) * step * prefixBound * (1422*4*δ^2*(37*D))
variable {M : ℕ → ℚ} {δ η : ℝ} {p : Row}
attribute [local irreducible] trialAt phi theta

theorem error_element (r a : ℝ) (hη : 0 < η) :
    (a-r)^2 ≤ (1+η)*a^2 + (1+η⁻¹)*r^2 := by
  apply le_of_mul_le_mul_left _ hη
  field_simp
  nlinarith only [sq_nonneg (η*a+r)]

theorem prefixBound_nonneg : 0 ≤ prefixBound := by
  unfold prefixBound step
  norm_num

theorem low_error (h : encloses M δ) (x : Codes 36)
    (hp : size x ≤ 672 → labelValue (.inserted p) x ≤ prefixBound) :
    Kweight p x * residual M x ^ 2 ≤ step * prefixBound * residual M x ^ 2 := by
  by_cases hy : size x ≤ 672
  · rw [Kweight,cost_low_unit hy,one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp hy) step_pos.le)
      (sq_nonneg _)
  rw [residual_out h x (by omega),zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]

theorem K_pointwise (h : encloses M δ) (hη : 0 < η) (x : Codes 36)
    (hp : size x ≤ 672 → labelValue (.inserted p) x ≤ prefixBound) :
    Kweight p x * trialAt phi (erasedRows phi theta) (vector x)^2 ≤
    (1+η) * (Kweight p x * trialAt phi (roundRows M) (vector x)^2) +
    (1+η⁻¹) * step * prefixBound * residual M x ^ 2 := by
  have ht := error_element (residual M x) (trialAt phi (roundRows M) (vector x)) hη
  rw [residual,sub_sub_cancel] at ht
  have he := mul_le_mul_of_nonneg_left ht (Kweight_nonneg p x)
  have hh := mul_le_mul_of_nonneg_left (low_error h x hp)
    (by positivity : 0 ≤ 1+η⁻¹)
  unfold residual at hh ⊢
  linarith only [he,hh]

theorem K_error (h : encloses M δ) (hη : 0 < η)
    (hp : ∀ x : Codes 36, size x ≤ 672 → labelValue (.inserted p) x ≤ prefixBound) :
    tableK p ≤ (1+η) * Krate p (roundRows M) + eCost δ η := by
  rw [K_true_eq,K_rate_eq,Kcells,Kcells]
  refine (sum_le_sum fun x _ => K_pointwise h hη x (hp x)).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (residual_D h)
    (mul_nonneg (mul_nonneg (by positivity) step_pos.le) prefixBound_nonneg))

#print axioms error_element
#print axioms prefixBound_nonneg
#print axioms low_error
#print axioms K_pointwise
#print axioms K_error
end
end PrimeGap37.Helmert.SmallGram

end
