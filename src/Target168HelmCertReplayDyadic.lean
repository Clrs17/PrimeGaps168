import Target168HelmCertReplaySupport
import Target168RoughMassWord

section


/-! target168_helmcert_smalltail.md §13.3. Retain nonempty cut bins.
At total label cost j, a selected item uses an index in 1,...,j. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable (p : Row)
def unitRate (j t : ℕ) : ℝ≥0∞ :=
  if 0 < t ∧ t ≤ j then ENNReal.ofReal (cutD p : ℝ)⁻¹ else 0

theorem d_pos : (0:ℝ) < cutD p := by exact_mod_cast (cut_ok p).2.2.1

theorem rate_le_unit (l : Label) :
    rate (cutB p) l ≤ ENNReal.ofReal (cutD p : ℝ)⁻¹ := by
  unfold rate
  split
  next h =>
    have hl : (cutD p : ℝ) * step ≤ lo (cutB p) l := le_max_left _ _
    have hp := (mul_pos (d_pos p) step_pos).trans_le hl
    have hi : hi l ≤ lo (cutB p) l + step := by
      refine (min_le_right _ _).trans ?_
      rw [add_mul,one_mul]
      exact add_le_add_left (le_max_right _ _) _
    have hs : step ≤ (cutD p : ℝ)⁻¹ * lo (cutB p) l :=
      (le_inv_mul_iff₀ (d_pos p)).mpr hl
    refine ENNReal.ofReal_le_ofReal ((Real.log_le_sub_one_of_pos
      (div_pos (hp.trans h) hp)).trans ?_)
    rw [sub_le_iff_le_add,div_le_iff₀ hp,add_mul,one_mul,add_comm]
    exact hi.trans (add_le_add_right hs _)
  exact zero_le

theorem in_unit {j : ℕ} {l : Label} (hl : l.val ≤ j) :
    rate (cutB p) l ≤ unitRate p j l.val := by
  by_cases h : 0 < l.val
  · rw [unitRate,ite_eq_left (And.intro h hl)]
    exact rate_le_unit p l
  have hd := (cut_ok p).2.2.1
  rw [rate_zero (d:=cutD p) (show cutB p = (cutD p:ℝ)*step from rfl) (by omega)]
  exact zero_le

theorem sum_unit {j : ℕ} (hj : j ≤ 1421) :
    (∑ l : Label, unitRate p j l.val) = ENNReal.ofReal ((j:ℝ)/cutD p) := by
  rw [Fin.sum_univ_eq_sum_range (unitRate p j)]
  have he : (range 1422).filter (fun t => 0 < t ∧ t ≤ j) = Finset.Ico 1 (j+1) := by
    ext t
    simp
    omega
  unfold unitRate
  rw [←sum_filter,he,sum_const,Nat.card_Ico,Nat.add_sub_cancel,
    nsmul_eq_mul,div_eq_mul_inv,ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp

#print axioms d_pos
#print axioms rate_le_unit
#print axioms in_unit
#print axioms sum_unit
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.3. Ordered labels before
the factorial. Only admissible labels, including the empty tuple. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable (p : Row) {k j : ℕ}

theorem ordered_one_le (hj : j ≤ 1421) (k : ℕ) :
    ordered (cutB p) (fun _ => 1) (cutW p) j k ≤
      (ENNReal.ofReal ((j:ℝ)/cutD p))^k := by
  have ha : (ENNReal.ofReal ((j:ℝ)/cutD p))^k =
      ∏ _i : Fin k, ∑ t : Label, unitRate p j t.val := by
    rw [prod_const,card_univ,Fintype.card_fin,sum_unit p hj]
  rw [ha,Fintype.prod_sum (fun _ : Fin k => fun t : Label => unitRate p j t.val),ordered]
  refine sum_le_sum fun x _ => ?_
  by_cases h : size x ≤ j
  · rw [pay,ite_eq_left h,one_mul,rates]
    refine prod_le_prod fun i _ => in_unit p ?_
    exact (single_le_sum (f:=fun i => (x i).val) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans h
  rw [pay,ite_eq_right h,zero_mul]
  exact zero_le

theorem exp_envelope {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∑ i ∈ range n, (i.factorial:ℝ≥0∞)⁻¹ * (ENNReal.ofReal x)^i) ≤
      ENNReal.ofReal (Real.exp x) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Real.sum_le_exp_of_nonneg hx n))
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  have h : (0:ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  rw [ENNReal.ofReal_div_of_pos h,ENNReal.ofReal_pow hx,div_eq_mul_inv,mul_comm]
  simp

def axisExp (j : ℕ) := ENNReal.ofReal (Real.exp ((j:ℝ)/cutD p))

theorem price_sum_le (hj : j ≤ 1421) :
    (∑ a : Fin (base p), priceAt p j a.val) ≤ axisExp p j := by
  have ht := table_eq (cutB p) (cutD p) (fun _ => 1) (cut_ok p).2.2.2.1 hj
  simp only [tableValue,mul_one] at ht
  rw [Fin.sum_univ_eq_sum_range (priceAt p j),base,priceAt,ht]
  refine le_trans ?_ (exp_envelope (div_nonneg (Nat.cast_nonneg j) (d_pos p).le)
    (j/cutD p+1))
  exact sum_le_sum fun i _ => mul_le_mul' le_rfl (ordered_one_le p hj i)

theorem suffix_le (hj : j ≤ 1421) (f : ℕ) : suffixPrice p j f ≤ axisExp p j := by
  refine le_trans ?_ (price_sum_le p hj)
  refine sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  exact zero_le

#print axioms ordered_one_le
#print axioms exp_envelope
#print axioms price_sum_le
#print axioms suffix_le
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.3. The 36 retained rows
and the one positive-label insertion share a single exponential bound. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable (p : Row) {k j : ℕ}

theorem axisExp_mono : Monotone (axisExp p) := by
  intro x y h
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (d_pos p).le))

theorem cumulative_le (hj : j ≤ 1421) (f : ℕ) :
    zTable p j f ≤ (1422:ℝ≥0∞) * axisExp p j := by
  have hm (a : ℕ) (ha : a ∈ range (j+1)) : suffixPrice p a f ≤ axisExp p j := by
    have hs := Nat.le_of_lt_succ (mem_range.mp ha)
    exact (suffix_le p (hs.trans hj) f).trans (axisExp_mono p hs)
  refine (sum_le_sum hm).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul' (by exact_mod_cast (show j+1 ≤ 1422 by omega)) le_rfl

theorem packed_le (x : Slots k) (hx : ∀ i, x i ≤ 1421) :
    (∑ e : Grades p k, packedCost p x e) ≤ axisExp p (∑ i, x i) := by
  have he := Fintype.prod_sum (fun i : Fin k => fun a : Fin (base p) =>
    priceAt p (x i) a.val)
  rw [←show (∏ i : Fin k, ∑ a : Fin (base p), priceAt p (x i) a.val) =
    ∑ e : Grades p k, packedCost p x e from he]
  refine (prod_le_prod (s:=univ) fun i _ => price_sum_le p (hx i)).trans_eq ?_
  unfold axisExp
  rw [Nat.cast_sum,Finset.sum_div,Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]

theorem prefix_exp (x : Slots k) (hx : (∑ i, x i) ≤ 1421) :
    prefixBill p x ≤ 1422 * axisExp p 1421 := by
  have ha (i : Fin k) : x i ≤ 1421 :=
    (single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hx
  have hs := Nat.sub_le 1421 (∑ i, x i)
  refine (sum_le_sum (s:=univ) (fun e : Grades p k => fun _ =>
    mul_le_mul' (le_refl (packedCost p x e))
      (cumulative_le p hs (firstLabel p (totalGrade p e))))).trans ?_
  rw [←sum_mul]
  refine (mul_le_mul' (packed_le p x ha) le_rfl).trans_eq ?_
  rw [mul_left_comm]
  congr 1
  unfold axisExp
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add,←add_div,
    ←Nat.cast_add,Nat.add_sub_of_le hx]

#print axioms axisExp_mono
#print axioms cumulative_le
#print axioms packed_le
#print axioms prefix_exp
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.3. All four upper rows
have d≥45, with no residual condition on the price envelope. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable (p : Row)

theorem real_factor_bound : Real.exp ((1421:ℝ)/cutD p) ≤ 10^14 := by
  have h : (45:ℝ) ≤ cutD p := by
    exact_mod_cast (show 45 ≤ cutD p by fin_cases p <;> decide)
  have he : (1421:ℝ) / cutD p ≤ (32:ℕ)*1 := by
    rw [div_le_iff₀ (d_pos p)]
    norm_num
    linarith
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_nat_mul]
  refine (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le) 32).trans ?_
  norm_num

theorem prefix_fixed (x : Codes 36) (hx : size x ≤ 1421) :
    labelValue (.inserted p) x ≤ prefixBound := by
  rw [label_inserted]
  have hh : 1422 * axisExp p 1421 ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have he := ENNReal.toReal_mono hh (prefix_exp p (vector x) hx)
  rw [ENNReal.toReal_mul,axisExp,ENNReal.toReal_ofReal (Real.exp_pos _).le] at he
  norm_num only [Nat.cast_ofNat,ENNReal.toReal_ofNat] at he
  refine (mul_le_mul_of_nonneg_left he step_pos.le).trans ?_
  unfold prefixBound
  rw [←mul_assoc,mul_comm step]
  exact mul_le_mul_of_nonneg_left (real_factor_bound p) (mul_nonneg (by norm_num) step_pos.le)

theorem K_rounded {M : ℕ → ℚ} {δ η : ℝ} (h : encloses M δ) (hη : 0 < η) :
    tableK p ≤ (1+η) * Krate p (roundRows M) + eCost δ η :=
  K_error h hη (fun x hx => prefix_fixed p x (by omega))

#print axioms real_factor_bound
#print axioms prefix_fixed
#print axioms K_rounded
end
end PrimeGap37.Helmert.SmallGram

end

section



/-! target168_rough_mass.md and target168_helmcert_smalltail.md
§§13.2–5. The dyadic upper word, including the crossing cell 749. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def wordMass (j : ℕ) := (RoughMass.word j : ℚ) / RoughMass.base
def wiggle : ℝ := 1 / (10:ℝ)^18
def frozenError := (1 + wiggle⁻¹) * step * prefixBound *
  (1422*4*RoughMass.delta^2*(37*RoughBook.denom))
def fixedK (p : Row) := (1 + wiggle) * Krate p (roundRows wordMass) + frozenError

theorem wordMass_real (j : ℕ) : (wordMass j : ℝ) = RoughMass.upper j := by
  rw [wordMass,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,←RoughMass.U_word]
  rfl

theorem word_encloses : encloses wordMass RoughMass.delta := by
  constructor
  · intro j hj
    rw [wordMass_real]
    exact ⟨RoughMass.mass_le hj,by linarith only [RoughMass.accurate hj]⟩
  intro j hj
  have h := (wordMass_real j).trans (RoughMass.one_case hj)
  exact_mod_cast h

theorem wiggle_pos : 0 < wiggle := by unfold wiggle; positivity

theorem K_word (hD : D ≤ RoughBook.denom) (p : Row) : tableK p ≤ fixedK p := by
  refine (K_rounded p word_encloses wiggle_pos).trans ?_
  unfold eCost fixedK
  refine add_le_add le_rfl ?_
  have he := wiggle_pos
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by norm_num))
      (by positivity))
    (mul_nonneg (mul_nonneg (by positivity) step_pos.le) prefixBound_nonneg)

theorem frozenError_small : frozenError < 1 / (10:ℝ)^29 := by
  norm_num [frozenError,wiggle,prefixBound,step,RoughMass.delta,RoughBook.denom,RoughBook.ticks]

#print axioms wordMass_real
#print axioms word_encloses
#print axioms wiggle_pos
#print axioms K_word
#print axioms frozenError_small
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.5. Rounding the actual
positive single-label integral. All arithmetic arguments are rational. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def codeScale : ℕ := 2^80
def markAngle (l : Label) : ℚ :=
  let b : ℚ := ((min (2*l.val+2) (1499:ℕ) : ℕ):ℚ)
  (b-2*l.val)/(b+2*l.val)
def logTop (z : ℚ) : ℚ :=
  2*((∑ i ∈ range 9, z^(2*i+1) / (2*i+1:ℚ)) + z^19 / (1-z^2))
def markWord (p : Row) (l : Label) : ℕ :=
  if cutD p ≤ l.val ∧ l.val ≤ 749 then ⌈logTop (markAngle l)*codeScale⌉₊ else 0
variable {p : Row} {l : Label}

theorem code_pos : (0:ℝ) < codeScale := by unfold codeScale; positivity
theorem code_nat : 0 < codeScale := by unfold codeScale; positivity

theorem hi_code (l : Label) :
    ((min (2*l.val+2) (1499:ℕ) : ℕ):ℝ) = 10000 * hi l := by
  by_cases h : 2*l.val+2 ≤ 1499
  · have hl : 2*(l.val:ℝ)+2 ≤ 1499 := by exact_mod_cast h
    rw [min_eq_left h,hi,min_eq_right (by unfold step cap; linarith)]
    push_cast
    unfold step
    ring
  have hl : 1499 ≤ 2*(l.val:ℝ)+2 := by exact_mod_cast (le_of_not_ge h)
  rw [min_eq_right (le_of_not_ge h),hi,min_eq_left (by unfold cap step; linarith)]
  norm_num [cap]

theorem lo_code (h : cutD p ≤ l.val) :
    2*(l.val:ℝ) = 10000 * lo (cutB p) l := by
  have he : cutB p ≤ (l.val:ℝ)*step :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) step_pos.le
  rw [lo,max_eq_right he]
  unfold step
  ring

theorem mark_angle_real (h : cutD p ≤ l.val) :
    (markAngle l:ℝ) = (hi l-lo (cutB p) l)/(hi l+lo (cutB p) l) := by
  simp only [markAngle,Rat.cast_div,Rat.cast_sub,Rat.cast_add,
    Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
  rw [hi_code,lo_code h,←mul_sub,←mul_add]
  exact mul_div_mul_left _ _ (by norm_num : (10000:ℝ) ≠ 0)

theorem logTop_leader {a b : ℝ} (ha : 0 < a) (hb : a < b) {q : ℚ}
    (he : (q:ℝ) = (b-a)/(b+a)) : Real.log (b/a) ≤ (logTop q:ℝ) := by
  have hs : 0 < b+a := add_pos (ha.trans hb) ha
  have h0 : 0 ≤ (q:ℝ) := by rw [he]; exact div_nonneg (sub_nonneg.mpr hb.le) hs.le
  have h1 : (q:ℝ) < 1 := by rw [he,div_lt_one hs]; linarith only [ha]
  have hd : 1-(q:ℝ) ≠ 0 := (sub_pos.mpr h1).ne'
  have hp : (1+(q:ℝ))/(1-q) = b/a := by
    rw [div_eq_iff hd,he]
    field_simp
    ring
  have ht := Real.log_div_le_sum_range_add h0 h1 9
  rw [hp] at ht
  unfold logTop
  push_cast
  linarith only [ht]

#print axioms code_pos
#print axioms code_nat
#print axioms hi_code
#print axioms lo_code
#print axioms mark_angle_real
#print axioms logTop_leader
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.5. The real and ENNReal
statements use the same finite cap and the same positive bin endpoints. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable (p : Row) (l : Label)

theorem mark_support (h : lo (cutB p) l < hi l) :
    cutD p ≤ l.val ∧ l.val ≤ 749 := by
  constructor
  · by_contra! hh
    have hl : ((l.val:ℝ)+1)*step ≤ cutB p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hh) step_pos.le
    exact h.not_ge ((min_le_right _ _).trans (hl.trans (le_max_left _ _)))
  have he : (l.val:ℝ)*step < cap := (le_max_right _ _).trans_lt
    (h.trans_le (min_le_left _ _))
  have hm : (l.val:ℝ) < 750 := by unfold cap step at he; linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hm)

theorem mark_log (h : lo (cutB p) l < hi l) :
    Real.log (hi l / lo (cutB p) l) * codeScale ≤ (markWord p l : ℝ) := by
  have hu := mark_support p l h
  have hp := (cut_ok p).1.trans_le (show cutB p ≤ lo (cutB p) l from le_max_left _ _)
  have hl := logTop_leader hp h (mark_angle_real hu.1)
  refine (mul_le_mul_of_nonneg_right hl code_pos.le).trans ?_
  rw [markWord,ite_eq_left hu]
  have hr : logTop (markAngle l) * codeScale ≤ (⌈logTop (markAngle l)*codeScale⌉₊ : ℚ) :=
    Nat.le_ceil _
  exact_mod_cast hr

theorem mark_cast :
    rate (cutB p) l * (codeScale:ℝ≥0∞) ≤ (markWord p l : ℝ≥0∞) := by
  unfold rate
  split
  next h =>
    have he := ENNReal.ofReal_le_ofReal (mark_log p l h)
    rw [ENNReal.ofReal_mul' code_pos.le] at he
    simpa only [ENNReal.ofReal_natCast] using he
  rw [zero_mul]
  exact zero_le

#print axioms mark_support
#print axioms mark_log
#print axioms mark_cast
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.5. Exact ordinary
nonnegative coefficients and explicit positive rounding before the prefix. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def rawPower (p : Row) (k r : ℕ) : ℕ :=
  ∑ x : Codes k, if size x = r then ∏ i, markWord p (x i) else 0
def orderWord (p : Row) (k r : ℕ) :=
  (rawPower p k r * codeScale) ⌈/⌉ (k.factorial * codeScale^k)
def bandWord (p : Row) (j g : ℕ) :=
  ∑ k ∈ range (j/cutD p+1), ∑ r ∈ range (j+1),
    if grade (cutW p) r k = g then orderWord p k r else 0
attribute [local irreducible] markWord codeScale
variable (p : Row) (k r : ℕ)

theorem power_word :
    coeff (cutB p) k r * (codeScale:ℝ≥0∞)^k ≤ (rawPower p k r : ℝ≥0∞) := by
  rw [coeff_sum,sum_mul,rawPower,Nat.cast_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : size x = r
  · rw [ite_eq_left h,ite_eq_left h,Nat.cast_prod]
    have he : (codeScale:ℝ≥0∞)^k = ∏ _ : Fin k, (codeScale:ℝ≥0∞) := by
      rw [prod_const,card_univ,Fintype.card_fin]
    rw [he,rates,←prod_mul_distrib]
    exact prod_le_prod fun i _ => mark_cast p (x i)
  rw [ite_eq_right h,ite_eq_right h,zero_mul,Nat.cast_zero]

theorem orderWord_le :
    rawPower p k r * codeScale ≤ (k.factorial*codeScale^k) * orderWord p k r := by
  have hd := Nat.mul_pos (Nat.factorial_pos k) (pow_pos code_nat k)
  exact (ceilDiv_le_iff_le_mul hd).mp le_rfl

theorem order_scaled :
    (k.factorial:ℝ≥0∞)⁻¹ * coeff (cutB p) k r * codeScale ≤ (orderWord p k r:ℝ≥0∞) := by
  have hf : (k.factorial:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hu : ((codeScale:ℝ≥0∞)^k) ≠ 0 := by
    exact_mod_cast (show codeScale^k ≠ 0 from (pow_pos code_nat k).ne')
  have ht : (codeScale:ℝ≥0∞)^k ≠ ∞ := by
    rw [←Nat.cast_pow]
    exact ENNReal.natCast_ne_top _
  rw [mul_assoc,ENNReal.inv_mul_le_iff hf (ENNReal.natCast_ne_top _)]
  apply (ENNReal.mul_le_mul_iff_left hu ht).mp
  rw [mul_right_comm (coeff (cutB p) k r)]
  refine (mul_le_mul' (power_word p k r) le_rfl).trans ?_
  rw [mul_right_comm (k.factorial:ℝ≥0∞)]
  exact_mod_cast orderWord_le p k r

#print axioms power_word
#print axioms orderWord_le
#print axioms order_scaled
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.5. Every exact price is
bounded by the same dyadic integer prefix which enters the upper Gram. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def upperLabel (p : Row) (j g : ℕ) := (bandWord p j g : ℝ) / codeScale
attribute [local irreducible] orderWord codeScale
variable (p : Row) (j g : ℕ)

theorem grade_scaled (k : ℕ) :
    (k.factorial:ℝ≥0∞)⁻¹ * byGrade (cutB p) (cutW p) j k g * codeScale ≤
      ((∑ r ∈ range (j+1), if grade (cutW p) r k = g then orderWord p k r else 0:ℕ):ℝ≥0∞) := by
  rw [byGrade,mul_sum,sum_mul,Nat.cast_sum]
  refine sum_le_sum fun r _ => ?_
  split
  · exact order_scaled p k r
  rw [mul_zero,zero_mul,Nat.cast_zero]

theorem band_scaled :
    priceAt p j g * codeScale ≤ (bandWord p j g:ℝ≥0∞) := by
  rw [priceAt,C,sum_mul,bandWord,Nat.cast_sum]
  exact sum_le_sum fun k _ => grade_scaled p j g k

theorem upperLabel_le : (priceAt p j g).toReal ≤ upperLabel p j g := by
  have he := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (band_scaled p j g)
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast] at he
  exact (le_div_iff₀ code_pos).mpr he

theorem upperLabel_nonneg : 0 ≤ upperLabel p j g :=
  ENNReal.toReal_nonneg.trans (upperLabel_le p j g)

def markPolynomial (p : Row) : Polynomial ℕ :=
  ∑ l : Label, Polynomial.monomial l.val (markWord p l)

theorem mark_product {k : ℕ} (x : Codes k) (s : Finset (Fin k)) :
    (∏ i ∈ s, Polynomial.monomial (x i).val (markWord p (x i))) =
    Polynomial.monomial (∑ i ∈ s, (x i).val) (∏ i ∈ s, markWord p (x i)) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,prod_empty,Polynomial.monomial_zero_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi,ih,Polynomial.monomial_mul_monomial]

theorem rawPolynomial (k r : ℕ) :
    ((markPolynomial p)^k).coeff r = rawPower p k r := by
  have he : (markPolynomial p)^k =
      ∏ _i : Fin k, ∑ l : Label, Polynomial.monomial l.val (markWord p l) := by
    rw [prod_const,card_univ,Fintype.card_fin]
    rfl
  rw [he,Fintype.prod_sum (fun _ : Fin k => fun l : Label =>
    Polynomial.monomial l.val (markWord p l)),Polynomial.finsetSum_coeff]
  exact sum_congr rfl fun x _ => by rw [mark_product,Polynomial.coeff_monomial]; rfl

#print axioms grade_scaled
#print axioms band_scaled
#print axioms upperLabel_le
#print axioms upperLabel_nonneg
#print axioms mark_product
#print axioms rawPolynomial
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§13.5,13.7. Every outer
integer lower bound is at least one, even before reading its digits. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPrice (physical units auxCost outer)
open RoughWitness (priceNumerator)
attribute [local irreducible] priceNumerator units codeScale
def protectedPrice (j : ℕ) := if h : j < 1446 then
  max 1 (priceNumerator ⟨j,h⟩).toNat else 1
def auxQuot (j : ℕ) : ℚ := ((996/208+4/89) * 2^28) / protectedPrice j
def steppedQ (y : ℕ) : ℚ :=
  if 20*(y+36) ≤ 26248 then 1 else max 1 ((auxQuot ((20*(y+36)-26249)/2))^2)
def qWord (y : ℕ) := ⌈steppedQ y * codeScale⌉₊
def qPrice (y : ℕ) := (qWord y:ℝ)/codeScale

theorem protected_le {j : ℕ} (hj : j < 1446) :
    0 < protectedPrice j ∧ protectedPrice j ≤ units j := by
  have h := units_ge j hj
  have hp := RoughPrice.units_pos j hj
  rw [protectedPrice,dite_eq_left hj]
  omega

theorem auxQuot_le {j : ℕ} (hj : j < 1446) :
    max 0 (-outer j) ≤ (auxQuot j:ℝ) := by
  obtain ⟨hp,hu⟩ := protected_le hj
  have hq : (auxQuot j:ℝ) = (auxCost * 2^28) / protectedPrice j := by
    norm_num [auxQuot,auxCost]
  rw [hq,outer,neg_div,neg_neg]
  have hv : 0 < (protectedPrice j:ℝ) := by exact_mod_cast hp
  have ha : 0 < auxCost := by norm_num [auxCost]
  exact max_le (by positivity) (div_le_div_of_nonneg_left (by positivity) hv
    (by exact_mod_cast hu))

theorem stepQ_major {y : ℕ} (hy : y ≤ 1421) : upperCost y ≤ (steppedQ y:ℝ) := by
  by_cases h : 20*(y+36) ≤ 26248
  · have hp : 0 < physical (20*(y+36)) := by
      rw [physical,ite_eq_left h]
      exact (RoughPrice.inner_range _).1
    rw [upperCost,max_eq_left (neg_nonpos.mpr hp.le),steppedQ,ite_eq_left h]
    norm_num
  have he : (20*(y+36)-26249)/2 < 1446 := by omega
  rw [steppedQ,ite_eq_right h,upperCost,physical,ite_eq_right h]
  push_cast
  exact max_le_max le_rfl (pow_le_pow_left₀ (le_max_left _ _) (auxQuot_le he) _)

theorem upperCost_q {y : ℕ} (hy : y ≤ 1421) : upperCost y ≤ qPrice y := by
  refine (stepQ_major hy).trans ((le_div_iff₀ code_pos).mpr ?_)
  have ht : steppedQ y * codeScale ≤ (qWord y : ℚ) := Nat.le_ceil _
  exact_mod_cast ht

theorem q_nonneg (y : ℕ) : 0 ≤ qPrice y :=
  div_nonneg (Nat.cast_nonneg _) code_pos.le

#print axioms protected_le
#print axioms auxQuot_le
#print axioms stepQ_major
#print axioms upperCost_q
#print axioms q_nonneg
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§13.5,13.7. Pass from C to
the true two-directional inserted prefix and preserve the multiplier h. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def suffixWord (p : Row) (j f : ℕ) :=
  ∑ a : Fin (base p), if f ≤ a.val then bandWord p j a.val else 0
def zWord (p : Row) (y f : ℕ) := ∑ j ∈ range (y+1), suffixWord p j f
def labelZ (p : Row) (y g : ℕ) :=
  (zWord p (1421-y) (firstLabel p g):ℝ) / codeScale

attribute [local irreducible] codeScale bandWord
variable (p : Row)

theorem suffix_scaled (j f : ℕ) :
    suffixPrice p j f * codeScale ≤ (suffixWord p j f:ℝ≥0∞) := by
  rw [suffixPrice,sum_mul,suffixWord,Nat.cast_sum]
  refine sum_le_sum fun a _ => ?_
  split
  · exact band_scaled p j _
  rw [zero_mul,Nat.cast_zero]

theorem z_scaled (y f : ℕ) :
    zTable p y f * codeScale ≤ (zWord p y f:ℝ≥0∞) := by
  rw [zTable,sum_mul,zWord,Nat.cast_sum]
  exact sum_le_sum fun j _ => suffix_scaled p j f

theorem select_upper (y g : ℕ) :
    selectGrade (.inserted p) y g ≤ step * labelZ p y g := by
  have he := ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
    (z_scaled p (1421-y) (firstLabel p g))
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast] at he
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ code_pos).mpr he) step_pos.le

theorem labelZ_nonneg (y g : ℕ) : 0 ≤ labelZ p y g :=
  div_nonneg (Nat.cast_nonneg _) code_pos.le

#print axioms suffix_scaled
#print axioms z_scaled
#print axioms select_upper
#print axioms labelZ_nonneg
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§13.5,13.8. The actual signed
integer matrices at the same stamp as the real coefficient extraction. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)


def profileScale : ℕ := 2^42
def gramScale : ℕ := codeScale * profileScale^2
def liftAt (p : Row) (a : Mark (some p)) := (gramScale:ℝ) * upperLabel p a.1.val a.2.val
def Zentry (p : Row) (l t : Slot) (a : Mark (some p)) : ℤ :=
  (bandWord p a.1.val a.2.val:ℤ) * RoughWitness.profile l a.1.val * RoughWitness.profile t a.1.val
def Zmatrix (p : Row) (l t : Slot) : Polynomial ℤ :=
  ∑ a : Mark (some p), Polynomial.monomial (stamp (some p) a) (Zentry p l t a)
def Zsame (p : Row) (l t : Slot) (k : ℕ) := Zmatrix p l t * Zmatrix p 0 0 ^ (k-1)
def Zdiff (p : Row) (l t : Slot) (k : ℕ) :=
  Zmatrix p l 0 * Zmatrix p 0 t * Zmatrix p 0 0 ^ (k-2)
def Zgram (p : Row) (l t : Slot) (k : ℕ) :=
  Zsame p l t k + (k-1) • Zdiff p l t k
variable {k : ℕ}
def Zpair (p : Row) (l t : Slot) (a d : Fin k) :=
  ∏ i, Zmatrix p (active l a i) (active t d i)
def liftVolume (p : Row) (z : Pattern (some p) k) := ∏ i, liftAt p (z i)
attribute [local irreducible] bandWord codeScale RoughWitness.profile

theorem profile_pos : (0:ℝ) < profileScale := by unfold profileScale; positivity
theorem gram_pos : (0:ℝ) < gramScale := by
  rw [gramScale,Nat.cast_mul,Nat.cast_pow]
  exact mul_pos code_pos (pow_pos profile_pos _)

theorem entry_real (p : Row) (l t : Slot) (a : Mark (some p)) :
    (Zentry p l t a:ℝ) = liftAt p a * phi l a.1.val * phi t a.1.val := by
  simp only [Zentry,Int.cast_mul,Int.cast_natCast,liftAt,upperLabel,phi,scaled,
    gramScale,Nat.cast_mul,Nat.cast_pow,profileScale,Nat.cast_ofNat]
  have hp := code_pos
  field_simp

theorem lift_le (p : Row) (z : Pattern (some p) k) :
    (gramScale:ℝ)^k * volumeAt (some p) z ≤ liftVolume p z := by
  have he : (gramScale:ℝ)^k = ∏ _ : Fin k, (gramScale:ℝ) := by
    rw [prod_const,card_univ,Fintype.card_fin]
  rw [he,volumeAt,←prod_mul_distrib,liftVolume]
  exact prod_le_prod₀ (fun i _ => mul_nonneg gram_pos.le (amount_nonneg _ _))
    (fun i _ => mul_le_mul_of_nonneg_left (upperLabel_le p _ _) gram_pos.le)

#print axioms profile_pos
#print axioms gram_pos
#print axioms entry_real
#print axioms lift_le
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.8. Same and distinct owners
are combined in ℤ before any inequality is applied to the Gram sum. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable (p : Row) (l t : Slot) {k : ℕ}
attribute [local irreducible] Zmatrix Zsame Zdiff Zgram

theorem Zpair_same (a : Fin k) : Zpair p l t a a = Zsame p l t k := by
  unfold Zpair Zsame
  generalize Zmatrix p = V
  rw [←mul_prod_erase _ _ (mem_univ a)]
  have he :
      (∏ i ∈ univ.erase a, V (active l a i) (active t a i)) =
        ∏ _i ∈ univ.erase a, V 0 0 := by
    refine prod_congr rfl fun i hi => ?_
    simp [active,(mem_erase.mp hi).1]
  rw [he,prod_const,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]
  simp [active]

theorem Zpair_diff {a d : Fin k} (h : d ≠ a) : Zpair p l t a d = Zdiff p l t k := by
  have hd := mem_erase.mpr (And.intro h (mem_univ d))
  unfold Zpair Zdiff
  generalize Zmatrix p = V
  rw [←mul_prod_erase _ _ (mem_univ a),←mul_prod_erase _ _ hd]
  have he :
      (∏ i ∈ (univ.erase a).erase d, V (active l a i) (active t d i)) =
        ∏ _i ∈ (univ.erase a).erase d, V 0 0 := by
    refine prod_congr rfl fun i hi => ?_
    simp [active,(mem_erase.mp hi).1,(mem_erase.mp (mem_erase.mp hi).2).1]
  rw [he,prod_const,card_erase_of_mem hd,card_erase_of_mem (mem_univ a),
    card_univ,Fintype.card_fin,Nat.sub_sub]
  simp [active,h,Ne.symm h,mul_assoc]

theorem Zpair_sum (a : Fin k) : ∑ d, Zpair p l t a d = Zgram p l t k := by
  have hs := Zpair_same p l t a
  unfold Zgram
  have he :
      (∑ d ∈ univ.erase a, Zpair p l t a d) = ∑ _d ∈ univ.erase a, Zdiff p l t k :=
    sum_congr rfl fun _ hd => Zpair_diff p l t (mem_erase.mp hd).1
  generalize Zpair p l t a = F at *
  generalize Zsame p l t k = A at *
  generalize Zdiff p l t k = D at *
  rw [←add_sum_erase _ _ (mem_univ a),hs,he,sum_const,card_erase_of_mem (mem_univ a),
    card_univ,Fintype.card_fin]

theorem Zpair_total (k : ℕ) : (∑ a : Fin k, ∑ d, Zpair p l t a d) = k • Zgram p l t k := by
  simp only [Zpair_sum,sum_const,card_univ,Fintype.card_fin]

#print axioms Zpair_same
#print axioms Zpair_diff
#print axioms Zpair_sum
#print axioms Zpair_total
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.8. Lift the exact integer
coefficient at a single stamp. The square is taken after summing positions. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

variable {k : ℕ}
attribute [local irreducible] Zentry liftAt phi

theorem Zmono (f : Fin k → ℕ) (v : Fin k → ℤ) (s : Finset (Fin k)) :
    (∏ i ∈ s, Polynomial.monomial (f i) (v i)) =
    Polynomial.monomial (∑ i ∈ s, f i) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,prod_empty,Polynomial.monomial_zero_one]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi,ih,Polynomial.monomial_mul_monomial]

theorem Zpair_expand (p : Row) (l t : Slot) (a d : Fin k) :
    Zpair p l t a d = ∑ z : Pattern (some p) k, Polynomial.monomial
      (stamped (some p) z) (∏ i, Zentry p (active l a i) (active t d i) (z i)) := by
  unfold Zpair Zmatrix
  rw [Fintype.prod_sum (fun i => fun v : Mark (some p) =>
    Polynomial.monomial (stamp (some p) v)
      (Zentry p (active l a i) (active t d i) v))]
  exact sum_congr rfl fun _ _ => Zmono _ _ univ

theorem Zpair_coeff (p : Row) (l t : Slot) (a d : Fin k) (r : ℕ) :
    (((Zpair p l t a d).coeff r):ℝ) = ∑ z : Pattern (some p) k,
      if stamped (some p) z = r then liftVolume p z * line phi l a (labelAt (some p) z) *
        line phi t d (labelAt (some p) z) else 0 := by
  rw [Zpair_expand,Polynomial.finsetSum_coeff,Int.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Polynomial.coeff_monomial]
  split
  · simp only [Int.cast_prod,entry_real,line,labelAt,liftVolume,←prod_mul_distrib]
  rw [Int.cast_zero]

theorem Zgram_coeff (p : Row) (l t : Slot) (k r : ℕ) :
    (k:ℝ) * (Zgram p l t k).coeff r = ∑ z : Pattern (some p) k,
      if stamped (some p) z = r then liftVolume p z * row phi l (labelAt (some p) z) *
        row phi t (labelAt (some p) z) else 0 := by
  have h := congrArg (fun A : Polynomial ℤ => A.coeff r) (Zpair_total p l t k).symm
  rw [Polynomial.coeff_smul] at h
  simp only [Polynomial.finsetSum_coeff,nsmul_eq_mul] at h
  have he := congrArg (fun X : ℤ => (X:ℝ)) h
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_sum,Zpair_coeff] at he
  rw [he]
  let f (a d : Fin k) (z : Pattern (some p) k) :=
    if stamped (some p) z = r then liftVolume p z * line phi l a (labelAt (some p) z) *
        line phi t d (labelAt (some p) z) else 0
  have hs (a : Fin k) : (∑ d, ∑ z, f a d z) = ∑ z, ∑ d, f a d z := sum_comm
  change (∑ a, ∑ d, ∑ z, f a d z) = _
  simp_rw [hs]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : stamped (some p) z = r
  · simp only [f,hz,ite_true,row,mul_sum,sum_mul]
    exact sum_comm
  simp only [f,hz,ite_false,sum_const_zero]

#print axioms Zmono
#print axioms Zpair_expand
#print axioms Zpair_coeff
#print axioms Zgram_coeff
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§13.7–8. Compare only complete
squares at the given encoded exponent. Retain the external weight at y. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def Zread (p : Row) (α : Entries) (k y g : ℕ) :=
  ∑ l, ∑ t, α l y * α t y * (Zgram p l t k).coeff (base p*y+g)

attribute [local irreducible] phi Zgram liftVolume
variable (p : Row) (α : Entries) (k y g : ℕ)

theorem Zread_value :
    (k:ℝ) * Zread p α k y g = ∑ z : Pattern (some p) k,
      if stamped (some p) z = base p*y+g then
        liftVolume p z * atCells phi α y (labelAt (some p) z)^2 else 0 := by
  let r := base p*y+g
  let f := fun (l t : Slot) (z : Pattern (some p) k) => α l y * α t y *
    (if stamped (some p) z = r then liftVolume p z *
      row phi l (labelAt (some p) z) * row phi t (labelAt (some p) z) else 0)
  have he (l t : Slot) :
      (k:ℝ) * (α l y * α t y * (Zgram p l t k).coeff r) = ∑ z, f l t z := by
    rw [mul_left_comm,Zgram_coeff,mul_sum]
  have ho (l : Slot) : (∑ t, ∑ z, f l t z) = ∑ z, ∑ t, f l t z := sum_comm
  unfold Zread
  simp only [mul_sum]
  dsimp only [r] at he
  simp_rw [he,ho]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : stamped (some p) z = base p*y+g
  · simp only [f,r,h,ite_true]
    exact square_expand phi α y (labelAt (some p) z) _
  simp [f,r,h]

theorem lifted_upper (hk : 0 < k) :
    (gramScale:ℝ)^k * contracted (some p) phi α k y g ≤ Zread p α k y g := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hk)
  rw [mul_left_comm,contracted_value,Zread_value,mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases h : stamped (some p) z = base p*y+g
  · have ht : stamped (some p) z = width (some p)*y+g := h
    erw [ite_eq_left ht, ite_eq_left h, ←mul_assoc]
    exact mul_le_mul_of_nonneg_right (lift_le p z) (sq_nonneg _)
  have ht : stamped (some p) z ≠ width (some p)*y+g := h
  erw [ite_eq_right ht,ite_eq_right h,mul_zero]

theorem contracted_nonneg (hk : 0 < k) :
    0 ≤ contracted (some p) phi α k y g := by
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos (α:=ℝ) |>.mpr hk)
  rw [contracted_value]
  apply sum_nonneg
  intro z _
  split
  · exact mul_nonneg (volumeAt_nonneg _ _) (sq_nonneg _)
  exact le_rfl

theorem Zread_nonneg (hk : 0 < k) : 0 ≤ Zread p α k y g :=
  (mul_nonneg (pow_nonneg gram_pos.le _) (contracted_nonneg p α k y g hk)).trans
    (lifted_upper p α k y g hk)

#print axioms Zread_value
#print axioms lifted_upper
#print axioms contracted_nonneg
#print axioms Zread_nonneg
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§13.5,13.8. Exactly the signed
integer row obtained from the original nine pairs of profile and weight. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def eraseScale : ℕ := 36 * RoughMass.base * profileScale^2
def eraseTail (j y : ℕ) : ℤ :=
  ∑ l : Slot, RoughWitness.profile l j * RoughWitness.weight l (y+j)
def eraseLocal (j : ℕ) (l : Slot) (y : ℕ) : ℤ :=
  36 * RoughWitness.profile 0 j * RoughWitness.weight l (y+j) +
    if l = 0 then eraseTail j y else 0
def eraseWord : IntegerTable := fun l y =>
  ∑ j ∈ range (1421-y+1), (RoughMass.word j:ℤ) * eraseLocal j l y

attribute [local irreducible] RoughWitness.profile RoughWitness.weight RoughMass.word
  profileScale

theorem erase_pos : (0:ℝ) < eraseScale := by
  rw [eraseScale,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_pos (mul_pos (by norm_num) RoughMass.base_pos) (pow_pos profile_pos _)

theorem phi_scale (l : Slot) (j : ℕ) :
    (RoughWitness.profile l j : ℝ) = profileScale * phi l j := by
  have hv : phi l j = (RoughWitness.profile l j:ℝ) / profileScale := by
    rw [profileScale,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [hv,mul_div_cancel₀ _ profile_pos.ne']

theorem theta_scale (l : Slot) (j : ℕ) :
    (RoughWitness.weight l j : ℝ) = profileScale * theta l j := by
  have hv : theta l j = (RoughWitness.weight l j:ℝ) / profileScale := by
    rw [profileScale,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [hv,mul_div_cancel₀ _ profile_pos.ne']

theorem eraseTail_real (j y : ℕ) :
    (eraseTail j y:ℝ) = (profileScale:ℝ)^2 * erasedPart phi theta j y := by
  rw [eraseTail,Int.cast_sum,erasedPart,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Int.cast_mul,phi_scale,theta_scale]
  ring

theorem eraseLocal_real (j : ℕ) (l : Slot) (y : ℕ) :
    (eraseLocal j l y:ℝ) = 36 * (profileScale:ℝ)^2 * localRows phi theta j l y := by
  rw [eraseLocal,localRows]
  by_cases hl : l = 0
  · rw [ite_eq_left hl,ite_eq_left hl]
    push_cast
    rw [phi_scale,theta_scale,eraseTail_real]
    ring
  rw [ite_eq_right hl,ite_eq_right hl]
  push_cast
  rw [phi_scale,theta_scale]
  ring

theorem eraseWord_real (l : Slot) (y : ℕ) :
    (eraseWord l y:ℝ) = eraseScale * roundRows wordMass l y := by
  rw [eraseWord,Int.cast_sum,roundRows,withGrid,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul,Int.cast_natCast,eraseLocal_real,eraseScale,wordMass]
  push_cast
  have hb := RoughMass.base_pos
  field_simp

#print axioms erase_pos
#print axioms phi_scale
#print axioms theta_scale
#print axioms eraseTail_real
#print axioms eraseLocal_real
#print axioms eraseWord_real
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.8. Explicit raw integer
at one stamp and the integer readout for the two upper-tail rows. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def Zraw (p : Row) (v : IntegerTable) (k y g : ℕ) :=
  ∑ l, ∑ t, v l y * v t y * (Zgram p l t k).coeff (base p*y+g)
def Zfactor (d k : ℕ) := d^2 * gramScale^k
def Zselected (p : Row) (v : IntegerTable) (k y : ℕ) :=
  ∑ g : Fin (base p), if minimum p ≤ g.val then Zraw p v k y g.val else 0
variable {v : IntegerTable} {α : Entries} {d k : ℕ}
attribute [local irreducible] Zgram gramScale

theorem Zfactor_pos (k : ℕ) (hd : 0 < (d:ℝ)) : 0 < (Zfactor d k:ℝ) := by
  rw [Zfactor,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  exact mul_pos (pow_pos hd _) (pow_pos gram_pos _)

theorem Zraw_real (p : Row) (k y g : ℕ)
    (hv : ∀ l y, (v l y:ℝ) = d * α l y) :
    (Zraw p v k y g:ℝ) = (d:ℝ)^2 * Zread p α k y g := by
  rw [Zraw,Int.cast_sum,Zread,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Int.cast_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Int.cast_mul,Int.cast_mul,hv,hv]
  ring

theorem Zraw_upper (p : Row) (y g : ℕ) (hk : 0 < k)
    (hv : ∀ l y, (v l y:ℝ) = d * α l y) :
    (Zfactor d k:ℝ) * contracted (some p) phi α k y g ≤ (Zraw p v k y g:ℝ) := by
  rw [Zraw_real p _ _ _ hv,Zfactor,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (lifted_upper p α k y g hk) (sq_nonneg _)

theorem Zraw_nonneg (p : Row) (y g : ℕ) (hk : 0 < k)
    (hv : ∀ l y, (v l y:ℝ) = d * α l y) : 0 ≤ (Zraw p v k y g:ℝ) := by
  rw [Zraw_real p _ _ _ hv]
  exact mul_nonneg (sq_nonneg _) (Zread_nonneg p α k y g hk)

theorem Zselected_upper (p : Row) (y : ℕ) (hk : 0 < k)
    (hv : ∀ l y, (v l y:ℝ) = d * α l y) :
    (Zfactor d k:ℝ) * pricedGram (.marked p) phi α k y ≤
      (Zselected p v k y:ℝ) := by
  rw [pricedGram,mul_sum,Zselected,Int.cast_sum]
  refine sum_le_sum fun g _ => ?_
  rw [selectGrade]
  split
  · rw [one_mul]
    exact Zraw_upper p y g.val hk hv
  rw [zero_mul,mul_zero,Int.cast_zero]

#print axioms Zfactor_pos
#print axioms Zraw_real
#print axioms Zraw_upper
#print axioms Zraw_nonneg
#print axioms Zselected_upper
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.8. The exact two further
dyadic divisors for K are the signed-price cap and the inserted prefix. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def Zinserted (p : Row) (y : ℕ) :=
  ∑ g : Fin (base p), (qWord y:ℤ) * (zWord p (1421-y) (firstLabel p g.val):ℤ) *
    Zraw p eraseWord 36 y g.val
def Kcore := codeScale^2 * Zfactor eraseScale 36
attribute [local irreducible] codeScale Zfactor gramScale eraseWord phi contracted
variable (p : Row) {y : ℕ}

theorem Zinserted_scale (g : ℕ) :
    (codeScale:ℝ)^2 * (qPrice y * (step * labelZ p y g * (Zraw p eraseWord 36 y g:ℝ))) =
    step * (((qWord y:ℤ) * (zWord p (1421-y) (firstLabel p g):ℤ) *
      Zraw p eraseWord 36 y g : ℤ):ℝ) := by
  rw [qPrice,labelZ]
  push_cast
  have hp := code_pos
  field_simp

theorem Zinserted_upper (hy : y ≤ 1421) :
    (Kcore:ℝ) * (upperCost y * pricedGram (.inserted p) phi (roundRows wordMass) 36 y) ≤
      step * (Zinserted p y:ℝ) := by
  rw [pricedGram,mul_sum,mul_sum,Zinserted,Int.cast_sum,mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [←Zinserted_scale,Kcore,Nat.cast_mul,Nat.cast_pow,mul_assoc]
  rw [mul_left_comm (Zfactor eraseScale 36:ℝ),mul_left_comm (Zfactor eraseScale 36:ℝ)]
  have hZ := Zraw_upper p y g.val (by decide : 0 < 36) eraseWord_real
  have hz := mul_nonneg (Zfactor_pos 36 erase_pos).le
    (contracted_nonneg p (roundRows wordMass) 36 y g.val (by decide))
  have hg := mul_le_mul (select_upper p y g.val) hZ hz
    (mul_nonneg step_pos.le (labelZ_nonneg p y g.val))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (upperCost_q hy) hg (mul_nonneg (select_nonneg _ _ _) hz)
      (q_nonneg y)) (sq_nonneg _)

#print axioms Zinserted_scale
#print axioms Zinserted_upper
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.8. One common integer
criterion for the exact I,J charges and the K charge before its error. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def rawI (p : Row) := ∑ y ∈ range 1422, Zselected p RoughWitness.weight 37 y
def rawJ (p : Row) := ∑ y ∈ range 1422, Zselected p eraseWord 36 y
def rawK (p : Row) := ∑ y ∈ range 1422, Zinserted p y
def denI := Zfactor profileScale 37
def denJ := 5000 * Zfactor eraseScale 36
def denK := 5000^2 * Kcore
attribute [local irreducible] phi theta trialAt codeScale Zfactor gramScale eraseScale
variable (p : Row)

theorem Iden_pos : (0:ℝ) < denI := Zfactor_pos 37 profile_pos
theorem Jden_pos : (0:ℝ) < denJ := by
  rw [denJ,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_pos (by norm_num) (Zfactor_pos 36 erase_pos)
theorem Kden_pos : (0:ℝ) < denK := by
  rw [denK,Nat.cast_mul,Kcore,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_pos (by norm_num) (mul_pos (pow_pos code_pos _) (Zfactor_pos 36 erase_pos))

theorem real_J_eq (x : Codes 36) :
    labelValue (.marked p) x * trialAt phi (erasedRows phi theta) (vector x)^2 =
    labelValue (.marked p) x * trialAt phi (roundRows wordMass) (vector x)^2 := by
  by_cases h : labelValue (.marked p) x = 0
  · simp only [h,zero_mul]
  have hs := (j_insert_index h (Nat.zero_le _)).1
  have he := residual_out word_encloses x (by omega)
  rw [residual,sub_eq_zero] at he
  rw [he]

theorem J_unit_eq {y : ℕ} (hy : y ≤ 1421) :
    jointUnit (.marked p) phi theta y =
    36 * step * pricedGram (.marked p) phi (roundRows wordMass) 36 y := by
  have ht := priced_formula (.marked p) phi (erasedRows phi theta) 36 hy
  have hu := priced_formula (.marked p) phi (roundRows wordMass) 36 hy
  norm_num only [Nat.cast_ofNat] at ht hu
  rw [jointUnit,mul_comm (36:ℝ) step,mul_assoc,mul_assoc,ht,hu]
  simp_rw [real_J_eq]

theorem rawI_upper : (denI:ℝ) * tableI p ≤ (rawI p:ℝ) := by
  rw [tableI,mul_sum,rawI,Int.cast_sum]
  exact sum_le_sum fun y _ => Zselected_upper p y (by decide : 0 < 37) theta_scale

theorem rawJ_upper : (denJ:ℝ) * tableJ p ≤ 36 * (rawJ p:ℝ) := by
  rw [tableJ,mul_sum,rawJ,Int.cast_sum,mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [J_unit_eq p (Nat.le_of_lt_succ (mem_range.mp hy)),denJ,Nat.cast_mul,Nat.cast_ofNat]
  have he := mul_le_mul_of_nonneg_left (Zselected_upper p y (by decide : 0 < 36)
    eraseWord_real) (by norm_num : (0:ℝ) ≤ 36)
  unfold step
  linarith only [he]

theorem rawK_upper :
    (denK:ℝ) * Krate p (roundRows wordMass) ≤ 36 * (rawK p:ℝ) := by
  rw [Krate,mul_sum,rawK,Int.cast_sum,mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [denK,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have he := Zinserted_upper p (Nat.le_of_lt_succ (mem_range.mp hy))
  unfold step at he ⊢
  linarith only [he]

#print axioms Iden_pos
#print axioms Jden_pos
#print axioms Kden_pos
#print axioms real_J_eq
#print axioms J_unit_eq
#print axioms rawI_upper
#print axioms rawJ_upper
#print axioms rawK_upper
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §13.8. Convert the final
three exact signed integer comparisons to the original real tick limits. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughBook (ticks)
def WordReceipt (p : Row) : Prop :=
  10^12 * rawI p ≤ (Iend p:ℤ) * denI ∧
  36 * 10^12 * rawJ p ≤ (Jend p:ℤ) * denJ ∧
  36 * 10^20 * rawK p + (denK:ℤ) ≤ 10^8 * (Kend p:ℤ) * denK
attribute [local irreducible] rawI rawJ rawK denI denJ denK tableI tableJ Krate
  Iend Jend
variable {p : Row}

theorem I_credited (h : WordReceipt p) : tableI p ≤ ticks (Iend p) := by
  have hc : (10:ℝ)^12 * rawI p ≤ (Iend p:ℝ) * denI := by exact_mod_cast h.1
  apply le_of_mul_le_mul_left _ Iden_pos
  unfold ticks
  linarith only [hc,rawI_upper p]

theorem J_credited (h : WordReceipt p) : tableJ p ≤ ticks (Jend p) := by
  have hc : (36:ℝ)*10^12 * rawJ p ≤ (Jend p:ℝ) * denJ := by exact_mod_cast h.2.1
  apply le_of_mul_le_mul_left _ Jden_pos
  unfold ticks
  linarith only [hc,rawJ_upper p]

theorem K_low (h : WordReceipt p) :
    Krate p (roundRows wordMass) + 1/(10:ℝ)^20 ≤ ticks (Kend p) := by
  have hc : (36:ℝ)*10^20 * rawK p + denK ≤ (10:ℝ)^8 * Kend p * denK := by
    exact_mod_cast h.2.2
  apply le_of_mul_le_mul_left _ Kden_pos
  unfold ticks
  linarith only [hc,rawK_upper p]

theorem K_tick_small (p : Row) : ticks (Kend p) ≤ 1/1000 := by
  fin_cases p <;> norm_num [Kend,ticks]

theorem K_credited (hD : D ≤ RoughBook.denom) (h : WordReceipt p) :
    tableK p ≤ ticks (Kend p) := by
  refine (K_word hD p).trans ?_
  unfold fixedK wiggle
  linarith only [K_low h,K_tick_small p,frozenError_small]

theorem transfer_integer (hD : D ≤ RoughBook.denom) (h : ∀ p : Row, WordReceipt p) :
    tableReceipt :=
  fun a => ⟨I_credited (h a),J_credited (h a),K_credited hD (h a)⟩

theorem through_integer (hD : D ≤ RoughBook.denom) (h : ∀ p : Row, WordReceipt p) :
    signedBase - upperCuts - GateAuditFailures.Jfail fixed / divisor ≤ tierSigned true :=
  transferred (transfer_integer hD h)

#print axioms I_credited
#print axioms J_credited
#print axioms K_low
#print axioms K_tick_small
#print axioms K_credited
#print axioms transfer_integer
#print axioms through_integer
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§13.8–9. Integer tick comparisons
for all twelve computed numerators, generated by target168_helmcert_ticks.py.
The separate coefficient identities have not been used for readout_ticks. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

def readoutI : Row → ℤ := ![
  265982336914679348817080922382123388312816110800519477131909520934598308947241576337260617468664873145226725596012174234928501096063479047843667542787341338054710428978429174198391718853793724459151719387884548051042727841308513918757189878257509913377626343244846397223696525048650304534418780489976954809988049134145075701643508461586587558072198117338524565826571841303565335667011463826407956340846353776235287973993741524544980401784202001697622862806054287265248538563265691263419918795133792031751724261294092594774716094223382681838352485059530253583270653792046801544286975080390447228851135864134677605086405691745489684440946828719036381729391664567077222115349065759504448231275538794606992932691032464987151403497469428166120076709929185127949299851077951973199237847672120092765721957369316139435752240457946593792911553008347054966486116980054921181476909538206881078034652164123536088421575634158587261925383358834511620720794433517785680273651286669498415428539517415584852063890236235717115675856381770794132030704958359027679235176518286910377969149234179580603629007746443371164450504187693819651900878224852840009430380877755036852676942716333986722460690736802105331144128296461848971405945735304248496154560544352511407881846774966897282269238686726215545323982507677354230928476204198460833576166059432930077407430611480470724108649957038048689267413264943520691307584541318414547316216165019919099525524149916764308219775543562704122032142394476888971940074721363607253512676145205641996187374685251271287529423686533068927486024428680087801240445339781547159023647783104599116182111331468985829248632674970491380889503965970979597861447921626609969543035819826546620998801259872325461812429269679632009094914221077614268857524046594905020384682215360371863962339382187925560974839341688421965584036387959689696771575906304,
  95138009079858762712037315297414403374405812629896932918864286795274767114684208831234763504170890059483071287163651630384228995131832170485625476636724198370085256817868700464098310973454854265920845938192171500861433455474091904512381177184871342982720407370024613360311113712583869731071584434390480202354747149426919849738647455698366874603711290502003464962967153971075770604314780997669234451512125737160857564631031853739195319937625618680020519981219541004922943002873563728314379529097124716266894489377743187165030081832675871992696664388831288706040863177566751392063294151062220074459872217048759122418780539997405657952482558081190565815019232658725952548316167845090218832511986759102207230025948009614571063811404868663491330306699811148943845328106331299122728737474152919249936569894720849731029987970153468465347989453400627570493040027861797568237939987194683866302942179932476016306422815310551901550217442527220805785710784229109258381355589118194102863266674585039008648991627740225767442836733992868571555276404049970840729780867274907185304156850687646561916902046098554989792862498283064792584701567225223342655052790989204191743980164358501681731414705646915293949721898052408592710792279016313583469441160396348211376956674630926606243655516054293562204163173142709298603370148263638192344404014099250266793180760812489593978667115765593905786946935029961264408964199456805366743794121219938633497748279958457210410631810210070723544222237620055940046944258461302539480516147266636160535293511669858953817078779578026500324031667669383474226289538049873108289100146212958321276814757210560547611773527801107588518649750129166238144880921976466736464607448225990398506298236049160955648696889962988510633235401094046050276973768082379944722020318210744721702571537742388263359103743055258763374190829771661579048819097600,
  24006450080764857284631328508645011099088204216873954836620603933613668783057981361093985983288839387465957085375020743304667414606751874194566033210544779236454981863269037346710036890486461810452472291913181824484853425797701792691865457116201907389766715057560500498796849926897338406455396222926142040834505301081757642303276651610440513418734076175197775523467412053387871481743877992368710043896223700160082560241238394429536006563995862926030737816961775149670411099344293045569416808987103273071981698836943412611749790801076494769127973020865011641313658955955906415442129163008641015734332726712208414444074608057272229770131134635496873059035827277520334807836070898427107585153318886131596992638686324007344672844354970978022546788097186497427217335026965874396003764227178621449909981710221397650790822539926991304306609020417335981656397617631700640777991641870664718765814870075376127445560165936545176087868564080391708101452337220925088707187369835875689171073740302103175208521216512353616542003468545648613472532858494668185651182370764569238384057698471877575771168266036209853024808217625606504944715039415064422506994274070236833584811672298441609868990315924060587171794292850482764546633775673910340992644754494573897897732235210254613253471812465278718057973877278460773369576434550439119896021313053852167641527798739318990869148271759947792589527629281101236229294415821104453792009331173409049376594044548463663652397201185350443878291379467335417228453323183018388337532926919625520084971265928619768605717441279728920247390815310953168847114926776399030491576010317467411260611934286830531902388216855752801004073949755242916032581890197054771671166954658790868616801143116527394711189435261559485146146141683377557456718669661772939038062528613533659801446372376432610128512961084931817850782155709971858135577526272,
  13971321807897648474449100215714628197038900623204527413072241816648670964337004629962186727878180315622129925063712686649728339103089391151475376106751639189647857474004992093425318156950285083188852897876903798383146173986867503184836608088597016230164424783370625873778096096033884391898223859978664828914431442585411657888169731222617554217408313243500968776942952331633011135152571896154365268121672102216124790771310220516791001911942547253377478820782835978837991310350218244036620357930693703608343940316023664030680863457149339519687611367257693590817235605097887985174691315020910048703561107763284900014077136516642850164803434115253989916771291915029802027223174428830337880729389228549167813386302005242477916018332845942346053744221763918797145697764852614070129575863239390796133936980848909664034924896084947639182161227087302753849039600105925346938540927757133711541657654297356970652213644280477626504892628872680653441506497089873593102840500001767492486029936448670628870227618545697435827427546916776497126118461654919725336512084693960082353794424474942689987267039513708419664716995680986448285624209111917182052325184486820834540182266888676453391895132925274042242687861798849381462149608141235574974651651056381341543497854088878798677227250984730910436203405893800678113748376536088327122212143142021575013660973851948012393824869330507355045740666751862917766745552258517913238849269445161548086612750819547625392640606566844310026059560208045066066534349010205595342293978709396152989049072944982391771075256986018203290939510341916158774890430798558909020571054513718008882237390726954350937524719788838036878629144120097185857446660686587915079329389056492544063235030353910264900523244800439738782996357034222738448184434138519443143600246100691753238205474551579071047198454260062638632717541148922942823203864576]

def readoutJ : Row → ℤ := ![
  1341421601298284004655494916309575953224485488351031300834236858665873911162327353808811927115164276425205433659282967414348946415436773038557098322643744923485687168034388850808055350452963004407353780252089093050668062033874126041687530471018012330411569981465268456025393445407038811533022092994562515294578283454184980284043865314209400466465206913023881964787362033167423864926614941723990041993937642986452979111588171587703002671819952344551501709543812343367841448179806997696551725842208284356708250686309096142684331541527314093558760322813340693432904982149698757122194236681686224706443123747402202206947528663790103624704746478196207196720897156183544039249644225408110765261024556543840948918083683889018064536073500416845274705280449104533487465701492945534619017311236681353287546960143157623840566299818083553813673460156319611458521371531680608657572737768156595719478505627611348105046436116080745420483266806386900871273038137643040092243726750697456817407568898273830419849711503639130155660017260924001059925675898953042665160442857362515319659330300193484661334803768078675142646766526270776431077369415420179157309733089848957850469948756699838134147337046761136444025774860709028021676681248809750517081523968899279110871452378267710202046341223866594452632670817082753096890316407135838757043101560059745834898665138383696953182578170463743005935764791518364241756476008084656461614691905944227933612613016231946844227059024153783989348829761976019684732860080999252868034758244892089782698910595736735799282776805646194994311366220164562392632505800411142413100629370092395108815721034689794853209440560208344300502435528078929486987615119044760042823473166050773688581049263499580813766992204436145084192364350816543958575017489593873045341698624768663640444349242326822155334008368531548207634163176621126860653635174765232394991336520835109106009334593520175939584,
  415489022866247867205278289891856557046108648911836660734373990908426937004111574651356617356314942128628585735845306573896323242150666560656946808537286562368606841630418475056547518701803017138732406852509148360640093166425884598764176884217656155832616181260648696928896561397080686396748311662181603735244954737832617392069712511299048593182895283143877731354931350454346064571621430883412244611491981206416238983852080526794188498854223116411219067153301414275333161493336487265318764153455286244814956543460709687513340607184625603772589544245356651061232123663715661783967746818126703187634895828131750675867253010822375192677654333185253729145106845795018758224473383773440101255393443891252257226773049958969831117866595147933225031421142653759832119982611037568152559958830912462687107785795822547324781530566083092475663361486531346255730209875499639453090294074910211874552911805579413214377153019358352070697432181133524193886083091125930372644549384480163292128371845017730240205328142243123305474388826553187063001150942913064676755519842658018241160897166751992282807563182762270457884772210283237672344910749537874269675499442099078187320433210691384278353072212273043733099414721614403169473698128221599403451805196770027365950231484041797327684832110691737093482190160505719763088142841876447162274637344241624729728404189301621874803890415804449249624477028835257627211557946084383435955358655619377426948142465876870202729410912680679024179472656722841758451888490146898779257290407828775983116481031481573289473459905718772920841135387424145053364215340032760488365591268770351409882745675200545426184415256789355701379379922763346737027074103674311820641201961819242075694423551521786910995143208863175460318217839119335737546953622586130975453243499282976699528444748856583018571073554486528416036814039784355512835972035594971145051202173396490281392275434019431120896,
  81301185429663763389043112691617744344961163286688452413368213057549113238010845256856490655009141494973903419069929748842123177576532346600340419719391808088501834401237935165161044331628408829361067845322185953498824713309785736993928527160885215660237018070841022456383932551198157457990864762681759976015337424802871991698096360036960491234398843817692722514638365755770936789810663747854212401253886290392250489233380485781658838890817037807135065467832608952907491873027184827811390020366966158367482316327932086327484857347714807156712358207808329888013758437965648361344112712144513715541822906212657976899854194513904603273577041378318519430921773584859566048242439358095914722016348788447457259546315317534834831485163586760460210683496135544409038226598429990235620077127684630647307581968885246836687389986512233764431220865021436738842439200599669976842557649851922810762673554791935188775725385666598086454687574538543920630006964659765326919345442065498568045061730598754804094963195328842448475658935189798066079351699501480083635575041335064520203183466302014892752606925271224790037878617731861123423645740322708631550455439300523323321179739055752455183390168031381773289249093240385170032663617229216390507380323003429298212464656718585161037938652727375008028322607340264650772602513178401699793484551895923971436884797571073972716249359102579102717942496807155690517351611110005612594306571431560120563124685483339096949966611339199047106785288047725442022464268295060921701840083070310002041774574545659349779896961285073592628395381456075632687723743901595735540337971921880716128010253780650983293747172179156500494177952889747402644016023693565697920750710871925342494265820505340792831441874618866547403662619402336852328733528693747924872479213856639141687560296477483339670823704410521667797082578338150883904844856348961287735596227172244782101021012598489874432,
  34959917758733346930152481528010287843685845111031002747201192170739291196355073736583132451053189094174621738671891503728726504638488535209775353727641265565224744085784993985714364000032889457483340894942937037741768657294025851970669361587485153001138813626689921342400670700323429832171912483527437111565997491016724216456099976149252302974472347192851670782927316259199045991695770885039441950786187675884986570744350005458331737659455732305351923214890731489855584712377297248424353448253353236033908859703798098652317270839047363082309055351485468561550848713660227993390606835057692621201437882632032159106018451720983852302776905307110433418935257313915519532859334212871569672164912699293503478898591146260131728988059299876795032771656348518314317197255222329285786396577136348435422596490290616224590256284363092216501522542258621675123141690177499813755566145765387164605182474339543403227236848201125376972189703867404539440782136313395912877081563350500128731007208224448068679674812780097244119424994884946224010690495831306935850546471495875227147786113663757267662157293357140133053054627180937786136701855528878072136276181598432318989186067406944777333934503745116085828923631174228069878784882315392898672487465496707351331609247613652091990932568555583227735293099029755403586117191196850500233162863742121735707360868525956276109987777471258345833312556112729797055951398031783379167397928133133730765301639673467640776870307635546937485292297907784146281547433246485764686869665404228562199263215291562977121278072478451458517044494784151607089542502713985928991456947661190314000221759197041141491217390045243687774406397484785851894225831205514580921558663352577662941156691622285829815365304545262789516209263330414076711080185021019503993559894952750497683733774927278954865996069911378290914429354699870868211431648858742041303216260108062277132054993430992912384]

def readoutK : Row → ℤ := ![
  44476960930319330142677607244831687846455104014476215086173891916967307808955261367466135580760457706361122964856569665895131183696865001856282697336241945062223484010084985547143379851799088088905919332720128334696742742468146421628841057584289363727931223852059515360214291892909912092519068214382258029387641367884738880018174140822184957520863434898066246097085941869027410323300939434751687600312840157069029237953968614658601969758543337866683237268629501148406934437425902788272431400499621567380471472574227093319359379500079108010570493338067414733706479606874883659939359332974666793854965493334532175261349499252045587614492440815857398811336191159435282987445276995832486724849649148368539080646051277148583527002361769640930109929895815393358767759346750005908408811859375442473292507088621502157866108219794200226791171575962298202871449321506127891699631665391492206147834848386484775931081904343569368601105867738431834167572469974966030469419940567617817111731617898218051414046338033168686202807052352800288667385181109566351524260693988414265662121075765034027124791532936444607863700884419364763200117289955404519302529992552181378907812198596453572816883163843043711855577129201119365995292436350056385096320095846468129955329439423080425564252547128465227767506274330203747194568109207760942851530380611686115622488789079920013221670307560464697420770571269757940411147842870045069811157432454387389817642906667467993427544873558905999076408017566966690456743188402705020576330067685516334869179777456923396375215031481980964126294274916386231665416600686762070315889055680077041030123216932947471239975244158721630751591307462377943472023101627202115170939166789226706171782956760733537601599941816507334870452961686598404428200343753958049937078099088512104409248514128772833269172729314268654328236627201845036069988856075240178790608843486558852585962076963458822175587460291915439225150441248825381513106536905964519424,
  19615653929720979249366172360744966290547227014051732765063833589989113068921897307550597025665237947575240250874682324933674769272220239735353526334093619133188488568350039367330648164716600414437305678546134100693916341948181619810967795757540173534329316005067911120096530041431675577313817098630268680394196378659281613684708752852845218469085868521864394388573587301515611757279871490797919919773659521747326620354214931731688449402323117864831476431764754566334848714949659891943550657538476023398813926379968458914923046520180155562031874286016714437130219111331890571413864947540162363273033428814120699505918564935907183530194402416098620239737150573133496615094060782058619095945986576181032983271359740726979955034633526567176970572015754989784553721784749901177444845468125581733356537245358499589804006725408379882516573774503679557976069929347452630571681782111626081130454611669333402401499130751729700872636807374745137101022630166383409217988092308165916046149411363583860707773654617361934448686600870000072996916271982618124173946275612431430136118693551178118119798735533257729102547799620065140045411692054839203429520872552999231174968048074372060775561405396341492136130970349253432479195474608417600437095792731297847215900451031189889943236382591223632395643239094465641135735043904428591776645449339431576539815941876048796276027973424085417450754606172242918559844698256598798303871747952470306785815131166302964589913321756932761278954143604254002378004293273647636808331477592129019551608000233001513872382734755660249203449092221813666120393870396722807791679950089642716062731123082522395682118634864563074667239835941224795608610478238053789209319532027407646369067554567727234032539137287936730297934855786725733545190421399712867314362841971132938932180919969643686131777307980881543351992831025616175659592548213904674705731852478566878812680334896244717108213783873780504070225521985782139589765772565343633408,
  7449549151796020771335802179437671466289096127741391841906327021024403045307102605362653783113736262252729018262590691534134661114830365663699608016083150184257492341796904501472551747790864731727334778843031086488585559501201103074445879256611623470790586868672339395038434797608317104637017739261403864977741470819056931388753230041143282388166935565571016160778392926452422907418840382549781569833335197134656029844851197288673084801874625953846167233577978374784064627075958311188887052205710578357193120081949646640264393237956888008775318155302169830126627035587759757932242985114738003670806325547082442614152602892460752455844203151138259440248764576761826922481119613335102825487849480234730634316272407520756575137765419785496574747318844646823639189141181479528358967776742743823695323250539381136425258347429881517974200257651916251487194439158441868652015311309993687188263405553517439815504087126985947506745709205636376291902338620482020263114678848764365529654927805535430352119652450767548843782975345419029089400559012147676175295699889184753407582458900748910992383195723759430239932911550572934204659218162797187951614665848585506921131128358766895452624928822789098520649786761431215482446223831942514345497767548223953944684833490160370049580504946122576146584412895606937596935445217891947349483155529760636324108372562724422001648990038267263046067334685419420091206623727755888527981798633172570087474375201705793975345529824042980285117521288933323272354443821838222473947901748589850669021719031691139051939319178303064880179699385097974663421553558410797696298360703157562883882494046538730889225500856504915458333330933189020812770457115282536410874144489970857596423640464581252067139972243122676466337919792627428845119911325442650965976712147467369444059044870032384134398717733458290179383752885766592689633311237364216975227146446835668868114929290953452883516567950952224159359886390137699501839851504829202432,
  6045332684029919650458674568897723895096785482930453940360788748415325920143785795393047314250413900937270206764482040837816526108003688704005454998916632562002507322008764413199454277861423825266810735199622224587293142136528688015893496377573235910869625968127932864789205836558355987185595359734198581250837849110817891657313163460465061605142916794404103378307102355603770508989081211836000551572757509570262789339543725702687142836862768116818294367848523947189236987753910462062972335412943959947211790529950014038064630983635278153220988709404119624890170614557696536088725612761840690652954091035180424663556088273214413901589062900708812696135179277761124678486603270514751878250372519916249821748076848683661108069054033798605351627421704859963721057015602668814272623819239657183999060881550527440402193984816041705909512818452736995785058045306513922550098235937073371107889661526906458984053132416066696675628306534785285295832216006703018629979619924106224851313390376224482416581386841562717940438841760870606057693932492276690146772252639242586350946296182710904374954975137472564107655893443167532774386635420989702376938285753432981615068069264670803404009244857446430009668579785769724281046082507979983372064818160103745599722806919373725762161441436515930621425919671119344010701263896062360996724467849903170228349957042101064134037690296685832981485398598554957375807692102626965988764788586217725471011371077431216279036693928636846170961456797535389520273279386294836187407443582414781257297740678905648235343649829327137358098598178191583410212315692723980882086557234493926196870807569846751198350891925589646304933052366603371698597687809616688942520603475247135327994937519929826192503810768632338393858921079195123432040168886761366786689221001387131138821107561275343985831235494494144232823660602745537875111630517447170322085379028360787836167224637067653710768845722179674863020417904313588600260922411394793472]

def ReadoutTicks (p : Row) : Prop :=
  10^12 * readoutI p ≤ (Iend p:ℤ) * denI ∧
  36 * 10^12 * readoutJ p ≤ (Jend p:ℤ) * denJ ∧
  36 * 10^20 * readoutK p + (denK:ℤ) ≤ 10^8 * (Kend p:ℤ) * denK

theorem readout_ticks (p : Row) : ReadoutTicks p := by
  unfold ReadoutTicks
  fin_cases p <;> decide +kernel

attribute [local irreducible] readoutI readoutJ readoutK rawI rawJ rawK

theorem integer_from_values (p : Row) (hi : rawI p = readoutI p)
    (hj : rawJ p = readoutJ p) (hk : rawK p = readoutK p) : WordReceipt p := by
  rw [WordReceipt,hi,hj,hk]
  exact readout_ticks p

theorem through_values (hD : D ≤ RoughBook.denom) (hi : ∀ p, rawI p = readoutI p)
    (hj : ∀ p, rawJ p = readoutJ p) (hk : ∀ p, rawK p = readoutK p) :
    signedBase - upperCuts -
      GateAuditFailures.Jfail GateAuditFrozen.fixed / divisor ≤ tierSigned true :=
  through_integer hD fun p => integer_from_values p (hi p) (hj p) (hk p)

#print axioms readout_ticks
#print axioms integer_from_values
#print axioms through_values
end
end PrimeGap37.Helmert.SmallGram
end
