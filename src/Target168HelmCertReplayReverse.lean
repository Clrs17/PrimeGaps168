import Target168HelmCertReplayDyadic
import Target168HelmCertReplayRebuild

section



/-! target168_helmcert_smalltail.md §14. Reverse the actual graded
physical position, with the endpoint N-1 retained exactly. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

inductive ReceiptLine where | I | J | K deriving DecidableEq
def owners : ReceiptLine → ℕ
  | .I => 37
  | _ => 36
def weights : ReceiptLine → IntegerTable
  | .I => RoughWitness.weight
  | _ => eraseWord
def edge (p : Row) := 1422*base p-1
def priceMark (p : Row) (r : ReceiptLine) (y g : ℕ) : ℤ :=
  match r with
  | .K => (qWord y:ℤ) * zWord p (1421-y) (firstLabel p g)
  | _ => if minimum p ≤ g then 1 else 0
def reversePrice (p : Row) (r : ReceiptLine) (l t : Slot) : Polynomial ℤ :=
  ∑ y ∈ range 1422, ∑ g : Fin (base p), Polynomial.monomial (edge p - (base p*y+g.val))
    (priceMark p r y g.val * (weights r l y * weights r t y))
def directCoeff (p : Row) (r : ReceiptLine) (l t : Slot) :=
  (reversePrice p r l t * Zgram p l t (owners r)).coeff (edge p)

theorem stamp_edge (p : Row) {y : ℕ} (hy : y ∈ range 1422) (g : Fin (base p)) :
    base p*y+g.val ≤ edge p := by
  have hg := g.isLt
  have he := Nat.mul_le_mul_left (base p) (show y+1 ≤ 1422 from mem_range.mp hy)
  rw [Nat.mul_succ,Nat.mul_comm (base p) 1422] at he
  unfold edge
  omega

theorem reverse_read (A : Polynomial ℤ) (v : ℤ) {n i : ℕ} (hi : i ≤ n) :
    (Polynomial.monomial (n-i) v * A).coeff n = v * A.coeff i := by
  have h := Polynomial.coeff_monomial_mul A (n-i) i v
  rwa [Nat.add_sub_of_le hi] at h

theorem direct_sum (p : Row) (r : ReceiptLine) (l t : Slot) :
    directCoeff p r l t = ∑ y ∈ range 1422, ∑ g : Fin (base p),
      priceMark p r y g.val * (weights r l y * weights r t y *
        (Zgram p l t (owners r)).coeff (base p*y+g.val)) := by
  rw [directCoeff,reversePrice,sum_mul,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_mul,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun g _ => ?_
  rw [reverse_read _ _ (stamp_edge p hy g),mul_assoc]

#print axioms stamp_edge
#print axioms reverse_read
#print axioms direct_sum
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14. Swap the two slot indices
with the physical-bin/grade indices, keeping all signs. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def exactCharge (p : Row) : ReceiptLine → ℤ
  | .I => rawI p
  | .J => rawJ p
  | .K => rawK p
attribute [local irreducible] Zgram Zraw Zselected eraseWord RoughWitness.weight

theorem interchange_indices (p : Row) (f : Slot → Slot → ℕ → Fin (base p) → ℤ) :
    (∑ l, ∑ t, ∑ y ∈ range 1422, ∑ g, f l t y g) =
    ∑ y ∈ range 1422, ∑ g, ∑ l, ∑ t, f l t y g := by
  let F (u : Slot × Slot) (v : ℕ × Fin (base p)) := f u.1 u.2 v.1 v.2
  have he : (∑ u ∈ univ ×ˢ univ, ∑ v ∈ range 1422 ×ˢ univ, F u v) =
      ∑ v ∈ range 1422 ×ˢ univ, ∑ u ∈ univ ×ˢ univ, F u v := sum_comm
  simpa only [sum_product,F] using he

theorem charged_rows (p : Row) (r : ReceiptLine) :
    exactCharge p r = ∑ y ∈ range 1422, ∑ g : Fin (base p),
      priceMark p r y g.val * Zraw p (weights r) (owners r) y g.val := by
  cases r with
  | I =>
    unfold exactCharge rawI
    refine sum_congr rfl fun y _ => ?_
    rw [Zselected]
    refine sum_congr rfl fun g _ => ?_
    simp only [priceMark,owners,weights,ite_mul,one_mul,zero_mul]
  | J =>
    unfold exactCharge rawJ
    refine sum_congr rfl fun y _ => ?_
    rw [Zselected]
    refine sum_congr rfl fun g _ => ?_
    simp only [priceMark,owners,weights,ite_mul,one_mul,zero_mul]
  | K => rfl

theorem direct_total (p : Row) (r : ReceiptLine) :
    exactCharge p r = ∑ l, ∑ t, directCoeff p r l t := by
  simp only [direct_sum]
  rw [interchange_indices,charged_rows]
  refine sum_congr rfl fun y _ => sum_congr rfl fun g _ => ?_
  simp only [Zraw,mul_sum]

#print axioms interchange_indices
#print axioms charged_rows
#print axioms direct_total
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14. Pull the common H power
outside all slot products before packing. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def slotBlock (p : Row) (r : ReceiptLine) : Polynomial ℤ :=
  ∑ l, ∑ t, reversePrice p r l t *
    (Zmatrix p l t * Zmatrix p 0 0 + (owners r-1) • (Zmatrix p l 0 * Zmatrix p 0 t))
attribute [local irreducible] Zmatrix reversePrice

theorem owners_pos (r : ReceiptLine) : 2 ≤ owners r := by cases r <;> decide

theorem coupled_eq (p : Row) {k : ℕ} (hk : 2 ≤ k) (l t : Slot) :
    Zgram p l t k = Zmatrix p 0 0 ^ (k-2) *
      (Zmatrix p l t * Zmatrix p 0 0 + (k-1) • (Zmatrix p l 0 * Zmatrix p 0 t)) := by
  have hu : k-1 = k-2+1 := by omega
  unfold Zgram Zsame Zdiff
  rw [hu,pow_succ]
  simp only [nsmul_eq_mul]
  ring

theorem coeff_distribute (H : Polynomial ℤ) (W T : Slot → Slot → Polynomial ℤ) (i : ℕ) :
    (∑ l, ∑ t, (W l t * (H*T l t)).coeff i) =
    (H*(∑ l, ∑ t, W l t * T l t)).coeff i := by
  rw [mul_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum,Polynomial.finsetSum_coeff]
  exact sum_congr rfl fun t _ => congrArg (fun A : Polynomial ℤ => A.coeff i) (mul_left_comm _ _ _)

theorem gather_parts (H : Polynomial ℤ) (W T : Slot → Slot → Polynomial ℤ)
    (d : Slot → Slot → ℤ) (S : Polynomial ℤ) (i : ℕ)
    (hd : ∀ l t, d l t = (W l t * (H*T l t)).coeff i)
    (hs : S = ∑ l, ∑ t, W l t * T l t) :
    (∑ l, ∑ t, d l t) = (H*S).coeff i := by
  rw [hs,←coeff_distribute]
  exact sum_congr rfl fun l _ => sum_congr rfl fun t _ => hd l t

set_option maxRecDepth 144 in
theorem weighted_gram (p : Row) (r : ReceiptLine) (l t : Slot) :
    directCoeff p r l t = (reversePrice p r l t * (Zmatrix p 0 0 ^ (owners r-2) *
      (Zmatrix p l t * Zmatrix p 0 0 + (owners r-1) • (Zmatrix p l 0 * Zmatrix p 0 t)))).coeff (edge p) :=
  (directCoeff.eq_def p r l t).trans (congrArg (fun A : Polynomial ℤ => (reversePrice p r l t * A).coeff (edge p))
    (coupled_eq p (owners_pos r) l t))

theorem folded (M W : Slot → Slot → Polynomial ℤ)
    (k : ℕ) (d : Slot → Slot → ℤ) (S : Polynomial ℤ) (i : ℕ)
    (hd : ∀ l t, d l t = (W l t * (M 0 0 ^ (k-2) *
      (M l t * M 0 0 + (k-1) • (M l 0 * M 0 t)))).coeff i)
    (hs : S = ∑ l, ∑ t, W l t * (M l t * M 0 0 + (k-1) • (M l 0 * M 0 t))) :
    (∑ l, ∑ t, d l t) = (M 0 0 ^ (k-2)*S).coeff i :=
  gather_parts (M 0 0 ^ (k-2)) W
    (fun l t => M l t * M 0 0 + (k-1) • (M l 0 * M 0 t)) d S i hd hs

set_option maxRecDepth 512 in
theorem block_matrix (p : Row) (r : ReceiptLine) :
    slotBlock p r = ∑ l, ∑ t, reversePrice p r l t *
      (Zmatrix p l t * Zmatrix p 0 0 + (owners r-1) • (Zmatrix p l 0 * Zmatrix p 0 t)) :=
  slotBlock.eq_def p r

set_option maxRecDepth 144 in
theorem block_readout (p : Row) (r : ReceiptLine) :
    exactCharge p r = (Zmatrix p 0 0 ^ (owners r-2) * slotBlock p r).coeff (edge p) :=
  (direct_total p r).trans (folded (Zmatrix p) (reversePrice p r) (owners r)
    (directCoeff p r) (slotBlock p r) (edge p) (weighted_gram p r) (block_matrix p r))

#print axioms owners_pos
#print axioms coupled_eq
#print axioms coeff_distribute
#print axioms gather_parts
#print axioms weighted_gram
#print axioms folded
#print axioms block_matrix
#print axioms block_readout
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.2. Witness coefficientwise
absolute domination by a nonnegative polynomial evaluated at one. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def WordBound (P : Polynomial ℤ) (u : ℤ) : Prop :=
  ∃ A : Polynomial ℤ, (∀ i, |P.coeff i| ≤ A.coeff i) ∧ A.eval 1 ≤ u
namespace WordBound
variable {P Q : Polynomial ℤ} {u v : ℤ}

theorem coeff_one_le (A : Polynomial ℤ) (h : ∀ j, 0 ≤ A.coeff j) (i : ℕ) :
    A.coeff i ≤ A.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (show A.natDegree < A.natDegree + i + 1 by omega)]
  simp only [one_pow,mul_one]
  exact single_le_sum (fun j _ => h j) (mem_range.mpr (by omega))

theorem coeff_le (h : WordBound P u) (i : ℕ) : |P.coeff i| ≤ u := by
  obtain ⟨A,ha,hu⟩ := h
  exact ((ha i).trans (coeff_one_le A (fun j => (abs_nonneg _).trans (ha j)) i)).trans hu

theorem nonneg (h : WordBound P u) : 0 ≤ u := (abs_nonneg _).trans (h.coeff_le 0)

theorem mono (h : WordBound P u) (hu : u ≤ v) : WordBound P v := by
  obtain ⟨A,ha,hh⟩ := h
  exact ⟨A,ha,hh.trans hu⟩

theorem zero : WordBound 0 0 := by
  refine ⟨0,?_,?_⟩ <;> simp

theorem single (i : ℕ) (a : ℤ) : WordBound (Polynomial.monomial i a) |a| := by
  refine ⟨Polynomial.monomial i |a|,fun j => ?_,?_⟩
  · simp only [Polynomial.coeff_monomial]
    split <;> simp
  simp [Polynomial.eval_monomial]

theorem one : WordBound 1 1 := by
  simpa using single 0 1

theorem add (h : WordBound P u) (k : WordBound Q v) : WordBound (P+Q) (u+v) := by
  obtain ⟨A,ha,hu⟩ := h
  obtain ⟨B,hb,hv⟩ := k
  refine ⟨A+B,fun j => ?_,?_⟩
  · rw [Polynomial.coeff_add,Polynomial.coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (ha j) (hb j))
  rw [Polynomial.eval_add]
  exact add_le_add hu hv

#print axioms coeff_one_le
#print axioms coeff_le
#print axioms nonneg
#print axioms mono
#print axioms zero
#print axioms single
#print axioms one
#print axioms add
end WordBound
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.2. Multiplication, natural
powers, scalar multiples, and sums of coefficient envelopes. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

namespace WordBound
variable {P Q : Polynomial ℤ} {u v : ℤ}
theorem mul (h : WordBound P u) (k : WordBound Q v) : WordBound (P*Q) (u*v) := by
  have hl := h.nonneg
  obtain ⟨A,ha,hu⟩ := h
  obtain ⟨B,hb,hv⟩ := k
  refine ⟨A*B,fun j => ?_,?_⟩
  · rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha _))
  have hp : 0 ≤ B.eval 1 := ((abs_nonneg _).trans (hb 0)).trans
    (coeff_one_le B (fun j => (abs_nonneg _).trans (hb j)) 0)
  rw [Polynomial.eval_mul]
  exact mul_le_mul hu hv hp hl

theorem pow (h : WordBound P u) (n : ℕ) : WordBound (P^n) (u^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

theorem scale (h : WordBound P u) (n : ℕ) : WordBound (n • P) ((n:ℤ)*u) := by
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact ih.add h

theorem sum_of {ι : Type*} (s : Finset ι) {F : ι → Polynomial ℤ} {g : ι → ℤ}
    (h : ∀ i ∈ s, WordBound (F i) (g i)) :
    WordBound (∑ i ∈ s, F i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

#print axioms mul
#print axioms pow
#print axioms scale
#print axioms sum_of
end WordBound
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§13.6 and 14.2. A single
sum of squares on each diagonal controls all matrix entries. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def wordDiagonal (p : Row) (l : Slot) :=
  ∑ a : Mark (some p), Zentry p l l a

theorem absolute_pair {d : ℤ} (hd : 0 ≤ d) (x y : ℤ) :
    2*|d*x*y| ≤ d*x*x + d*y*y := by
  rw [abs_mul,abs_mul,abs_of_nonneg hd]
  have h : 2 * |x| * |y| ≤ x*x + y*y := by
    nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  linarith only [mul_le_mul_of_nonneg_left h hd]

theorem sumZentry_le (p : Row) (l t : Slot) :
    2*(∑ a, |Zentry p l t a|) ≤ wordDiagonal p l + wordDiagonal p t := by
  rw [mul_sum,wordDiagonal,wordDiagonal,←sum_add_distrib]
  exact sum_le_sum fun a _ => absolute_pair (Int.natCast_nonneg _) _ _

theorem matrix_bounded (p : Row) {L : ℤ} (hL : ∀ l, wordDiagonal p l ≤ L)
    (l t : Slot) : WordBound (Zmatrix p l t) L := by
  have h : (∑ a, |Zentry p l t a|) ≤ L := by
    linarith only [sumZentry_le p l t,hL l,hL t]
  refine WordBound.mono ?_ h
  unfold Zmatrix
  exact WordBound.sum_of _ (fun a _ => WordBound.single _ _)

set_option maxRecDepth 144 in
theorem coupled_bound (p : Row) {L : ℤ} (hL : ∀ l, wordDiagonal p l ≤ L)
    {k : ℕ} (hk : 2 ≤ k) (l t : Slot) :
    WordBound (Zmatrix p l t * Zmatrix p 0 0 + (k-1) • (Zmatrix p l 0 * Zmatrix p 0 t)) (k*L^2) := by
  have hb := matrix_bounded p hL
  have h := ((hb l t).mul (hb 0 0)).add (((hb l 0).mul (hb 0 t)).scale (k-1))
  have he : L*L + ((k-1:ℕ):ℤ)*(L*L) = k*L^2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    ring
  rw [he] at h
  exact h

#print axioms absolute_pair
#print axioms sumZentry_le
#print axioms matrix_bounded
#print axioms coupled_bound
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.2. The reverse price uses
all 1422 physical positions and all B grades, including grade zero. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def slotEnvelope (r : ReceiptLine) (T : ℤ) : Prop :=
  ∀ (l : Slot) (y : ℕ), y ≤ 1421 → |weights r l y| ≤ T
def tagEnvelope (p : Row) (r : ReceiptLine) (Z : ℤ) : Prop :=
  ∀ (y : ℕ), y ≤ 1421 → ∀ g : Fin (base p), |priceMark p r y g.val| ≤ Z
def reverseMax (p : Row) (T Z : ℤ) := 1422 * (base p:ℤ) * T^2 * Z
attribute [local irreducible] priceMark weights

theorem price_pair {p : Row} {r : ReceiptLine} {T Z : ℤ}
    (hT : slotEnvelope r T) (hZ : tagEnvelope p r Z)
    (l t : Slot) {y : ℕ} (hy : y ≤ 1421) (g : Fin (base p)) :
    |priceMark p r y g.val * (weights r l y * weights r t y)| ≤ T^2 * Z := by
  rw [abs_mul,abs_mul,mul_comm |priceMark p r y g.val|,sq]
  have hp := (abs_nonneg _).trans (hT l y hy)
  exact mul_le_mul (mul_le_mul (hT l y hy) (hT t y hy) (abs_nonneg _) hp)
    (hZ y hy g) (abs_nonneg _) (mul_nonneg hp hp)

theorem reverse_bound {p : Row} {r : ReceiptLine} {T Z : ℤ}
    (hT : slotEnvelope r T) (hZ : tagEnvelope p r Z) (l t : Slot) :
    WordBound (reversePrice p r l t) (reverseMax p T Z) := by
  have he : reverseMax p T Z =
      ∑ _y ∈ range 1422, ∑ _g : Fin (base p), T^2*Z := by
    rw [sum_const,card_range,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
    push_cast
    unfold reverseMax
    ring
  rw [he,reversePrice]
  refine WordBound.sum_of _ fun y hy => WordBound.sum_of _ fun g _ => ?_
  exact (WordBound.single _ _).mono (price_pair hT hZ l t (Nat.le_of_lt_succ
    (mem_range.mp hy)) g)

theorem unit_tag (p : Row) (r : ReceiptLine) (hr : r ≠ .K) : tagEnvelope p r 1 := by
  intro y _ g
  have he : priceMark p r y g.val = if minimum p ≤ g.val then 1 else 0 := by
    cases r with
    | I => rw [priceMark]; exact hr
    | J => rw [priceMark]; exact hr
    | K => contradiction
  rw [he]
  split <;> norm_num

#print axioms price_pair
#print axioms reverse_bound
#print axioms unit_tag
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.2. The two successive
packing widths follow from the same three table envelopes. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def blockLimit (p : Row) (r : ReceiptLine) (L T Z : ℤ) :=
  81*(owners r:ℤ)*L^2 * reverseMax p T Z
def wholeLimit (p : Row) (r : ReceiptLine) (L T Z : ℤ) :=
  81*(owners r:ℤ)*L^(owners r) * reverseMax p T Z
attribute [local irreducible] Zmatrix reversePrice
variable {p : Row} {r : ReceiptLine} {L T Z : ℤ}

theorem slotBound (hL : ∀ l, wordDiagonal p l ≤ L) (hT : slotEnvelope r T)
    (hZ : tagEnvelope p r Z) : WordBound (slotBlock p r) (blockLimit p r L T Z) := by
  have he : blockLimit p r L T Z =
      ∑ _l : Slot, ∑ _t : Slot, reverseMax p T Z * (owners r * L^2) := by
    rw [sum_const,card_univ,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    norm_num [Slot,blockLimit]
    ring
  rw [slotBlock,he]
  exact WordBound.sum_of _ fun l _ => WordBound.sum_of _ fun t _ =>
    (reverse_bound hT hZ l t).mul (coupled_bound p hL (owners_pos r) l t)

set_option maxRecDepth 144 in
theorem wholeBound (hL : ∀ l, wordDiagonal p l ≤ L) (hT : slotEnvelope r T)
    (hZ : tagEnvelope p r Z) : WordBound (Zmatrix p 0 0 ^ (owners r-2) * slotBlock p r) (wholeLimit p r L T Z) := by
  have h := matrix_bounded p hL 0 0
  have he : L^(owners r-2)*blockLimit p r L T Z = wholeLimit p r L T Z := by
    have hh : L^(owners r-2) * L^2 = L^(owners r) := by
      rw [←pow_add,Nat.sub_add_cancel (owners_pos r)]
    unfold wholeLimit blockLimit
    rw [←hh]
    ring
  rw [←he]
  exact (h.pow _).mul (slotBound hL hT hZ)

theorem read_limit (hL : ∀ l, wordDiagonal p l ≤ L) (hT : slotEnvelope r T)
    (hZ : tagEnvelope p r Z) : |exactCharge p r| ≤ wholeLimit p r L T Z := by
  rw [block_readout]
  exact (wholeBound hL hT hZ).coeff_le _

#print axioms slotBound
#print axioms wholeBound
#print axioms read_limit
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.4. Bound the rounded logarithm
by the next integer above Q/l using the original capped half cell. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

theorem top_geometric {x : ℚ} (hx : 0 ≤ x) (hu : x < 1) :
    logTop x ≤ 2*x/(1-x^2) := by
  have hd : 0 < 1-x^2 := by nlinarith
  have hg (n : ℕ) : (∑ i ∈ range n, x^(2*i+1)) + x^(2*n+1)/(1-x^2) = x/(1-x^2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,←ih,add_assoc]
      congr 1
      rw [show 2*(n+1)+1 = 2*n+1+2 by omega,pow_add]
      field_simp
      ring
  have hs : (∑ i ∈ range 9, x^(2*i+1) / (2*i+1:ℚ)) ≤
      ∑ i ∈ range 9, x^(2*i+1) := by
    exact sum_le_sum fun i _ => div_le_self (pow_nonneg hx _) (by
      have : (0:ℚ) ≤ 2*i := by positivity
      linarith)
  have hg' : (∑ i ∈ range 9, x^(2*i+1)) + x^19/(1-x^2) = x/(1-x^2) := hg 9
  rw [logTop,mul_div_assoc,←hg']
  exact mul_le_mul_of_nonneg_left (add_le_add_left hs _) (by norm_num)

theorem log_cap {l : Label} (hl : 0 < l.val) (hu : l.val ≤ 749) :
    logTop (markAngle l) ≤ 1/(l.val:ℚ) := by
  let a := (l.val:ℚ)
  let v := ((min (2*l.val+2) 1499 : ℕ):ℚ)
  have hp : 0 < a := Nat.cast_pos.mpr hl
  have h₁ : 2*a ≤ v := by
    unfold a v
    exact_mod_cast (show 2*l.val ≤ min (2*l.val+2) 1499 by omega)
  have h₂ : v ≤ 2*a+2 := by
    unfold a v
    exact_mod_cast (min_le_left (2*l.val+2) 1499)
  have h₃ : 0 < v+2*a := by linarith
  let x := (v-2*a)/(v+2*a)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr h₁) h₃.le
  have hu' : x < 1 := (div_lt_one h₃).mpr (by linarith)
  have hm : x*(2*a+1) ≤ 1 := by
    unfold x
    rw [div_mul_eq_mul_div,div_le_iff₀ h₃]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hp.le]
  refine (top_geometric hx hu').trans ?_
  rw [div_le_div_iff₀ (by nlinarith : 0 < 1-x^2) hp]
  change 2*x*a ≤ 1*(1-x^2)
  nlinarith

#print axioms top_geometric
#print axioms log_cap
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.4. Integer-only verification of
the common mark envelope on the four true support intervals. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def markLimit (i : ℕ) := if 45 ≤ i ∧ i ≤ 749 then codeScale/i + 1 else 0
def markPrefix : ℕ → ℕ
  | 0 => 0
  | j+1 => markPrefix j + markLimit j

theorem markPrefix_eq (n : ℕ) : (∑ i ∈ range n, markLimit i) = markPrefix n := by
  induction n with
  | zero => simp [markPrefix]
  | succ n ih => rw [sum_range_succ,ih,markPrefix]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem mark_total : markPrefix 1422 ≤ 3*codeScale := by decide +kernel

theorem marked_le (p : Row) (l : Label) : markWord p l ≤ markLimit l.val := by
  by_cases h : cutD p ≤ l.val ∧ l.val ≤ 749
  · have hlo := (show 45 ≤ cutD p by fin_cases p <;> decide).trans h.1
    have hp : 0 < l.val := by omega
    rw [markWord,ite_eq_left h,markLimit,ite_eq_left ⟨hlo,h.2⟩,Nat.ceil_le]
    refine (mul_le_mul_of_nonneg_right (log_cap hp h.2) (Nat.cast_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (Nat.cast_pos.mpr hp)]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hp).mp
      (Nat.lt_succ_self (codeScale / l.val))).le
  rw [markWord,ite_eq_right h]
  exact Nat.zero_le _

theorem mark_sum (p : Row) : (∑ l, markWord p l) ≤ 3*codeScale := by
  refine (sum_le_sum (fun l _ => marked_le p l)).trans ?_
  rw [Fin.sum_univ_eq_sum_range markLimit,markPrefix_eq]
  exact mark_total

#print axioms markPrefix_eq
#print axioms mark_total
#print axioms marked_le
#print axioms mark_sum
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.4. Pay at most one excess
integer per retained order/position before taking any grade sums. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

theorem rawPrefix (p : Row) (j k : ℕ) :
    (∑ r ∈ range (j+1), rawPower p k r) ≤ (3*codeScale)^k := by
  have hs : (∑ l, markWord p l)^k =
      ∏ _i : Fin k, ∑ l, markWord p l := by rw [prod_const,card_univ,Fintype.card_fin]
  refine le_trans ?_ (Nat.pow_le_pow_left (mark_sum p) k)
  rw [hs,Fintype.prod_sum (fun _ : Fin k => fun l : Label => markWord p l)]
  unfold rawPower
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_ite_eq]
  split
  · exact le_rfl
  exact Nat.zero_le _

theorem ceil_integer_bound (u : ℕ) {v : ℕ} (hv : 0 < v) :
    ((u ⌈/⌉ v : ℕ):ℝ) ≤ (u:ℝ)/v+1 := by
  have hu : u ⌈/⌉ v ≤ u/v+1 := by
    rw [ceilDiv_le_iff_le_mul hv,mul_comm]
    exact ((Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self (u/v))).le
  have hc : ((u/v:ℕ):ℝ) ≤ (u:ℝ)/v := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hv)]
    exact_mod_cast Nat.div_mul_le_self u v
  exact (show ((u ⌈/⌉ v : ℕ):ℝ) ≤ ((u/v:ℕ):ℝ) + 1 by exact_mod_cast hu).trans
    (add_le_add_left hc _)

theorem order_prefix (p : Row) {j : ℕ} (hj : j ≤ 1421) (k : ℕ) :
    (∑ r ∈ range (j+1), (orderWord p k r:ℝ)) ≤
      (3:ℝ)^k/k.factorial*codeScale + 1422 := by
  have hv := Nat.mul_pos (Nat.factorial_pos k) (pow_pos code_nat k)
  refine (sum_le_sum fun r _ => ceil_integer_bound (rawPower p k r * codeScale) hv).trans ?_
  rw [sum_add_distrib,←sum_div,sum_const,card_range,nsmul_eq_mul,mul_one]
  simp only [Nat.cast_mul,Nat.cast_pow,←sum_mul]
  refine add_le_add ?_ (by exact_mod_cast (show j+1 ≤ 1422 by omega))
  have hp : 0 < (k.factorial:ℝ)*codeScale^k := by exact_mod_cast hv
  rw [div_le_iff₀ hp]
  have hr : (∑ r ∈ range (j+1), (rawPower p k r:ℝ)) ≤ ((3:ℝ)*codeScale)^k :=
    by exact_mod_cast rawPrefix p j k
  refine (mul_le_mul_of_nonneg_right hr code_pos.le).trans_eq ?_
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [mul_pow]
  field_simp

#print axioms rawPrefix
#print axioms ceil_integer_bound
#print axioms order_prefix
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.4. Sum over g before taking
the total mass. No multiple copy of any grade is charged. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

theorem grade_once_int (p : Row) (r k : ℕ) :
    (∑ g : Fin (base p), if grade (cutW p) r k = g.val then orderWord p k r else 0) ≤
      orderWord p k r := by
  rw [Fin.sum_univ_eq_sum_range
    (fun g => if grade (cutW p) r k = g then orderWord p k r else 0),sum_ite_eq]
  split
  · exact le_rfl
  exact Nat.zero_le _

theorem grade_mass (p : Row) (j : ℕ) :
    (∑ g : Fin (base p), bandWord p j g.val) ≤
      ∑ k ∈ range (j/cutD p+1), ∑ r ∈ range (j+1), orderWord p k r := by
  unfold bandWord
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun r _ => grade_once_int p r k

theorem exponent21 : Real.exp 3 ≤ 41/2 := by
  rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
  refine (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3).trans ?_
  norm_num

theorem band_mass (p : Row) {j : ℕ} (hj : j ≤ 1421) :
    (∑ g : Fin (base p), bandWord p j g.val) ≤ 21*codeScale := by
  refine (grade_mass p j).trans ?_
  have hd : 45 ≤ cutD p := by fin_cases p <;> decide
  have hk : j/cutD p < 32 := (Nat.div_lt_iff_lt_mul (by omega : 0 < cutD p)).mpr (by omega)
  have hp : ((j/cutD p+1:ℕ):ℝ) ≤ 32 := by exact_mod_cast hk
  have he := sum_le_sum (s:=range (j/cutD p+1)) (fun k _ => order_prefix p hj k)
  rw [sum_add_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul] at he
  have ht := (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3)
    (j/cutD p+1)).trans exponent21
  have hs := mul_le_mul_of_nonneg_right ht code_pos.le
  have hu : (∑ k ∈ range (j/cutD p+1), ∑ r ∈ range (j+1), (orderWord p k r:ℝ)) ≤
      (21:ℝ)*codeScale := by
    have hz : (100000:ℝ) ≤ codeScale := by norm_num [codeScale]
    linarith only [he,hs,hp,hz]
  exact_mod_cast hu

#print axioms grade_once_int
#print axioms grade_mass
#print axioms exponent21
#print axioms band_mass
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.4. Actual sign-price numerator,
guarded denominator and inserted prefix. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

attribute [local irreducible] RoughWitness.priceNumerator bandWord codeScale

theorem zcap (p : Row) {j : ℕ} (hj : j ≤ 1421) (f : ℕ) :
    zWord p j f ≤ 1422*(21*codeScale) := by
  have h (i : ℕ) (hi : i ∈ range (j+1)) : suffixWord p i f ≤ 21*codeScale := by
    have h' := mem_range.mp hi
    refine le_trans ?_ (band_mass p (show i ≤ 1421 by omega))
    unfold suffixWord
    refine sum_le_sum fun g _ => ?_
    split
    · exact le_rfl
    exact Nat.zero_le _
  rw [zWord]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem auxCap (i : ℕ) : (auxQuot i)^2 ≤ (2:ℚ)^62 := by
  have h₁ : (1:ℚ) ≤ protectedPrice i := by
    exact_mod_cast (show 1 ≤ protectedPrice i by
      unfold protectedPrice
      split
      · exact le_max_left _ _
      exact le_rfl)
  have h₂ : (0:ℚ) ≤ auxQuot i := by unfold auxQuot; positivity
  have h₃ : auxQuot i ≤ (2:ℚ)^31 := by
    unfold auxQuot
    refine (div_le_self (by norm_num) h₁).trans ?_
    norm_num
  exact (pow_le_pow_left₀ h₂ h₃ 2).trans_eq (by norm_num)

theorem qcap (y : ℕ) : qWord y ≤ 2^62 * codeScale := by
  have hu : steppedQ y ≤ (2:ℚ)^62 := by
    unfold steppedQ
    split
    · norm_num
    exact max_le (by norm_num) (auxCap _)
  rw [qWord,Nat.ceil_le,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

theorem tagK (p : Row) : tagEnvelope p .K (2^237) := by
  intro y _ g
  have h := Nat.mul_le_mul (qcap y) (zcap p (Nat.sub_le 1421 y) (firstLabel p g.val))
  have he : 2^62*codeScale*(1422*(21*codeScale)) ≤ 2^237 := by decide +kernel
  rw [priceMark,abs_of_nonneg (by positivity)]
  exact_mod_cast h.trans he

#print axioms zcap
#print axioms auxCap
#print axioms qcap
#print axioms tagK
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.4. The original 9 by 1422
profile, weight, and erased entries are the only remaining input bounds. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def profileFits := ∀ (l : Slot) (j : ℕ), j ≤ 1421 → |RoughWitness.profile l j| ≤ 2^41
def weightFits := ∀ (l : Slot) (j : ℕ), j ≤ 1421 → |RoughWitness.weight l j| ≤ 2^49
def eraseFits := ∀ (l : Slot) (j : ℕ), j ≤ 1421 → |eraseWord l j| ≤ 2^214
attribute [local irreducible] RoughWitness.profile eraseWord bandWord

theorem diagonal_line (hp : profileFits) (p : Row) (l : Slot) (j : Label) :
    (∑ g : Fin (base p), Zentry p l l (j,g)) ≤ (21:ℤ)*codeScale*(2:ℤ)^82 := by
  have hj : j.val ≤ 1421 := Nat.le_of_lt_succ j.isLt
  have hs : RoughWitness.profile l j.val ^ 2 ≤ (2:ℤ)^82 := by
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hp l j.val hj) 2).trans_eq (by norm_num)
  have hg : (∑ g : Fin (base p), (bandWord p j.val g.val:ℤ)) ≤ (21:ℤ)*codeScale :=
    by exact_mod_cast band_mass p hj
  simp only [Zentry,mul_assoc,←sq,←sum_mul]
  rw [←mul_assoc (21:ℤ)]
  exact mul_le_mul hg hs (sq_nonneg _) (by positivity)

theorem diagonal_cap (hp : profileFits) (p : Row) (l : Slot) :
    wordDiagonal p l ≤ 2^177 := by
  rw [wordDiagonal,Fintype.sum_prod_type]
  refine (sum_le_sum fun j _ => diagonal_line hp p l j).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [codeScale]

def weightLimit : ReceiptLine → ℤ
  | .I => 2^49
  | _ => 2^214
def priceLimit : ReceiptLine → ℤ
  | .K => 2^237
  | _ => 1

theorem tagsFit (p : Row) (r : ReceiptLine) : tagEnvelope p r (priceLimit r) := by
  cases r with
  | I => exact unit_tag p .I (by decide)
  | J => exact unit_tag p .J (by decide)
  | K => exact tagK p

theorem slotsFit (ht : weightFits) (he : eraseFits) (r : ReceiptLine) :
    slotEnvelope r (weightLimit r) := by
  cases r with
  | I => exact ht
  | J => exact he
  | K => exact he

#print axioms diagonal_line
#print axioms diagonal_cap
#print axioms tagsFit
#print axioms slotsFit
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.4. Verify both sufficient
offsets for every physical row and owner count by integer arithmetic. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPack (half)
def smallBase : ℕ := 2^1056
def largeBase : ℕ := 2^7104
def lengthN (p : Row) : ℕ := 1422 * base p

theorem validBases : 1 < smallBase ∧ 1 < largeBase := by decide +kernel
theorem depth_ok (p : Row) : 0 < lengthN p ∧ lengthN p ≤ 2^17 := by
  fin_cases p <;> decide +kernel

theorem smallWidth (p : Row) (r : ReceiptLine) :
    blockLimit p r (2^177) (weightLimit r) (priceLimit r) < half smallBase := by
  cases r <;> fin_cases p <;> decide +kernel

theorem largeWidth (p : Row) (r : ReceiptLine) :
    wholeLimit p r (2^177) (weightLimit r) (priceLimit r) < half largeBase := by
  cases r <;> fin_cases p <;> decide +kernel

structure OriginalBounds : Prop where
  profile_ok : profileFits
  weight_ok : weightFits
  erase_ok : eraseFits

theorem smallFits (h : OriginalBounds) (p : Row) (r : ReceiptLine) (i : ℕ) :
    |(slotBlock p r).coeff i| < half smallBase :=
  ((slotBound (diagonal_cap h.profile_ok p) (slotsFit h.weight_ok h.erase_ok r)
    (tagsFit p r)).coeff_le i).trans_lt (smallWidth p r)

theorem largeFits (h : OriginalBounds) (p : Row) (r : ReceiptLine) (i : ℕ) :
    |(Zmatrix p 0 0 ^ (owners r-2) * slotBlock p r).coeff i| < half largeBase :=
  ((wholeBound (diagonal_cap h.profile_ok p) (slotsFit h.weight_ok h.erase_ok r)
    (tagsFit p r)).coeff_le i).trans_lt (largeWidth p r)

theorem axisFits (h : OriginalBounds) (p : Row) (l t : Slot) (i : ℕ) :
    |(Zmatrix p l t).coeff i| < half smallBase :=
  ((matrix_bounded p (diagonal_cap h.profile_ok p) l t).coeff_le i).trans_lt
    (by decide +kernel)

#print axioms validBases
#print axioms depth_ok
#print axioms smallWidth
#print axioms largeWidth
#print axioms smallFits
#print axioms largeFits
#print axioms axisFits
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.5. Symmetry is needed only
for the original coupled polynomial. Packed representatives may differ. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

abbrev PackedPairs := Slot → Slot → ℤ
def halfPair (f : PackedPairs) (l t : Slot) :=
  if l = t then f l t else if l < t then 2*f l t else 0

theorem half_exchange (f : PackedPairs) (hf : ∀ l t, f l t = f t l) (l t : Slot) :
    halfPair f l t + halfPair f t l = 2*f l t := by
  rcases lt_trichotomy l t with h|h|h
  · rw [halfPair,halfPair,ite_eq_right h.ne,ite_eq_right h.ne',ite_eq_left h,
      ite_eq_right h.not_gt,add_zero]
  · subst t
    simp [halfPair,two_mul]
  rw [halfPair,halfPair,ite_eq_right h.ne',ite_eq_right h.ne,
    ite_eq_right h.not_gt,ite_eq_left h,zero_add,hf t l]

theorem half_sum (f : PackedPairs) (hf : ∀ l t, f l t = f t l) :
    (∑ l, ∑ t, halfPair f l t) = ∑ l, ∑ t, f l t := by
  have hs : (∑ t, ∑ l, halfPair f l t) = ∑ l, ∑ t, halfPair f l t := sum_comm
  have he : (∑ l, ∑ t, halfPair f l t) + (∑ t, ∑ l, halfPair f l t) =
      2 * (∑ l, ∑ t, f l t) := by
    rw [←sum_add_distrib,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [←sum_add_distrib,mul_sum]
    exact sum_congr rfl fun t _ => half_exchange f hf l t
  omega

theorem matrix_sym (p : Row) (l t : Slot) : Zmatrix p l t = Zmatrix p t l := by
  rw [Zmatrix,Zmatrix]
  refine sum_congr rfl fun a _ => ?_
  rw [Zentry,Zentry,mul_right_comm]

theorem reverse_sym (p : Row) (r : ReceiptLine) (l t : Slot) :
    reversePrice p r l t = reversePrice p r t l := by
  rw [reversePrice,reversePrice]
  refine sum_congr rfl fun y _ => sum_congr rfl fun g _ => ?_
  rw [mul_comm (weights r l y)]

theorem reflect_product (h : Polynomial ℤ) (k : ℕ) {a b c d e f : Polynomial ℤ}
    (ha : a = d) (hb : b = f) (hc : c = e) :
    a * h + k • (b * c) = d * h + k • (e * f) := by
  rw [ha,hb,hc,mul_comm f e]

set_option maxRecDepth 144 in
theorem coupled_sym (p : Row) (k : ℕ) (l t : Slot) :
    (Zmatrix p l t * Zmatrix p 0 0 + (k-1) • (Zmatrix p l 0 * Zmatrix p 0 t)) =
    (Zmatrix p t l * Zmatrix p 0 0 + (k-1) • (Zmatrix p t 0 * Zmatrix p 0 l)) :=
  reflect_product (Zmatrix p 0 0) (k-1) (matrix_sym p l t)
    (matrix_sym p l 0) (matrix_sym p 0 t)

#print axioms half_exchange
#print axioms half_sum
#print axioms matrix_sym
#print axioms reverse_sym
#print axioms reflect_product
#print axioms coupled_sym
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.5. Integer representatives
for the original pairs of inputs to the coupled sum. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def narrowMod (p : Row) := (smallBase:ℤ)^(lengthN p)
def broadMod (p : Row) := (largeBase:ℤ)^(lengthN p)
def inputMatrix (p : Row) (a : PackedPairs) : Prop :=
  ∀ l t, a l t ≡ (Zmatrix p l t).eval (smallBase:ℤ) [ZMOD narrowMod p]
def inputPrice (p : Row) (r : ReceiptLine) (x : PackedPairs) : Prop :=
  ∀ l t, x l t ≡ (reversePrice p r l t).eval (smallBase:ℤ) [ZMOD narrowMod p]
def slotProduct (r : ReceiptLine) (a x : PackedPairs) (l t : Slot) : ℤ :=
  x l t * (a l t * a 0 0 + ((owners r-1:ℕ):ℤ) * (a l 0 * a 0 t))
def pairEval (p : Row) (r : ReceiptLine) (l t : Slot) : ℤ :=
  (reversePrice p r l t *
    (Zmatrix p l t * Zmatrix p 0 0 + (owners r-1) • (Zmatrix p l 0 * Zmatrix p 0 t))).eval (smallBase:ℤ)
def orderedPack (p : Row) (r : ReceiptLine) (a x : PackedPairs) :=
  (∑ l, ∑ t, halfPair (slotProduct r a x) l t) % narrowMod p
attribute [local irreducible] narrowMod Zmatrix reversePrice smallBase

variable {p : Row} {r : ReceiptLine} {a x : PackedPairs}

theorem pair_eval_sym (p : Row) (r : ReceiptLine) (l t : Slot) :
    pairEval p r l t = pairEval p r t l := by
  rw [pairEval,pairEval,reverse_sym p r l t,coupled_sym p _ l t]

theorem pair_reduce (ha : inputMatrix p a) (hx : inputPrice p r x) (l t : Slot) :
    slotProduct r a x l t ≡ pairEval p r l t [ZMOD narrowMod p] := by
  unfold pairEval slotProduct
  rw [nsmul_eq_mul,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_natCast_mul,Polynomial.eval_mul]
  exact (hx l t).mul (((ha l t).mul (ha 0 0)).add
    (((ha l 0).mul (ha 0 t)).mul_left _))

theorem half_reduce (ha : inputMatrix p a) (hx : inputPrice p r x) (l t : Slot) :
    halfPair (slotProduct r a x) l t ≡ halfPair (pairEval p r) l t [ZMOD narrowMod p] := by
  unfold halfPair
  split
  · exact pair_reduce ha hx l t
  split
  · exact (pair_reduce ha hx l t).mul_left _
  exact Int.ModEq.refl _

theorem pack_reduce (ha : inputMatrix p a) (hx : inputPrice p r x) :
    orderedPack p r a x ≡ (slotBlock p r).eval (smallBase:ℤ) [ZMOD narrowMod p] := by
  have he : (∑ l, ∑ t, halfPair (pairEval p r) l t) =
      (slotBlock p r).eval (smallBase:ℤ) := by
    rw [half_sum _ (pair_eval_sym p r)]
    simp only [slotBlock,Polynomial.eval_finsetSum,pairEval]
  rw [orderedPack,←he]
  exact (Int.mod_modEq _ _).trans (Int.ModEq.sum fun l _ =>
    Int.ModEq.sum fun t _ => half_reduce ha hx l t)

#print axioms pair_eval_sym
#print axioms pair_reduce
#print axioms half_reduce
#print axioms pack_reduce
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.5. Rebase both narrow
polynomials and verify the full common power before the last product. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPack (pow34 pow34_correct center read_coeff)
open DigitSplit (changeWord changeWord_eval)
def raiseWord (p : Row) := changeWord smallBase largeBase (lengthN p) 17
def staple (p : Row) (r : ReceiptLine) (y : ℤ) :=
  let t := pow34 (broadMod p) y
  match r with
  | .I => t*y % broadMod p
  | _ => t
def liftedProduct (p : Row) (r : ReceiptLine) (y z : ℤ) :=
  staple p r (raiseWord p y) * raiseWord p z
def readPair (p : Row) (r : ReceiptLine) (a x : PackedPairs) :=
  center largeBase (edge p) (liftedProduct p r (a 0 0) (orderedPack p r a x))
attribute [local irreducible] narrowMod broadMod smallBase largeBase Zmatrix
variable {p : Row} {r : ReceiptLine} {a x : PackedPairs}

theorem staple_power (p : Row) (r : ReceiptLine) (y : ℤ) :
    staple p r y ≡ y^(owners r-2) [ZMOD broadMod p] := by
  have hs := pow34_correct (broadMod p) y
  cases r with
  | I =>
    change pow34 (broadMod p) y * y % broadMod p ≡ y^(34+1) [ZMOD broadMod p]
    rw [pow_succ]
    exact (Int.mod_modEq _ _).trans (hs.mul_right _)
  | J => exact hs
  | K => exact hs

theorem carrier_raise (h : OriginalBounds) (ha : inputMatrix p a) :
    raiseWord p (a 0 0) ≡ (Zmatrix p 0 0).eval (largeBase:ℤ) [ZMOD broadMod p] := by
  rw [broadMod,raiseWord]
  have hu := ha 0 0
  rw [narrowMod] at hu
  exact changeWord_eval _ _ validBases.1 (depth_ok p).2 hu (fun i _ => axisFits h p 0 0 i)

theorem slots_raise (h : OriginalBounds) (ha : inputMatrix p a) (hx : inputPrice p r x) :
    raiseWord p (orderedPack p r a x) ≡ (slotBlock p r).eval (largeBase:ℤ)
      [ZMOD broadMod p] := by
  rw [broadMod,raiseWord]
  have hu := pack_reduce ha hx
  rw [narrowMod] at hu
  exact changeWord_eval _ _ validBases.1 (depth_ok p).2 hu (fun i _ => smallFits h p r i)

theorem power_multiply {m y z w b : ℤ} {P Q : Polynomial ℤ} {k : ℕ}
    (hw : w ≡ y^k [ZMOD m]) (hy : y ≡ P.eval b [ZMOD m])
    (hz : z ≡ Q.eval b [ZMOD m]) :
    w * z ≡ (P^k * Q).eval b [ZMOD m] := by
  rw [Polynomial.eval_mul,Polynomial.eval_pow]
  exact (hw.trans (hy.pow _)).mul hz

set_option maxRecDepth 144 in
theorem lifted_reduce (h : OriginalBounds) (ha : inputMatrix p a) (hx : inputPrice p r x) :
    liftedProduct p r (a 0 0) (orderedPack p r a x) ≡ (Zmatrix p 0 0 ^ (owners r-2) * slotBlock p r).eval (largeBase:ℤ)
      [ZMOD broadMod p] :=
  power_multiply (staple_power p r (raiseWord p (a 0 0))) (carrier_raise h ha)
    (slots_raise h ha hx)

#print axioms staple_power
#print axioms carrier_raise
#print axioms slots_raise
#print axioms power_multiply
#print axioms lifted_reduce
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§13.8,14.5. The remaining data
and finite arithmetic are explicit, separate from the analytic premises. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def committed (p : Row) : ReceiptLine → ℤ
  | .I => readoutI p
  | .J => readoutJ p
  | .K => readoutK p
attribute [local irreducible] broadMod smallBase largeBase readoutI readoutJ readoutK
variable {p : Row} {r : ReceiptLine} {a x : PackedPairs}

theorem length_edge (p : Row) : lengthN p = edge p+1 := by
  have h := (depth_ok p).1
  change lengthN p = lengthN p - 1 + 1
  omega

theorem readPair_exact (h : OriginalBounds) (ha : inputMatrix p a) (hx : inputPrice p r x) :
    readPair p r a x = exactCharge p r := by
  have hx' := lifted_reduce h ha hx
  rw [broadMod,length_edge] at hx'
  rw [readPair,block_readout]
  exact RoughPack.read_coeff _ validBases.2 hx' (fun i _ => largeFits h p r i)

theorem packed_account (hD : D ≤ RoughBook.denom) (h : OriginalBounds)
    (A : Row → PackedPairs) (X : Row → ReceiptLine → PackedPairs)
    (ha : ∀ p, inputMatrix p (A p)) (hx : ∀ p r, inputPrice p r (X p r))
    (hv : ∀ p r, readPair p r (A p) (X p r) = committed p r) :
    signedBase - upperCuts - GateAuditFailures.Jfail fixed / divisor ≤ tierSigned true := by
  have he (p : Row) (r : ReceiptLine) : exactCharge p r = committed p r :=
    (readPair_exact h (ha p) (hx p r)).symm.trans (hv p r)
  exact through_values hD (fun p => he p .I) (fun p => he p .J) (fun p => he p .K)

#print axioms length_edge
#print axioms readPair_exact
#print axioms packed_account
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.6. The packed axis for the
four original dyadic marks. All retained powers fit in 2560 bits. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPack (half padded padded_eq)
def powerBase : ℕ := 2^2560
def cellBase (p : Row) : ℕ := smallBase ^ base p
def ordCount (p : Row) := 1421 / cutD p + 1
def rawAt (p : Row) (i : ℕ) : ℤ :=
  if h : i < 1422 then (markWord p ⟨i,h⟩:ℤ) else 0
def markInt (p : Row) := (markPolynomial p).map (Nat.castRingHom ℤ)
def marksRaw (p : Row) := padded powerBase 1422 11 (rawAt p)
attribute [local irreducible] markWord

theorem ordCount_le (p : Row) : ordCount p ≤ 32 := by fin_cases p <;> decide

theorem rawAt_mark (p : Row) (l : Label) : rawAt p l.val = (markWord p l:ℤ) := by
  rw [rawAt,dite_eq_left l.isLt]

theorem markInt_eval (p : Row) : marksRaw p = (markInt p).eval (powerBase:ℤ) := by
  rw [marksRaw,padded_eq _ _ (by decide : 1422 ≤ 2^11),markInt,markPolynomial,
    Polynomial.map_sum,Polynomial.eval_finsetSum]
  rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ => ?_
  rw [rawAt_mark,Polynomial.map_monomial,Polynomial.eval_monomial]
  rfl

theorem markInt_coef (p : Row) (k i : ℕ) :
    ((markInt p)^k).coeff i = (rawPower p k i:ℤ) := by
  rw [markInt,←Polynomial.map_pow,Polynomial.coeff_map,rawPolynomial]
  rfl

theorem lowFit (p : Row) {k : ℕ} (hk : k < ordCount p) (i : ℕ) :
    |((markInt p)^k).coeff i| < half powerBase := by
  rw [markInt_coef,abs_of_nonneg (Int.natCast_nonneg _)]
  have ht := single_le_sum (f:=rawPower p k) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self i))
  have he := (ht.trans (rawPrefix p i k)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 3*codeScale)
      (show k ≤ 31 from Nat.le_of_lt_succ (hk.trans_le (ordCount_le p))))
  refine (Int.ofNat_le.mpr he).trans_lt ?_
  decide +kernel

#print axioms ordCount_le
#print axioms rawAt_mark
#print axioms markInt_eval
#print axioms markInt_coef
#print axioms lowFit
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.6. Multiply modulo the low
power-word length. Divide by each factorial before assembling the grade. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open DigitSplit (rebuild rebuild_eq)
def powerMod := (powerBase:ℤ)^1422
def roll (p : Row) : ℕ → ℤ
  | 0 => 1
  | k+1 => roll p k * marksRaw p % powerMod
def regraded (p : Row) (k r : ℕ) (x : ℤ) :=
  (((x.toNat * codeScale) ⌈/⌉ (k.factorial*codeScale^k):ℕ):ℤ) *
    (smallBase:ℤ)^grade (cutW p) r k
def packedOrder (p : Row) (k : ℕ) :=
  rebuild (fun _ : Unit => powerBase) (cellBase p) 1422 11
    (fun i f => regraded p k i (f ())) (fun _ => roll p k)
def orderCell (p : Row) (k r : ℕ) :=
  (orderWord p k r:ℤ)*(smallBase:ℤ)^grade (cutW p) r k
attribute [local irreducible] powerBase powerMod smallBase markInt codeScale

theorem roll_eval (p : Row) (k : ℕ) :
    roll p k ≡ ((markInt p)^k).eval (powerBase:ℤ) [ZMOD powerMod] := by
  induction k with
  | zero => rw [roll,pow_zero,Polynomial.eval_one]
  | succ k ih =>
    rw [roll,pow_succ,Polynomial.eval_mul,markInt_eval]
    exact (Int.mod_modEq _ _).trans (ih.mul_right _)

theorem regrade_eq (p : Row) (k r : ℕ) :
    regraded p k r (((markInt p)^k).coeff r) = orderCell p k r := by
  rw [regraded,markInt_coef,Int.toNat_natCast]
  rfl

theorem packedOrder_eq (p : Row) {k : ℕ} (hk : k < ordCount p) :
    packedOrder p k = ∑ r ∈ range 1422, orderCell p k r * (cellBase p:ℤ)^r := by
  have hz := roll_eval p k
  rw [powerMod] at hz
  rw [packedOrder,rebuild_eq (fun _ : Unit => (markInt p)^k) _ _
    (fun _ => by decide +kernel) (by decide : 1422 ≤ 2^11) (fun _ => hz)
    (fun _ i _ => lowFit p hk i)]
  exact sum_congr rfl fun i _ => by rw [regrade_eq]

#print axioms roll_eval
#print axioms regrade_eq
#print axioms packedOrder_eq
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.6. Excess orders vanish at
the original support before taking any low-word prefix. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

theorem low_order_zero (p : Row) {k r : ℕ} (h : r < k*cutD p) :
    rawPower p k r = 0 := by
  unfold rawPower
  refine sum_eq_zero fun x _ => ?_
  split
  next he =>
    have ht : ∃ i, (x i).val < cutD p := by
      by_contra! hn
      have hs : k*cutD p = ∑ _i : Fin k, cutD p := by
        rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      rw [←he,hs,size] at h
      exact h.not_ge (sum_le_sum fun i _ => hn i)
    obtain ⟨i,hi⟩ := ht
    apply prod_eq_zero (mem_univ i)
    rw [markWord,ite_eq_right (show ¬(cutD p ≤ (x i).val ∧ (x i).val ≤ 749) by omega)]
  exact rfl

theorem low_order_omit (p : Row) {j k r : ℕ} (hk : j/cutD p < k) (hr : r ≤ j) :
    orderWord p k r = 0 := by
  have hs := hr.trans_lt ((Nat.div_lt_iff_lt_mul (cut_ok p).2.2.1).mp hk)
  rw [orderWord,low_order_zero p hs,zero_mul,zero_ceilDiv]

theorem low_band (p : Row) {j : ℕ} (hj : j ≤ 1421) (g : ℕ) :
    bandWord p j g = ∑ k ∈ range (ordCount p), ∑ r ∈ range (j+1),
      if grade (cutW p) r k = g then orderWord p k r else 0 := by
  rw [bandWord]
  have hs : j/cutD p+1 ≤ ordCount p := Nat.succ_le_succ (Nat.div_le_div_right hj)
  refine sum_subset (range_mono hs) fun k _ hk => ?_
  have ht : j/cutD p < k := by rw [mem_range] at hk; omega
  exact sum_eq_zero fun r hr => by
    rw [low_order_omit p ht (Nat.le_of_lt_succ (mem_range.mp hr)),ite_self]

#print axioms low_order_zero
#print axioms low_order_omit
#print axioms low_band
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.6. Expand the full actual grade
line, then return to the same sum over retained physical positions. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def bandLine (p : Row) (j : ℕ) :=
  ∑ g ∈ range (base p), (bandWord p j g:ℤ) * (smallBase:ℤ)^g
def packedRank (p : Row) (r : ℕ) := ∑ k ∈ range (ordCount p), orderCell p k r
def totalOrders (p : Row) := RoughPack.padded 1 (ordCount p) 5 (packedOrder p)
attribute [local irreducible] orderWord smallBase packedOrder

theorem oneGrade (p : Row) {r k : ℕ} (hr : r ≤ 1421) (hk : k < ordCount p) :
    (∑ g ∈ range (base p),
      ((if grade (cutW p) r k = g then orderWord p k r else 0:ℕ):ℤ) *
        (smallBase:ℤ)^g) = orderCell p k r := by
  have h : grade (cutW p) r k < base p :=
    grade_radix (cut_ok p).2.2.2.1 (le_refl 1421) hr (Nat.le_of_lt_succ hk)
  rw [sum_eq_single_of_mem _ (mem_range.mpr h)]
  · simp only [ite_true,orderCell]
  intro g _ hn
  rw [ite_eq_right (Ne.symm hn),Nat.cast_zero,zero_mul]

theorem bandLine_eq (p : Row) {j : ℕ} (hj : j ≤ 1421) :
    bandLine p j = ∑ r ∈ range (j+1), packedRank p r := by
  unfold bandLine packedRank
  simp only [low_band p hj,Nat.cast_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r hr => oneGrade p
    ((Nat.le_of_lt_succ (mem_range.mp hr)).trans hj) (mem_range.mp hk)

theorem totalOrders_eq (p : Row) :
    totalOrders p = ∑ r ∈ range 1422, packedRank p r * (cellBase p:ℤ)^r := by
  rw [totalOrders,RoughPack.padded_eq _ _ (show ordCount p ≤ 2^5 from ordCount_le p)]
  simp only [Nat.cast_one,one_pow,mul_one,packedRank,sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k hk => packedOrder_eq p (mem_range.mp hk)

#print axioms oneGrade
#print axioms bandLine_eq
#print axioms totalOrders_eq
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§14.6–7. Apply the cumulative
sum as a truncated ordinary convolution at a single integer base. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPack (prefix_eq direct direct_coeff offset_eq)
def geomWord (b n : ℕ) := ((b:ℤ)^n-1)/((b:ℤ)-1)
def runWord (b n : ℕ) (z : ℤ) := z * geomWord b n % (b:ℤ)^n
def dataWord (b n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ range n, f i * (b:ℤ)^i
variable {n b : ℕ}

theorem low_sum (P : Polynomial ℤ) (f : ℕ → ℤ)
    (h : ∀ i < n, P.coeff i = f i) :
    P.eval (b:ℤ) ≡ dataWord b n f [ZMOD (b:ℤ)^n] := by
  have ht : (∑ i ∈ range n, P.coeff i * (b:ℤ)^i) = dataWord b n f :=
    sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
  have hm := prefix_eq P b n
  rwa [ht] at hm

theorem direct_eval (f : ℕ → ℤ) :
    (direct n f).eval (b:ℤ) ≡ dataWord b n f [ZMOD (b:ℤ)^n] :=
  low_sum _ _ (fun _ hi => direct_coeff f hi.le)

theorem prefix_mul (f : ℕ → ℤ) {i : ℕ} (hi : i < n) :
    (direct n f * direct n (fun _ => 1)).coeff i = ∑ j ∈ range (i+1), f j := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j hj => ?_
  have ht := mem_range.mp hj
  rw [direct_coeff f (by omega : j ≤ n), direct_coeff _ (by omega : i-j ≤ n),mul_one]

theorem runWord_eq {z : ℤ} (hb : 1 < b) (f g : ℕ → ℤ)
    (hz : z ≡ dataWord b n f [ZMOD (b:ℤ)^n])
    (hg : ∀ i < n, g i = ∑ j ∈ range (i+1), f j) :
    runWord b n z ≡ dataWord b n g [ZMOD (b:ℤ)^n] := by
  have he : geomWord b n = dataWord b n (fun _ => 1) := by
    rw [geomWord,offset_eq hb,dataWord]
    simp only [one_mul]
  have hc := (direct_eval (b:=b) (n:=n) (fun _ => 1)).symm
  rw [←he] at hc
  have hu := (hz.trans (direct_eval f).symm).mul hc
  rw [←Polynomial.eval_mul] at hu
  exact ((Int.mod_modEq _ _).trans hu).trans (low_sum _ _
    (fun i hi => (prefix_mul f hi).trans (hg i hi).symm))

#print axioms low_sum
#print axioms direct_eval
#print axioms prefix_mul
#print axioms runWord_eq
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§14.6–7. The original single-axis
label table and its second physical cumulative sum, at one common base. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def Cword (p : Row) := runWord (cellBase p) 1422 (totalOrders p)
def Jword (p : Row) := runWord (cellBase p) 1422 (Cword p)
def accumulated (p : Row) (j g : ℕ) := ∑ i ∈ range (j+1), bandWord p i g
def runningLine (p : Row) (j : ℕ) :=
  ∑ g ∈ range (base p), (accumulated p j g:ℤ)*(smallBase:ℤ)^g
def lineData (p : Row) (z : ℤ) (f : ℕ → ℤ) :=
  z ≡ dataWord (cellBase p) 1422 f [ZMOD (cellBase p:ℤ)^1422]
attribute [local irreducible] smallBase bandWord

theorem radix_bounds (p : Row) : 0 < base p ∧ base p ≤ 84 := by fin_cases p <;> decide
theorem cell_pos (p : Row) : 1 < cellBase p := by
  exact one_lt_pow₀ validBases.1 (radix_bounds p).1.ne'

theorem Cword_eq (p : Row) : lineData p (Cword p) (bandLine p) := by
  refine runWord_eq (cell_pos p) (packedRank p) _ ?_
    (fun _ hi => bandLine_eq p (Nat.le_of_lt_succ hi))
  rw [totalOrders_eq,dataWord]

theorem runningLine_eq (p : Row) (j : ℕ) :
    runningLine p j = ∑ i ∈ range (j+1), bandLine p i := by
  simp only [runningLine,accumulated,Nat.cast_sum,sum_mul,bandLine]
  exact sum_comm

theorem Jword_eq (p : Row) : lineData p (Jword p) (runningLine p) :=
  runWord_eq (cell_pos p) (bandLine p) (runningLine p) (Cword_eq p)
    (fun i _ => runningLine_eq p i)

#print axioms radix_bounds
#print axioms cell_pos
#print axioms Cword_eq
#print axioms runningLine_eq
#print axioms Jword_eq
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.7. Uniform coefficient and
row bounds for both low prefixes. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPack (half)
attribute [local irreducible] smallBase bandWord
theorem line_mass (p : Row) {j : ℕ} (hj : j ≤ 1421) :
    (∑ g ∈ range (base p), bandWord p j g) ≤ 21*codeScale := by
  rw [←Fin.sum_univ_eq_sum_range]
  exact band_mass p hj

theorem acc_mass (p : Row) {j : ℕ} (hj : j ≤ 1421) :
    (∑ g ∈ range (base p), accumulated p j g) ≤ 2^95 := by
  unfold accumulated
  rw [sum_comm]
  have hs (i : ℕ) (hi : i ∈ range (j+1)) :=
    line_mass p ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj)
  refine (sum_le_sum hs).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (show j+1 ≤ 1422 by omega)).trans (by decide +kernel)

theorem line_fit (p : Row) (f : ℕ → ℤ) (h : ∀ i < base p, |f i| ≤ 2^237) :
    |dataWord smallBase (base p) f| < half (cellBase p) := by
  have hb : (1:ℤ) < smallBase := by exact_mod_cast validBases.1
  have ht (i : ℕ) (hi : i ∈ range (base p)) :
      |f i * (smallBase:ℤ)^i| ≤ 2^237 * (smallBase:ℤ)^(base p - 1) := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg (by omega : (0:ℤ) ≤ smallBase) _)]
    exact mul_le_mul (h i (mem_range.mp hi))
      (pow_le_pow_right₀ hb.le (Nat.le_sub_one_of_lt (mem_range.mp hi)))
      (pow_nonneg (by omega) _) (by positivity)
  have he := (abs_sum_le_sum_abs _ _).trans (sum_le_sum ht)
  rw [sum_const,card_range,nsmul_eq_mul] at he
  have hu : ((base p:ℤ) * (2^237 * (smallBase:ℤ)^(base p-1))) ≤
      ((smallBase:ℤ)-2) * (smallBase:ℤ)^(base p-1)/2 := by
    rw [Int.le_ediv_iff_mul_le (by decide : (0:ℤ) < 2),←mul_assoc,mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hv : (base p:ℤ) ≤ 84 := by exact_mod_cast (radix_bounds p).2
    have hz : (84:ℤ)*2^237*2 ≤ (smallBase:ℤ)-2 := by decide +kernel
    linarith only [hv,hz]
  have hv : (cellBase p:ℤ) = (smallBase:ℤ)*(smallBase:ℤ)^(base p-1) := by
    rw [cellBase,Nat.cast_pow,←pow_succ',Nat.sub_add_cancel (radix_bounds p).1]
  have hp : 0 < (smallBase:ℤ)^(base p - 1) := by positivity
  refine he.trans_lt (hu.trans_lt ?_)
  rw [sub_mul,←hv,half]
  omega

#print axioms line_mass
#print axioms acc_mass
#print axioms line_fit
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§14.6–7. Every entry of the
actual two cumulative rows fits inside the first signed block. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

attribute [local irreducible] bandWord accumulated
theorem bandLine_fit (p : Row) {j : ℕ} (hj : j ≤ 1421) :
    |bandLine p j| < RoughPack.half (cellBase p) := by
  refine line_fit p (fun i => (bandWord p j i:ℤ)) fun i hi => ?_
  have hs := (single_le_sum (f:=bandWord p j) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr hi)).trans (line_mass p hj)
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact (Int.ofNat_le.mpr hs).trans (by decide +kernel)

theorem runningLine_fit (p : Row) {j : ℕ} (hj : j ≤ 1421) :
    |runningLine p j| < RoughPack.half (cellBase p) := by
  refine line_fit p (fun i => (accumulated p j i:ℤ)) fun i hi => ?_
  have hs := (single_le_sum (f:=accumulated p j) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr hi)).trans (acc_mass p hj)
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact (Int.ofNat_le.mpr hs).trans (by decide +kernel)

theorem suffix_totals (p : Row) (j a : ℕ) :
    zWord p j a = ∑ g ∈ range (base p), if a ≤ g then accumulated p j g else 0 := by
  unfold zWord suffixWord accumulated
  rw [sum_comm, Fin.sum_univ_eq_sum_range (fun g => ∑ i ∈ range (j+1),
    if a ≤ g then bandWord p i g else 0)]
  exact sum_congr rfl fun g _ => by by_cases h : a ≤ g <;> simp [h]

theorem suffix_fits (p : Row) {j : ℕ} (hj : j ≤ 1421) (a : ℕ) :
    0 ≤ (zWord p j a:ℤ) ∧ (zWord p j a:ℤ) < smallBase := by
  refine ⟨Int.natCast_nonneg _,?_⟩
  exact (Int.ofNat_le.mpr (zcap p hj a)).trans_lt (by decide +kernel)

#print axioms bandLine_fit
#print axioms runningLine_fit
#print axioms suffix_totals
#print axioms suffix_fits
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.7. Ordinary cumulative
grade multiplication in base b, with signed Euclidean quotient. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

open RoughPack (offset_eq)
variable {b n : ℕ}

theorem geom_add (hb : 1 < b) (u v : ℕ) :
    geomWord b (u+v) = geomWord b u + (b:ℤ)^u * geomWord b v := by
  simp only [geomWord,offset_eq hb]
  rw [sum_range_add,mul_sum]
  simp only [pow_add]

theorem geom_mono (hb : 1 < b) {u v : ℕ} (h : u ≤ v) :
    geomWord b u ≤ geomWord b v := by
  simp only [geomWord,offset_eq hb]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

theorem geom_scale (hb : 1 < b) (n : ℕ) :
    ((b:ℤ)-1)*geomWord b n = (b:ℤ)^n-1 := by
  rw [geomWord,offset_eq hb,mul_comm,geom_sum_mul]

theorem geom_shift (hb : 1 < b) (hn : 0 < n) (g : ℕ) :
    (b:ℤ)^g * geomWord b n =
      (geomWord b (n-1) - geomWord b g) + (b:ℤ)^(n-1) * geomWord b (g+1) := by
  have h₁ := geom_add hb g n
  have h₂ := geom_add hb (n-1) (g+1)
  rw [show n-1+(g+1) = g+n by omega] at h₂
  linarith only [h₁,h₂]

def remainder (b n : ℕ) (f : ℕ → ℕ) :=
  ∑ g ∈ range n, (f g:ℤ)*(geomWord b (n-1)-geomWord b g)

theorem remainder_fits (hb : 1 < b) {f : ℕ → ℕ} (hf : (∑ g ∈ range n, f g) < b) :
    0 ≤ remainder b n f ∧ remainder b n f < (b:ℤ)^(n-1) := by
  have hp (i : ℕ) : 0 ≤ geomWord b i := by
    rw [geomWord,offset_eq hb]
    exact sum_nonneg fun _ _ => by positivity
  constructor
  · exact sum_nonneg fun g hg => mul_nonneg (Int.natCast_nonneg _)
      (sub_nonneg.mpr (geom_mono hb (Nat.le_sub_one_of_lt (mem_range.mp hg))))
  have hs : (∑ g ∈ range n, (f g:ℤ)) ≤ (b:ℤ)-1 := by
    rw [←Nat.cast_sum]
    omega
  have hm := mul_le_mul_of_nonneg_right hs (hp (n-1))
  rw [sum_mul,geom_scale hb] at hm
  refine lt_of_le_of_lt ?_ (show (b:ℤ)^(n-1)-1 < (b:ℤ)^(n-1) by omega)
  exact le_trans (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (sub_le_self _ (hp g))
    (Int.natCast_nonneg _)) hm

#print axioms geom_add
#print axioms geom_mono
#print axioms geom_scale
#print axioms geom_shift
#print axioms remainder_fits
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.7. Extract the complete suffix
table with one multiply and one quotient per physical line. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def obtainSuffix (b n : ℕ) (z : ℤ) := z * geomWord b n / (b:ℤ)^(n-1)

theorem obtainSuffix_eq {b n : ℕ} (hb : 1 < b) (hn : 0 < n) {f : ℕ → ℕ}
    (hf : (∑ g ∈ range n, f g) < b) :
    obtainSuffix b n (dataWord b n fun i => (f i:ℤ)) =
      ∑ g ∈ range n, (f g:ℤ)*geomWord b (g+1) := by
  have ht : dataWord b n (fun i => (f i:ℤ))*geomWord b n =
      remainder b n f + (b:ℤ)^(n-1)*(∑ g ∈ range n, (f g:ℤ)*geomWord b (g+1)) := by
    rw [dataWord,sum_mul,mul_sum,remainder,←sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [mul_assoc,geom_shift hb hn,mul_add,mul_left_comm _ ((b:ℤ)^(n-1))]
  obtain ⟨hl,hu⟩ := remainder_fits hb hf
  rw [obtainSuffix,ht,Int.add_mul_ediv_left _ _
      (pow_ne_zero _ (RoughPack.span_pos hb).ne'),Int.ediv_eq_zero_of_lt hl hu,zero_add]

theorem sum_geom_grade {b n : ℕ} (hb : 1 < b) {g : ℕ} (hg : g < n) (v : ℕ) :
    (v:ℤ) * geomWord b (g+1) =
    ∑ a ∈ range n, ((if a ≤ g then v else 0:ℕ):ℤ)*(b:ℤ)^a := by
  have he : (range n).filter (fun a => a ≤ g) = range (g+1) := by
    ext a
    simp only [mem_filter,mem_range]
    omega
  rw [geomWord,RoughPack.offset_eq hb,←he,mul_sum,sum_filter]
  exact sum_congr rfl fun a _ => by by_cases h : a ≤ g <;> simp [h]

theorem actual_suffix (p : Row) {j : ℕ} (hj : j ≤ 1421) :
    obtainSuffix smallBase (base p) (runningLine p j) =
      dataWord smallBase (base p) (fun a => (zWord p j a:ℤ)) := by
  have h := (acc_mass p hj).trans_lt (by decide +kernel : 2^95 < smallBase)
  rw [show runningLine p j = dataWord smallBase (base p)
      (fun i => (accumulated p j i:ℤ)) from rfl,
    obtainSuffix_eq validBases.1 (radix_bounds p).1 h]
  simp only [dataWord,suffix_totals,Nat.cast_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun g hg => sum_geom_grade validBases.1 (mem_range.mp hg) _

#print axioms obtainSuffix_eq
#print axioms sum_geom_grade
#print axioms actual_suffix
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.7. The exact reversed grade
index. Grade one is repeated at the boundary of the two pieces. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def subSuffix (p : Row) (x : ℤ) := obtainSuffix smallBase (base p) x / (smallBase:ℤ)
def turnLine (p : Row) (x : ℤ) :=
  let y := subSuffix p x
  y % (smallBase:ℤ) * geomWord smallBase (base p - minimum p) +
    (smallBase:ℤ)^(base p-minimum p) * (y % (smallBase:ℤ)^(minimum p))
def segment (p : Row) (j : ℕ) (i : ℕ) := (zWord p j (1+i):ℤ)
attribute [local irreducible] smallBase zWord runningLine

theorem subSuffix_eq (p : Row) {j : ℕ} (hj : j ≤ 1421) :
    subSuffix p (runningLine p j) = dataWord smallBase (base p-1) (segment p j) := by
  rw [subSuffix,actual_suffix p hj]
  have h := (DigitSplit.cut_lo_hi (fun i => (zWord p j i:ℤ)) validBases.1
    (n:=base p) (fun i _ => suffix_fits p hj i) (m:=1) (radix_bounds p).1).2
  rw [pow_one] at h
  exact h

theorem suffix_lesser (p : Row) {j : ℕ} (hj : j ≤ 1421) {n : ℕ} (hn : n < base p) :
    subSuffix p (runningLine p j) % (smallBase:ℤ)^n = dataWord smallBase n (segment p j) := by
  rw [subSuffix_eq p hj]
  exact (DigitSplit.cut_lo_hi (segment p j) validBases.1
    (n:=base p-1) (fun i _ => suffix_fits p hj (1+i)) (Nat.le_sub_one_of_lt hn)).1

theorem turnLine_eq (p : Row) {j : ℕ} (hj : j ≤ 1421) :
    turnLine p (runningLine p j) = (zWord p j 1:ℤ) * geomWord smallBase (base p-minimum p) +
      (smallBase:ℤ)^(base p-minimum p) * dataWord smallBase (minimum p) (segment p j) := by
  have h := suffix_lesser p hj (show 1 < base p from Nat.lt_of_le_of_lt (base_ok p).1 (base_ok p).2.1)
  rw [pow_one,dataWord,sum_range_one,segment,Nat.add_zero,pow_zero,mul_one] at h
  simp only [turnLine,h,suffix_lesser p hj (base_ok p).2.1]

#print axioms subSuffix_eq
#print axioms suffix_lesser
#print axioms turnLine_eq
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.7. Reconstruct the K insertion
before multiplication by the nonnegative price factor at physical y. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def originalGrade (p : Row) (i : ℕ) := base p-1-i
def inserts (p : Row) (j i : ℕ) :=
  (zWord p j (firstLabel p (originalGrade p i)):ℤ)
attribute [local irreducible] smallBase zWord

theorem early_index (p : Row) {i : ℕ} (hi : i < base p-minimum p) :
    minimum p ≤ originalGrade p i := by
  unfold originalGrade
  omega

theorem late_index (p : Row) {i : ℕ} (hi : i < minimum p) :
    minimum p - originalGrade p (base p-minimum p+i) = 1+i ∧
    originalGrade p (base p-minimum p+i) < minimum p := by
  have hs := (base_ok p).2.1
  unfold originalGrade
  omega

theorem insert_early (p : Row) (j : ℕ) {i : ℕ} (hi : i < base p-minimum p) :
    inserts p j i = (zWord p j 1:ℤ) := by
  rw [inserts,firstLabel,Nat.sub_eq_zero_of_le (early_index p hi),max_eq_left (by decide)]

theorem insert_late (p : Row) (j : ℕ) {i : ℕ} (hi : i < minimum p) :
    inserts p j (base p-minimum p+i) = segment p j i := by
  rw [inserts,firstLabel,(late_index p hi).1,max_eq_right (by omega)]
  rfl

theorem turn_original (p : Row) {j : ℕ} (hj : j ≤ 1421) :
    turnLine p (runningLine p j) = dataWord smallBase (base p) (inserts p j) := by
  have hl := (base_ok p).2.1.le
  rw [turnLine_eq p hj,geomWord,RoughPack.offset_eq validBases.1,dataWord,dataWord]
  conv_rhs => rw [←Nat.sub_add_cancel hl,sum_range_add]
  rw [mul_sum,mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [insert_early p j (mem_range.mp hi)]
  exact sum_congr rfl fun i hi => by rw [insert_late p j (mem_range.mp hi),pow_add,mul_left_comm]

#print axioms early_index
#print axioms late_index
#print axioms insert_early
#print axioms insert_late
#print axioms turn_original
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.7. All three price tables in
reverse order. Their per-label representations are still signed integers. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def backwardTag (p : Row) (r : ReceiptLine) (j i : ℕ) :=
  priceMark p r (1421-j) (originalGrade p i)
def tagLine (p : Row) (r : ReceiptLine) (j : ℕ) :=
  dataWord smallBase (base p) (backwardTag p r j)
def ordinaryTag (p : Row) := geomWord smallBase (base p-minimum p)
def extraTag (p : Row) (j : ℕ) (z : ℤ) := (qWord (1421-j):ℤ) * turnLine p z
attribute [local irreducible] smallBase zWord qWord

theorem ordinaryTag_eq (p : Row) {r : ReceiptLine} (hr : r ≠ .K) (j : ℕ) :
    ordinaryTag p = tagLine p r j := by
  have he (i : ℕ) : backwardTag p r j i =
      if minimum p ≤ originalGrade p i then 1 else 0 := by
    cases r with
    | I => rfl
    | J => rfl
    | K => contradiction
  have hh : (range (base p)).filter (fun i => minimum p ≤ originalGrade p i) =
      range (base p-minimum p) := by
    have hp := (base_ok p).1
    apply Finset.ext
    intro i
    rw [Finset.mem_filter,mem_range,mem_range,originalGrade]
    omega
  simp only [tagLine,dataWord,he,ite_mul,one_mul,zero_mul,←sum_filter,hh,
    ordinaryTag,geomWord,RoughPack.offset_eq validBases.1]

theorem extraTag_eq (p : Row) {j : ℕ} (hj : j ≤ 1421) :
    extraTag p j (runningLine p j) = tagLine p .K j := by
  rw [extraTag,turn_original p hj,dataWord,tagLine,dataWord,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_assoc,backwardTag,priceMark,Nat.sub_sub_self hj]
  rfl

theorem tagLine_fit (p : Row) (r : ReceiptLine) (j : ℕ) :
    |tagLine p r j| < RoughPack.half (cellBase p) := by
  refine line_fit p (backwardTag p r j) fun i _ => ?_
  have ht : originalGrade p i < base p := by
    have h := (radix_bounds p).1
    unfold originalGrade
    omega
  have hs : priceLimit r ≤ 2^237 := by cases r <;> decide +kernel
  exact (tagsFit p r (1421-j) (Nat.sub_le _ _) ⟨_,ht⟩).trans hs

#print axioms ordinaryTag_eq
#print axioms extraTag_eq
#print axioms tagLine_fit
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§14.7–8. The first application
of mixed-input digit splitting turns the second prefix into K prices. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def priceData (p : Row) : ReceiptLine → ℤ
  | .I | .J => ordinaryTag p * geomWord (cellBase p) 1422
  | .K => DigitSplit.rebuild (fun _ : Unit => cellBase p) (cellBase p) 1422 11
      (fun i z => extraTag p i (z ())) (fun _ => Jword p)
attribute [local irreducible] cellBase Jword ordinaryTag

theorem tag_geometric (p : Row) {r : ReceiptLine} (hr : r ≠ .K) :
    ordinaryTag p * geomWord (cellBase p) 1422 =
      dataWord (cellBase p) 1422 (tagLine p r) := by
  rw [geomWord,RoughPack.offset_eq (cell_pos p),mul_sum]
  exact sum_congr rfl fun i _ => by rw [ordinaryTag_eq p hr i]

theorem priceData_eq (p : Row) (r : ReceiptLine) :
    priceData p r = dataWord (cellBase p) 1422 (tagLine p r) := by
  cases r with
  | I => exact tag_geometric p (r:=.I) (by decide)
  | J => exact tag_geometric p (r:=.J) (by decide)
  | K =>
    have hh := Jword_eq p
    rw [lineData,dataWord] at hh
    rw [priceData,DigitSplit.rebuild_sum (fun _ : Unit => runningLine p) _ _
      (fun _ => cell_pos p) (by decide : 1422 ≤ 2^11) (fun _ => hh)
      (fun _ i hi => runningLine_fit p (Nat.le_of_lt_succ hi))]
    exact sum_congr rfl fun i hi => by rw [extraTag_eq p (Nat.le_of_lt_succ (mem_range.mp hi))]

#print axioms tag_geometric
#print axioms priceData_eq
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.8. Two original columns and
one row of mark digits are packed in three separate input lanes. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

inductive Lane where | left | right | tags
def three {α : Type} (x y z : α) : Lane → α
  | .left => x
  | .right => y
  | .tags => z
def columns (p : Row) (d : ℕ) (x y z : ℤ) :=
  DigitSplit.rebuild (three d d (cellBase p)) (cellBase p) 1422 11
    (fun _ f => f .left * f .right * f .tags) (three x y z)
def puts (d : ℕ) (f : ℕ → ℤ) (x : ℤ) :=
  x ≡ dataWord d 1422 f [ZMOD (d:ℤ)^1422]
def fitsLine (d : ℕ) (f : ℕ → ℤ) := ∀ i < 1422, |f i| < RoughPack.half d
def against (p : Row) (f g t : ℕ → ℤ) :=
  dataWord (cellBase p) 1422 (fun i => f i*g i*t i)

theorem columns_eq (p : Row) {d : ℕ} (hd : 1 < d) {x y z : ℤ} {f g t : ℕ → ℤ}
    (hx : puts d f x) (hy : puts d g y) (hz : lineData p z t)
    (hf : fitsLine d f) (hg : fitsLine d g) (ht : fitsLine (cellBase p) t) :
    columns p d x y z = against p f g t := by
  have hb (j : Lane) : 1 < three d d (cellBase p) j := by
    cases j
    · exact hd
    · exact hd
    · exact cell_pos p
  have hu (j : Lane) :
      three x y z j ≡ dataWord (three d d (cellBase p) j) 1422 (three f g t j)
        [ZMOD ((three d d (cellBase p) j:ℕ):ℤ)^1422] := by
    cases j
    · exact hx
    · exact hy
    · exact hz
  have hv (j : Lane) : fitsLine (three d d (cellBase p) j) (three f g t j) := by
    cases j
    · exact hf
    · exact hg
    · exact ht
  unfold dataWord at hu
  exact DigitSplit.rebuild_sum (three f g t) (cellBase p)
    (fun _ F => F .left * F .right * F .tags) hb (by decide : 1422 ≤ 2^11) hu hv

#print axioms columns_eq
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.8. Evaluate the exact original
single-axis matrix by physical rows and ordinary grade order. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

attribute [local irreducible] smallBase RoughWitness.profile bandWord
theorem axis_exp (p : Row) (j g : ℕ) :
    (smallBase:ℤ)^(base p*j+g) = (smallBase:ℤ)^g * (cellBase p:ℤ)^j := by
  rw [pow_add,pow_mul,cellBase,Nat.cast_pow,mul_comm]

theorem axisByLine (p : Row) (l t : Slot) :
    (Zmatrix p l t).eval (smallBase:ℤ) =
      against p (RoughWitness.profile l) (RoughWitness.profile t) (bandLine p) := by
  rw [Zmatrix,Polynomial.eval_finsetSum,Fintype.sum_prod_type,against,dataWord]
  conv_rhs => rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [bandLine,mul_sum,sum_mul]
  conv_rhs => rw [←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun g _ => ?_
  rw [Polynomial.eval_monomial,Zentry,stamp]
  change (bandWord p j.val g.val:ℤ) * RoughWitness.profile l j.val *
    RoughWitness.profile t j.val * (smallBase:ℤ)^(base p*j.val+g.val) = _
  rw [axis_exp]
  ring

theorem reverse_location (p : Row) {j i : ℕ} (hj : j ≤ 1421) (hi : i < base p) :
    edge p - (base p*(1421-j) + originalGrade p i) = base p*j+i := by
  have he : base p*(1421-j)+base p*j = 1421*base p := by
    rw [←Nat.mul_add,Nat.sub_add_cancel hj,Nat.mul_comm]
  unfold edge originalGrade
  omega

def firstEra (r : ReceiptLine) (l : Slot) (j : ℕ) := weights r l (1421-j)
def reflected (p : Row) (r : ReceiptLine) (l t : Slot) (y g : ℕ) :=
  priceMark p r y g * (weights r l y * weights r t y) *
    (smallBase:ℤ)^(edge p-(base p*y+g))

theorem reflected_sum (p : Row) (r : ReceiptLine) (l t : Slot) :
    (reversePrice p r l t).eval (smallBase:ℤ) =
      ∑ j ∈ range 1422, ∑ i ∈ range (base p),
        reflected p r l t (1421-j) (originalGrade p i) := by
  simp only [reversePrice,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  conv_lhs => rw [←sum_range_reflect]
  refine sum_congr rfl fun j _ => ?_
  change (∑ g : Fin (base p), reflected p r l t (1421-j) g.val) = _
  rw [Fin.sum_univ_eq_sum_range (reflected p r l t (1421-j))]
  exact (sum_range_reflect _ _).symm

#print axioms axis_exp
#print axioms axisByLine
#print axioms reverse_location
#print axioms reflected_sum
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.8. The signed reverse reading
is exactly the same two-column operation with both indices reflected. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

attribute [local irreducible] smallBase priceMark weights

theorem priceByLine (p : Row) (r : ReceiptLine) (l t : Slot) :
    (reversePrice p r l t).eval (smallBase:ℤ) =
      against p (firstEra r l) (firstEra r t) (tagLine p r) := by
  rw [reflected_sum,against,dataWord]
  refine sum_congr rfl fun j hj => ?_
  rw [tagLine,dataWord,mul_sum,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [reflected,reverse_location p (Nat.le_of_lt_succ (mem_range.mp hj)) (mem_range.mp hi),
    axis_exp,backwardTag,firstEra,firstEra]
  ring

def profileRadix : ℕ := 2^43
def weightRadix : ReceiptLine → ℕ
  | .I => 2^51
  | _ => 2^216
def fromProfiles (p : Row) (v : Slot → ℤ) : PackedPairs :=
  fun l t => columns p profileRadix (v l) (v t) (Cword p)
def fromWeights (p : Row) (r : ReceiptLine) (v : Slot → ℤ) : PackedPairs :=
  fun l t => columns p (weightRadix r) (v l) (v t) (priceData p r)

theorem profiles_width (h : OriginalBounds) (l : Slot) :
    fitsLine profileRadix (RoughWitness.profile l) :=
  fun i hi => (h.profile_ok l i (Nat.le_of_lt_succ hi)).trans_lt (by decide +kernel)

theorem weights_width (h : OriginalBounds) (r : ReceiptLine) (l : Slot) :
    fitsLine (weightRadix r) (firstEra r l) := by
  intro i _
  have hb := slotsFit h.weight_ok h.erase_ok r l (1421-i) (Nat.sub_le _ _)
  exact hb.trans_lt (show weightLimit r < RoughPack.half (weightRadix r)
    by cases r <;> decide +kernel)

#print axioms priceByLine
#print axioms profiles_width
#print axioms weights_width
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §14.8. Identify the actual packed
matrix and price inputs with no external approximation hypotheses. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def integerColumn (d : ℕ) (f : ℕ → ℤ) := RoughPack.padded d 1422 11 f
def trueAxes (l : Slot) := integerColumn profileRadix (RoughWitness.profile l)
def trueBack (r : ReceiptLine) (l : Slot) := integerColumn (weightRadix r) (firstEra r l)
attribute [local irreducible] Zmatrix reversePrice smallBase Cword bandLine priceData tagLine

theorem trueAxes_pack (l : Slot) : puts profileRadix (RoughWitness.profile l) (trueAxes l) := by
  rw [puts,trueAxes,integerColumn,RoughPack.padded_eq _ _ (by decide : 1422 ≤ 2^11),dataWord]

theorem trueBack_pack (r : ReceiptLine) (l : Slot) :
    puts (weightRadix r) (firstEra r l) (trueBack r l) := by
  rw [puts,trueBack,integerColumn,RoughPack.padded_eq _ _ (by decide : 1422 ≤ 2^11),dataWord]

theorem axes_read (h : OriginalBounds) (p : Row) {v : Slot → ℤ}
    (hv : ∀ l, puts profileRadix (RoughWitness.profile l) (v l)) :
    inputMatrix p (fromProfiles p v) := by
  intro l t
  rw [fromProfiles,columns_eq p (by decide : 1 < profileRadix)
    (hv l) (hv t) (Cword_eq p) (profiles_width h l) (profiles_width h t)
    (fun _ hi => bandLine_fit p (Nat.le_of_lt_succ hi)),axisByLine]

theorem weight_read (h : OriginalBounds) (p : Row) (r : ReceiptLine) {v : Slot → ℤ}
    (hv : ∀ l, puts (weightRadix r) (firstEra r l) (v l)) :
    inputPrice p r (fromWeights p r v) := by
  intro l t
  have hz : lineData p (priceData p r) (tagLine p r) := by
    rw [lineData,priceData_eq]
  rw [fromWeights,columns_eq p (by cases r <;> decide : 1 < weightRadix r)
    (hv l) (hv t) hz (weights_width h r l) (weights_width h r t)
    (fun j _ => tagLine_fit p r j),priceByLine]

#print axioms trueAxes_pack
#print axioms trueBack_pack
#print axioms axes_read
#print axioms weight_read
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §§14.5–8. A single finite scalar
check per original gate/line after all coefficient transformations. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

def originalValue (p : Row) (r : ReceiptLine) :=
  readPair p r (fromProfiles p trueAxes) (fromWeights p r (trueBack r))

theorem exact_value (h : OriginalBounds) (p : Row) (r : ReceiptLine) :
    originalValue p r = exactCharge p r :=
  readPair_exact h (axes_read h p trueAxes_pack) (weight_read h p r (trueBack_pack r))

theorem actual_values (hD : D ≤ RoughBook.denom) (h : OriginalBounds)
    (hv : ∀ p r, originalValue p r = committed p r) :
    signedBase - upperCuts - GateAuditFailures.Jfail fixed / divisor ≤ tierSigned true :=
  packed_account hD h (fun p => fromProfiles p trueAxes)
    (fun p r => fromWeights p r (trueBack r))
    (fun p => axes_read h p trueAxes_pack) (fun p r => weight_read h p r (trueBack_pack r)) hv

theorem packed_values (hD : D ≤ RoughBook.denom) (h : OriginalBounds)
    (v : Slot → ℤ) (w : ReceiptLine → Slot → ℤ)
    (hv : ∀ l, puts profileRadix (RoughWitness.profile l) (v l))
    (hw : ∀ r l, puts (weightRadix r) (firstEra r l) (w r l))
    (hc : ∀ p r, readPair p r (fromProfiles p v) (fromWeights p r (w r)) = committed p r) :
    signedBase - upperCuts - GateAuditFailures.Jfail fixed / divisor ≤ tierSigned true :=
  packed_account hD h (fun p => fromProfiles p v) (fun p r => fromWeights p r (w r))
    (fun p => axes_read h p hv) (fun p r => weight_read h p r (hw r)) hc

#print axioms exact_value
#print axioms actual_values
#print axioms packed_values
end
end PrimeGap37.Helmert.SmallGram

end
