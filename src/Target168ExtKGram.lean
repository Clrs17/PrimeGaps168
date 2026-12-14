import Target168RoughGramTotals
import Target168ExtBFail
import Target168ExtCAxis

open Finset
open scoped Classical BigOperators
noncomputable section
namespace PrimeGap37.ExtK
open PrimeGap37.Helmert
open PrimeGap37.Helmert.SmallTail hiding scaled profile
open PrimeGap37.Helmert.SmallGram
open PrimeGap37.RoughCost
open RoughWitness (profile weight)
variable {k j : ℕ}

def Urow0 (j : ℕ) : ℕ :=
  if j = 0 then 271475083915594113344010014371495
  else if j = 1 then 187095360559051160397684560309841
  else if j = 2 then 129005345292391656561487157137892
  else if j = 3 then 89014104038587837153811508224250
  else if j = 4 then 61482705231436017070954490876082
  else if j = 5 then 42529106980560405730104906472942
  else if j = 6 then 29480772997534606959998437671896
  else if j = 7 then 23849653977868310133987673869002
  else 23828933797204476795220313510886

def Urow1 (j : ℕ) : ℕ :=
  if j = 0 then 262216290836782061285944825752990
  else if j = 1 then 167765580704505076123832270265399
  else if j = 2 then 107420579590827916339767484125431
  else if j = 3 then 68865875721372645300026052737859
  else if j = 4 then 44233094827704175896561736693657
  else if j = 5 then 28556066614675932324785489799056
  else 23828933797204476795220313510886

def Urow2 (j : ℕ) : ℕ :=
  if j = 0 then 251674926770090836664534584043555
  else if j = 1 then 147285441003135964920843616056656
  else if j = 2 then 86306476570567880706041466193628
  else if j = 3 then 50685704268176709753427952515480
  else if j = 4 then 29928691634501241362792075194207
  else 23828933797204476795220313510886

def U (r : Fin 3) (j : ℕ) : ℕ :=
  match r.val with
  | 0 => Urow0 j
  | 1 => Urow1 j
  | _ => Urow2 j

theorem U_eq_C (r : Fin 3) (j : ℕ) : U r j = ExtC.U r j := by
  fin_cases r <;> rfl

def upper (u : ℕ → ℕ) (j : ℕ) : ℝ := (u j : ℝ) / RoughMass.base

def sigma (u : ℕ → ℕ) (j : ℕ) : ℝ :=
  Real.sqrt ((RoughCost.radix : ℝ) * upper u j / mass j)

def factors (u : ℕ → ℕ) (x : Codes k) : ℝ := ∏ i, sigma u (vector x i)

def rows (u : ℕ → ℕ) : Entries := fun l j => sigma u j * phi l j

def vol (u : ℕ → ℕ) (x : Codes k) : ℝ := ∏ i, upper u (vector x i)

attribute [local irreducible] RoughMass.U RoughMass.word phi theta

theorem sigma_square (u : ℕ → ℕ) (hj : j ≤ 1421) :
    mass j * sigma u j ^ 2 = (RoughCost.radix : ℝ) * upper u j := by
  have h := uniform_mass hj
  have hm : 0 < mass j := (by norm_num : (0 : ℝ) < 1 / 4).trans_le h
  have hp : 0 ≤ upper u j := by unfold upper; positivity
  rw [sigma, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hm.ne']

theorem scale_factor (u : ℕ → ℕ) (x : Codes k) :
    labelValue .original x * factors u x ^ 2 =
      (RoughCost.radix : ℝ) ^ k * vol u x := by
  have hp : (RoughCost.radix : ℝ) ^ k = ∏ _ : Fin k, (RoughCost.radix : ℝ) := by
    rw [prod_const, card_univ, Fintype.card_fin]
  rw [label_original, factors, ← prod_pow, ← prod_mul_distrib, hp, vol, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => sigma_square u (RoughCost.range_of x i)

theorem mark_eq (u : ℕ → ℕ) (l : Slot) (a : Fin k) (x : Codes k) :
    line (rows u) l a (vector x) = factors u x * line phi l a (vector x) := by
  rw [line, line, factors, ← prod_mul_distrib]
  rfl

theorem row_eq (u : ℕ → ℕ) (l : Slot) (x : Codes k) :
    row (rows u) l (vector x) = factors u x * row phi l (vector x) := by
  simp only [row, mark_eq, mul_sum]

theorem row_combined (u : ℕ → ℕ) (α : Entries) (x : Codes k) :
    trialAt (rows u) α (vector x) = factors u x * trialAt phi α (vector x) := by
  rw [trialAt, trialAt, mul_sum]
  exact sum_congr rfl fun l _ => by rw [row_eq, mul_left_comm]

theorem cell_eq (u : ℕ → ℕ) (α : Entries) (x : Codes k) :
    labelValue .original x * trialAt (rows u) α (vector x) ^ 2 =
      (RoughCost.radix : ℝ) ^ k * (vol u x * trialAt phi α (vector x) ^ 2) := by
  rw [row_combined, mul_pow, ← mul_assoc, scale_factor, mul_assoc]

theorem original_only (u : ℕ → ℕ) (α : Entries) (y : ℕ) :
    pricedGram .original (rows u) α k y = contracted none (rows u) α k y 0 := by
  let _ : Unique (Fin (width (mode .original))) := (inferInstance : Unique (Fin 1))
  rw [pricedGram, Fintype.sum_unique, selectGrade, one_mul]
  rfl

def boxSum (u : ℕ → ℕ) (k y : ℕ) (α : Entries) : ℝ :=
  ∑ x : Codes k, if size x = y then vol u x * trialAt phi α (vector x) ^ 2 else 0

theorem same_boxes (u : ℕ → ℕ) (α : Entries) (k : ℕ) {y : ℕ} (hy : y ≤ 1421) :
    (k : ℝ) * contracted none (rows u) α k y 0 =
      (RoughCost.radix : ℝ) ^ k * boxSum u k y α := by
  rw [← original_only, priced_formula _ _ _ _ hy, boxSum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [cell_eq, mul_ite, mul_zero]

open RoughWitness (profile)

def pairWord (u : ℕ → ℕ) (l t : Slot) (j : ℕ) : ℤ :=
  (u j : ℤ) * profile l j * profile t j

def matrix (u : ℕ → ℕ) (l t : Slot) : Polynomial ℤ :=
  ∑ z : Label, Polynomial.monomial z.val (pairWord u l t z.val)

def G (u : ℕ → ℕ) (l t : Slot) : Polynomial ℤ :=
  matrix u l t * matrix u 0 0 ^ 36 +
    36 • (matrix u l 0 * matrix u 0 t * matrix u 0 0 ^ 35)

def pairSum (u : ℕ → ℕ) (y : ℕ) (A : IntegerTable) : ℤ :=
  ∑ l, ∑ t, A l y * A t y * (G u l t).coeff y

def includeZ := Polynomial.mapRingHom (Int.castRingHom ℝ)
attribute [local irreducible] profile

theorem row_scale (u : ℕ → ℕ) (hj : j ≤ 1421) (l t : Slot) :
    mass j * rows u l j * rows u t j = (pairWord u l t j : ℝ) := by
  rw [rows, rows, mul_assoc (mass j), mul_mul_mul_comm (sigma u j) _ (sigma u j)]
  have h : (RoughCost.radix : ℝ) = RoughMass.base * (2 : ℝ) ^ 84 := by
    norm_num [RoughCost.radix, RoughMass.base]
  rw [← sq, ← mul_assoc (mass j), sigma_square u hj, h, upper, pairWord, phi, scaled, scaled]
  push_cast
  have hp := RoughMass.base_pos
  field_simp

theorem mark_matrix (u : ℕ → ℕ) (l t : Slot) :
    P none (rows u) l t = ∑ z : Label, Polynomial.monomial z.val
      (mass z.val * rows u l z.val * rows u t z.val) := by
  rw [P, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  let _ : Unique (Fin (width none)) := (inferInstance : Unique (Fin 1))
  rw [Fintype.sum_unique]
  change Polynomial.monomial (1 * z.val + 0) _ = _
  rw [one_mul, add_zero]
  rfl

theorem matrix_real (u : ℕ → ℕ) (l t : Slot) :
    includeZ (matrix u l t) = P none (rows u) l t := by
  rw [matrix, map_sum, mark_matrix]
  refine sum_congr rfl fun z _ => ?_
  rw [row_scale u (Nat.le_of_lt_succ z.isLt)]
  exact Polynomial.map_monomial (Int.castRingHom ℝ)

attribute [local irreducible] matrix P includeZ

private theorem move_poly (f : Polynomial ℤ →+* Polynomial ℝ)
    (a b c d : Polynomial ℤ) :
    f (a * b ^ 36 + 36 • (c * d * b ^ 35)) =
      f a * f b ^ 36 + 36 • (f c * f d * f b ^ 35) := by
  simp only [map_add, map_mul, map_pow, map_nsmul]

theorem G_real (u : ℕ → ℕ) (l t : Slot) :
    includeZ (G u l t) = SmallGram.G none (rows u) 37 l t := by
  have h := move_poly includeZ (matrix u l t) (matrix u 0 0) (matrix u l 0) (matrix u 0 t)
  rw [matrix_real, matrix_real, matrix_real, matrix_real] at h
  exact h

theorem G_coeff (u : ℕ → ℕ) (y : ℕ) (l t : Slot) :
    ((G u l t).coeff y : ℝ) = (SmallGram.G none (rows u) 37 l t).coeff y := by
  rw [← G_real, includeZ]
  change _ = ((G u l t).map (Int.castRingHom ℝ)).coeff y
  rw [Polynomial.coeff_map]
  rfl

theorem pair_real (u : ℕ → ℕ) (y : ℕ) {A : IntegerTable} {α : Entries} {c : ℝ}
    (he : ∀ l y, (A l y : ℝ) = c * α l y) :
    (pairSum u y A : ℝ) = c ^ 2 * contracted none (rows u) α 37 y 0 := by
  rw [pairSum, Int.cast_sum, contracted, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Int.cast_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Int.cast_mul, Int.cast_mul, he, he, G_coeff, width, one_mul, add_zero]
  ring

theorem word_at_level (u : ℕ → ℕ) {y : ℕ} (hy : y ≤ 1421)
    {A : IntegerTable} {α : Entries} {c : ℝ}
    (he : ∀ l y, (A l y : ℝ) = c * α l y) :
    (37 : ℝ) * (pairSum u y A : ℝ) =
      c ^ 2 * ((RoughCost.radix : ℝ) ^ 37 * boxSum u 37 y α) := by
  have hs := same_boxes u α 37 hy
  norm_num only [Nat.cast_ofNat] at hs
  rw [pair_real u y he, mul_left_comm, hs]

attribute [local irreducible] trialAt RoughWitness.weight

def T (u : ℕ → ℕ) : ℤ := ∑ y ∈ range 1422, pairSum u y RoughWitness.weight

def cellUpper (u : ℕ → ℕ) (x : Codes 37) : ℝ :=
  vol u x * trialAt phi theta (vector x) ^ 2

def gridUpper (u : ℕ → ℕ) : ℝ :=
  (1 / 37) * ∑ x : Codes 37, if size x ≤ 1421 then cellUpper u x else 0

theorem total_boxSum (u : ℕ → ℕ) :
    (∑ y ∈ range 1422, boxSum u 37 y theta) =
      ∑ x : Codes 37, if size x ≤ 1421 then vol u x * trialAt phi theta (vector x) ^ 2 else 0 := by
  simp only [boxSum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]
  simp only [mem_range, show size x < 1422 ↔ size x ≤ 1421 by omega]

theorem T_real (u : ℕ → ℕ) : (T u : ℝ) = (RoughCost.dDiv : ℝ) * gridUpper u := by
  have h (y : ℕ) (hy : y ∈ range 1422) :=
    word_at_level u (Nat.le_of_lt_succ (mem_range.mp hy)) RoughCost.weight_cast
  have hs := sum_congr rfl h
  rw [← mul_sum, ← mul_sum, ← mul_sum, total_boxSum] at hs
  rw [T, Int.cast_sum, RoughCost.dDiv]
  push_cast at hs ⊢
  exact mul_left_cancel₀ (by norm_num : (37 : ℝ) ≠ 0)
    (hs.trans (by unfold gridUpper cellUpper; ring))

theorem T_div (u : ℕ → ℕ) : (T u : ℝ) / (RoughCost.dDiv : ℝ) = gridUpper u := by
  rw [T_real]
  exact mul_div_cancel_left₀ _ (RoughCost.dDiv_pos.ne')

theorem D_le_gridUpper (r : Fin 3) : ExtB.D (ExtC.center r) ≤ gridUpper (U r) := by
  unfold ExtB.D ExtB.cellSum ExtB.cellCost gridUpper
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by norm_num)
  split_ifs
  · have hb := ExtC.batch_le_U r (vector x)
    have hb' : SmallTail.batch (ExtC.center r) (vector x) ≤ vol (U r) x := by
      simpa only [vol, upper, RoughMass.base, U_eq_C, Nat.cast_pow, Nat.cast_ofNat] using hb
    unfold cellUpper
    rw [mul_comm (vol (U r) x) (trialAt phi theta (vector x) ^ 2)]
    exact mul_le_mul_of_nonneg_left hb' (sq_nonneg _)
  · exact le_rfl

theorem D_le_T (r : Fin 3) :
    ExtB.D (ExtC.center r) ≤ (T (U r) : ℝ) / (RoughCost.dDiv : ℝ) :=
  (D_le_gridUpper r).trans_eq (T_div (U r)).symm

theorem D_b0_le :
    ExtB.D ExtB.b0 ≤ (T (U 0) : ℝ) / (RoughCost.dDiv : ℝ) := by
  simpa [ExtC.center, ExtB.b0] using D_le_T 0

theorem D_b1_le :
    ExtB.D ExtB.b1 ≤ (T (U 1) : ℝ) / (RoughCost.dDiv : ℝ) := by
  simpa [ExtC.center, ExtB.b1] using D_le_T 1

theorem D_b2_le :
    ExtB.D ExtB.b2 ≤ (T (U 2) : ℝ) / (RoughCost.dDiv : ℝ) := by
  simpa [ExtC.center, ExtB.b2] using D_le_T 2

#print axioms U_eq_C
#print axioms sigma_square
#print axioms scale_factor
#print axioms mark_eq
#print axioms row_eq
#print axioms row_combined
#print axioms cell_eq
#print axioms original_only
#print axioms same_boxes
#print axioms row_scale
#print axioms mark_matrix
#print axioms matrix_real
#print axioms G_real
#print axioms G_coeff
#print axioms pair_real
#print axioms word_at_level
#print axioms total_boxSum
#print axioms T_real
#print axioms T_div
#print axioms D_le_gridUpper
#print axioms D_le_T
#print axioms D_b0_le
#print axioms D_b1_le
#print axioms D_b2_le

end PrimeGap37.ExtK
end
