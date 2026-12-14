import Target168ExtABounds
import Target168RoughGramTotals

/-! target168_rough_packed.md §3 and target168_rough_integer.md §§4–8.
The original witness tables are read by ExtA. Only U replaces RoughMass.word. -/
set_option Elab.async false
set_option maxRecDepth 760
set_option maxHeartbeats 820000
set_option pp.maxSteps 480
set_option exponentiation.threshold 100000
#check PrimeGap37.ExtA.originalBounds
#check PrimeGap37.RoughCost.dDiv
#check PrimeGap37.RoughPack.back_contraction
#check PrimeGap37.RoughPack.rebase
#check PrimeGap37.RoughPack.read_coeff
#check PrimeGap37.RoughPack.pow34_correct

open Finset
open scoped Classical
noncomputable section

namespace PrimeGap37.ExtL
open Helmert.SmallGram
open Helmert.SmallTail

noncomputable def row0 : ℕ → ℕ
  | 0 => 271475083915594113344010014371495
  | 1 => 187095360559051160397684560309841
  | 2 => 129005345292391656561487157137892
  | 3 => 89014104038587837153811508224250
  | 4 => 61482705231436017070954490876082
  | 5 => 42529106980560405730104906472942
  | 6 => 29480772997534606959998437671896
  | 7 => 23849653977868310133987673869002
  | _ => 23828933797204476795220313510886

noncomputable def row1 : ℕ → ℕ
  | 0 => 262216290836782061285944825752990
  | 1 => 167765580704505076123832270265399
  | 2 => 107420579590827916339767484125431
  | 3 => 68865875721372645300026052737859
  | 4 => 44233094827704175896561736693657
  | 5 => 28556066614675932324785489799056
  | _ => 23828933797204476795220313510886

noncomputable def row2 : ℕ → ℕ
  | 0 => 251674926770090836664534584043555
  | 1 => 147285441003135964920843616056656
  | 2 => 86306476570567880706041466193628
  | 3 => 50685704268176709753427952515480
  | 4 => 29928691634501241362792075194207
  | _ => 23828933797204476795220313510886

noncomputable def U (r : Fin 3) (j : ℕ) : ℕ :=
  match r with
  | 0 => row0 j
  | 1 => row1 j
  | _ => row2 j

run_cmd do IO.FS.writeFile "logs/model.stage" "U_range"
theorem U_range (r : Fin 3) (j : ℕ) : 0 < U r j ∧ U r j ≤ 2^108 := by
  fin_cases r
  · change 0 < row0 j ∧ row0 j ≤ 2^108
    unfold row0
    split <;> decide +kernel
  · change 0 < row1 j ∧ row1 j ≤ 2^108
    unfold row1
    split <;> decide +kernel
  · change 0 < row2 j ∧ row2 j ≤ 2^108
    unfold row2
    split <;> decide +kernel

run_cmd do IO.FS.writeFile "logs/model.stage" "U_pos"
theorem U_pos (r : Fin 3) (j : ℕ) : 0 < U r j := (U_range r j).1
run_cmd do IO.FS.writeFile "logs/model.stage" "U_le"
theorem U_le (r : Fin 3) (j : ℕ) : U r j ≤ 2^108 := (U_range r j).2

attribute [local irreducible] RoughWitness.profile RoughWitness.weight ExtA.profileCode ExtA.weightCode

noncomputable def pairWord (r : Fin 3) (l t : Slot) (j : ℕ) : ℤ :=
  (U r j : ℤ) * RoughWitness.profile l j * RoughWitness.profile t j

noncomputable def codeProfile (l : Slot) (j : ℕ) : ℤ :=
  RoughCost.readPacked 42 ExtA.profileCode (1422*l.val + j)

noncomputable def codeWeight (l : Slot) (j : ℕ) : ℤ :=
  RoughCost.readPacked 50 ExtA.weightCode (9*j + l.val)

run_cmd do IO.FS.writeFile "logs/model.stage" "codeProfile_eq"
theorem codeProfile_eq (l : Slot) {j : ℕ} (hj : j ≤ 1421) :
    codeProfile l j = RoughWitness.profile l j := (ExtA.read_profiles l hj).symm

run_cmd do IO.FS.writeFile "logs/model.stage" "codeWeight_eq"
theorem codeWeight_eq (l : Slot) {j : ℕ} (hj : j ≤ 1421) :
    codeWeight l j = RoughWitness.weight l j := (ExtA.read_weights l hj).symm

noncomputable def codePairWord (r : Fin 3) (l t : Slot) (j : ℕ) : ℤ :=
  (U r j : ℤ) * codeProfile l j * codeProfile t j

run_cmd do IO.FS.writeFile "logs/model.stage" "codePairWord_eq"
theorem codePairWord_eq (r : Fin 3) (l t : Slot) {j : ℕ} (hj : j ≤ 1421) :
    codePairWord r l t j = pairWord r l t j := by
  rw [codePairWord, pairWord, codeProfile_eq l hj, codeProfile_eq t hj]

noncomputable def matrix (r : Fin 3) (l t : Slot) : Polynomial ℤ :=
  ∑ z : Label, Polynomial.monomial z.val (pairWord r l t z.val)

run_cmd do IO.FS.writeFile "logs/model.stage" "matrix_coeff"
theorem matrix_coeff (r : Fin 3) (l t : Slot) {j : ℕ} (hj : j < 1422) :
    (matrix r l t).coeff j = pairWord r l t j := by
  rw [matrix, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (⟨j,hj⟩ : Label)]
  · rw [Polynomial.coeff_monomial, ite_eq_left rfl]
  · intro z _ h
    rw [Polynomial.coeff_monomial, ite_eq_right]
    exact fun he => h (Fin.ext he)
  · simp

noncomputable def G (r : Fin 3) (l t : Slot) : Polynomial ℤ :=
  matrix r l t * matrix r 0 0 ^ 36 +
    36 • (matrix r l 0 * matrix r 0 t * matrix r 0 0 ^ 35)

noncomputable def T (r : Fin 3) : ℤ :=
  ∑ y ∈ range 1422, ∑ l, ∑ t,
    RoughWitness.weight l y * RoughWitness.weight t y * (G r l t).coeff y

#print axioms U_range
#print axioms U_pos
#print axioms U_le
#print axioms codeProfile_eq
#print axioms codeWeight_eq
#print axioms codePairWord_eq
#print axioms matrix_coeff
end PrimeGap37.ExtL
end

open Finset
open scoped Classical
noncomputable section

namespace PrimeGap37.ExtL
open Helmert.SmallGram
open Helmert.SmallTail
open RoughPack

noncomputable def low : ℕ := 2^576
noncomputable def high : ℕ := 2^8192
noncomputable def lowMod : ℤ := (low:ℤ)^1422
noncomputable def highMod : ℤ := (high:ℤ)^1422

noncomputable def axisLow (r : Fin 3) (l t : Slot) : ℤ :=
  padded low 1422 11 (codePairWord r l t)

noncomputable def axisHigh00 (r : Fin 3) : ℤ :=
  padded high 1422 11 (codePairWord r 0 0)

noncomputable def backWeight (l t : Slot) (y : ℕ) : ℤ :=
  RoughWitness.weight l y * RoughWitness.weight t y

noncomputable def codeBackWeight (l t : Slot) (i : ℕ) : ℤ :=
  codeWeight l (1421-i) * codeWeight t (1421-i)

noncomputable def axisQ (l t : Slot) : ℤ :=
  padded low 1422 11 (codeBackWeight l t)

noncomputable def pairInnerWord (r : Fin 3) (l t : Slot) : ℤ :=
  (((axisLow r l t * axisLow r 0 0 +
      36 * (axisLow r l 0 * axisLow r 0 t)) % lowMod) * axisQ l t) % lowMod

noncomputable def pairInnerPoly (r : Fin 3) (l t : Slot) : Polynomial ℤ :=
  (matrix r l t * matrix r 0 0 + 36 • (matrix r l 0 * matrix r 0 t)) *
    back 1421 (backWeight l t)

noncomputable def pairs : Finset (Slot × Slot) := univ.filter (fun p => p.2 ≤ p.1)
noncomputable def multiplicity (p : Slot × Slot) : ℕ := if p.1 = p.2 then 1 else 2

noncomputable def innerWord (r : Fin 3) : ℤ :=
  (∑ p ∈ pairs, (multiplicity p : ℤ) * pairInnerWord r p.1 p.2) % lowMod

noncomputable def innerPolySym (r : Fin 3) : Polynomial ℤ :=
  ∑ p ∈ pairs, multiplicity p • pairInnerPoly r p.1 p.2

noncomputable def innerPolyFull (r : Fin 3) : Polynomial ℤ :=
  ∑ l, ∑ t, pairInnerPoly r l t

noncomputable def rebasedWord (r : Fin 3) : ℤ :=
  padded high 1422 11 (fun i => center low i (innerWord r))

noncomputable def power35 (r : Fin 3) : ℤ :=
  (pow34 highMod (axisHigh00 r) * axisHigh00 r) % highMod

noncomputable def finalWord (r : Fin 3) : ℤ :=
  (power35 r * rebasedWord r) % highMod

noncomputable def finalPoly (r : Fin 3) : Polynomial ℤ :=
  matrix r 0 0 ^ 35 * innerPolyFull r

run_cmd do IO.FS.writeFile "logs/model.stage" "modEq_sum"
theorem modEq_sum {m : ℤ} {ι : Type} {s : Finset ι} {f g : ι → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add
      (ih fun i hi => h i (mem_insert_of_mem hi))

run_cmd do IO.FS.writeFile "logs/model.stage" "sum_slots_sym"
theorem sum_slots_sym (f : Slot → Slot → Polynomial ℤ)
    (hf : ∀ l t, f l t = f t l) :
    (∑ l, ∑ t, f l t) = ∑ p ∈ pairs, multiplicity p • f p.1 p.2 := by
  classical
  let b : Slot → Slot → Polynomial ℤ := fun l t => if t ≤ l then multiplicity (l,t) • f l t else 0
  have splitpair (l t : Slot) :
      b l t = (if t ≤ l then f l t else 0) + (if t < l then f t l else 0) := by
    rcases lt_trichotomy l t with h|h|h
    · simp [b, not_le.mpr h, not_lt.mpr h.le]
    · subst t
      simp [b, multiplicity]
    · simp [b, multiplicity, h.le, h, h.ne', hf t l, two_smul]
  rw [pairs, Finset.sum_filter, Fintype.sum_prod_type]
  change _ = ∑ l, ∑ t, b l t
  simp_rw [splitpair]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun l t => if t < l then f t l else 0)]
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : t ≤ l
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

attribute [local irreducible] RoughWitness.profile RoughWitness.weight matrix ExtA.profileCode ExtA.weightCode

run_cmd do IO.FS.writeFile "logs/model.stage" "pairWord_sym"
theorem pairWord_sym (r : Fin 3) (l t : Slot) (j : ℕ) :
    pairWord r l t j = pairWord r t l j := by
  rw [pairWord, pairWord]
  ring

run_cmd do IO.FS.writeFile "logs/model.stage" "matrix_sym"
theorem matrix_sym (r : Fin 3) (l t : Slot) : matrix r l t = matrix r t l := by
  unfold matrix
  exact sum_congr rfl fun z _ => by rw [pairWord_sym]

run_cmd do IO.FS.writeFile "logs/model.stage" "pairInnerPoly_sym"
theorem pairInnerPoly_sym (r : Fin 3) (l t : Slot) :
    pairInnerPoly r l t = pairInnerPoly r t l := by
  have hm := matrix_sym r t l
  have hm0 := matrix_sym r t 0
  have h0m := matrix_sym r 0 l
  have hb : back 1421 (backWeight t l) = back 1421 (backWeight l t) := by
    congr 1
    funext y
    rw [backWeight, backWeight]
    ring
  unfold pairInnerPoly
  rw [hm, hm0, h0m, hb, mul_comm (matrix r 0 t) (matrix r l 0)]

run_cmd do IO.FS.writeFile "logs/model.stage" "innerPolySym_eq"
theorem innerPolySym_eq (r : Fin 3) : innerPolyFull r = innerPolySym r := by
  unfold innerPolyFull innerPolySym
  simpa only using sum_slots_sym (pairInnerPoly r) (pairInnerPoly_sym r)

run_cmd do IO.FS.writeFile "logs/model.stage" "axisLow_eval"
theorem axisLow_eval (r : Fin 3) (l t : Slot) :
    axisLow r l t ≡ (matrix r l t).eval (low:ℤ) [ZMOD lowMod] := by
  apply padded_eval (matrix r l t) low (codePairWord r l t) (by decide +kernel)
  intro i hi
  rw [matrix_coeff r l t hi, codePairWord_eq r l t (Nat.le_of_lt_succ hi)]

run_cmd do IO.FS.writeFile "logs/model.stage" "axisHigh00_eval"
theorem axisHigh00_eval (r : Fin 3) :
    axisHigh00 r ≡ (matrix r 0 0).eval (high:ℤ) [ZMOD highMod] := by
  apply padded_eval (matrix r 0 0) high (codePairWord r 0 0) (by decide +kernel)
  intro i hi
  rw [matrix_coeff r 0 0 hi, codePairWord_eq r 0 0 (Nat.le_of_lt_succ hi)]

run_cmd do IO.FS.writeFile "logs/model.stage" "axisQ_eval"
theorem axisQ_eval (l t : Slot) :
    axisQ l t ≡ (back 1421 (backWeight l t)).eval (low:ℤ) [ZMOD lowMod] := by
  apply padded_eval (back 1421 (backWeight l t)) low (codeBackWeight l t) (by decide +kernel)
  intro i hi
  rw [back_coeff _ (Nat.le_of_lt_succ hi)]
  unfold codeBackWeight backWeight
  rw [codeWeight_eq l (Nat.sub_le 1421 i), codeWeight_eq t (Nat.sub_le 1421 i)]

private theorem packedPairEval {m x y u v c : ℤ} {b : ℤ}
    {X Y U V C : Polynomial ℤ} (hx : x ≡ X.eval b [ZMOD m]) (hy : y ≡ Y.eval b [ZMOD m])
    (hu : u ≡ U.eval b [ZMOD m]) (hv : v ≡ V.eval b [ZMOD m]) (hc : c ≡ C.eval b [ZMOD m]) :
    (((x*y + 36*(u*v)) % m)*c) % m ≡
      ((X*Y + 36 • (U*V)) * C).eval b [ZMOD m] := by
  rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_smul,
    nsmul_eq_mul, Nat.cast_ofNat, Polynomial.eval_mul]
  exact (Int.mod_modEq _ m).trans (((Int.mod_modEq _ m).trans
    ((hx.mul hy).add ((hu.mul hv).mul_left 36))).mul hc)

run_cmd do IO.FS.writeFile "logs/model.stage" "pairInnerWord_eval"
theorem pairInnerWord_eval (r : Fin 3) (l t : Slot) :
    pairInnerWord r l t ≡ (pairInnerPoly r l t).eval (low:ℤ) [ZMOD lowMod] := by
  unfold pairInnerWord pairInnerPoly
  exact packedPairEval (axisLow_eval r l t) (axisLow_eval r 0 0) (axisLow_eval r l 0)
    (axisLow_eval r 0 t) (axisQ_eval l t)

run_cmd do IO.FS.writeFile "logs/model.stage" "innerWord_eval"
theorem innerWord_eval (r : Fin 3) :
    innerWord r ≡ (innerPolyFull r).eval (low:ℤ) [ZMOD lowMod] := by
  have h : (∑ p ∈ pairs, (multiplicity p : ℤ) * pairInnerWord r p.1 p.2) ≡
      ∑ p ∈ pairs, (multiplicity p : ℤ) * (pairInnerPoly r p.1 p.2).eval (low:ℤ)
      [ZMOD lowMod] :=
    modEq_sum fun p _ => (pairInnerWord_eval r p.1 p.2).mul_left (multiplicity p)
  have hs := (Int.mod_modEq _ lowMod).trans h
  rw [innerPolySym_eq]
  unfold innerWord innerPolySym
  simp only [Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_natCast_mul]
  exact hs

run_cmd do IO.FS.writeFile "logs/model.stage" "power35_eval"
theorem power35_eval (r : Fin 3) :
    power35 r ≡ (matrix r 0 0).eval (high:ℤ) ^ 35 [ZMOD highMod] := by
  have he := axisHigh00_eval r
  have h := ((pow34_correct highMod (axisHigh00 r)).trans (he.pow 34)).mul he
  have hm := (Int.mod_modEq _ highMod).trans h
  rw [power35, pow_succ _ 34]
  exact hm

run_cmd do IO.FS.writeFile "logs/model.stage" "finalPoly_coeff"
private theorem factorG (a b c d : Polynomial ℤ) :
    b^35 * (a*b + 36 • (c*d)) = a*b^36 + 36 • (c*d*b^35) := by
  simp only [nsmul_eq_mul]
  ring

theorem finalPoly_coeff (r : Fin 3) : (finalPoly r).coeff 1421 = T r := by
  have h (l t : Slot) :
      (matrix r 0 0 ^ 35 * pairInnerPoly r l t).coeff 1421 =
        ∑ y ∈ range 1422,
          RoughWitness.weight l y * RoughWitness.weight t y * (G r l t).coeff y := by
    unfold pairInnerPoly
    refine Eq.trans ?_ (back_contraction (G r l t) 1421 (backWeight l t))
    have hp : matrix r 0 0 ^ 35 *
        (matrix r l t * matrix r 0 0 + 36 • (matrix r l 0 * matrix r 0 t)) = G r l t := by
      unfold G
      exact factorG (matrix r l t) (matrix r 0 0) (matrix r l 0) (matrix r 0 t)
    rw [← mul_assoc, hp]
  unfold finalPoly innerPolyFull
  simp only [mul_sum, Polynomial.finsetSum_coeff]
  simp_rw [h]
  calc
    (∑ l, ∑ t, ∑ y ∈ range 1422,
        RoughWitness.weight l y * RoughWitness.weight t y * (G r l t).coeff y) =
      ∑ l, ∑ y ∈ range 1422, ∑ t,
        RoughWitness.weight l y * RoughWitness.weight t y * (G r l t).coeff y := by
        apply sum_congr rfl
        intro l _
        rw [sum_comm]
    _ = T r := by rw [sum_comm, T]

#print axioms modEq_sum
#print axioms sum_slots_sym
#print axioms pairWord_sym
#print axioms matrix_sym
#print axioms pairInnerPoly_sym
#print axioms innerPolySym_eq
#print axioms axisLow_eval
#print axioms axisHigh00_eval
#print axioms axisQ_eval
#print axioms pairInnerWord_eval
#print axioms innerWord_eval
#print axioms power35_eval
#print axioms finalPoly_coeff
end PrimeGap37.ExtL
end

open Finset
open scoped Classical
noncomputable section

namespace PrimeGap37.ExtL
open Helmert.SmallGram
open Helmert.SmallTail
open RoughPack

noncomputable def axisCap : ℤ := 2^190
noncomputable def qCap : ℤ := 2^98
noncomputable def pairCap : ℤ := 1422 * (37 * (1422 * axisCap^2) * qCap)
noncomputable def innerCap : ℤ := 9 * (9 * pairCap)
noncomputable def outerCap : ℤ := 1422 * (((1422 * axisCap)^35) * innerCap)

attribute [local irreducible] RoughWitness.profile RoughWitness.weight matrix pairWord innerWord

run_cmd do IO.FS.writeFile "logs/model.stage" "matrix_small"
theorem matrix_small (hA : OriginalBounds) (r : Fin 3) (l t : Slot) :
    Small (matrix r l t) 1421 axisCap := by
  intro i hi
  rw [matrix_coeff r l t (show i < 1422 by omega)]
  have hu : |(U r i : ℤ)| ≤ 2^108 := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast U_le r i
  have hp := hA.profile_ok l i hi
  have hq := hA.profile_ok t i hi
  rw [pairWord, abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul hu hp (abs_nonneg _) (by norm_num))
    hq (abs_nonneg _) (by positivity)).trans_eq (by decide)

run_cmd do IO.FS.writeFile "logs/model.stage" "backWeight_small"
theorem backWeight_small (hA : OriginalBounds) (l t : Slot) :
    Small (back 1421 (backWeight l t)) 1421 qCap := by
  apply back_small
  intro i hi
  rw [backWeight, abs_mul]
  exact (mul_le_mul (hA.weight_ok l i hi) (hA.weight_ok t i hi)
    (abs_nonneg _) (by norm_num)).trans_eq (by decide)

run_cmd do IO.FS.writeFile "logs/model.stage" "pairInnerPoly_small"
theorem pairInnerPoly_small (hA : OriginalBounds) (r : Fin 3) (l t : Slot) :
    Small (pairInnerPoly r l t) 1421 pairCap := by
  unfold pairInnerPoly
  have hfirst := (matrix_small hA r l t).mul (matrix_small hA r 0 0)
  have hsecond := ((matrix_small hA r l 0).mul (matrix_small hA r 0 t)).times 36
  have h := (hfirst.add hsecond).mul (backWeight_small hA l t)
  exact h.weaken (by decide +kernel)

run_cmd do IO.FS.writeFile "logs/model.stage" "innerPolyFull_small"
theorem innerPolyFull_small (hA : OriginalBounds) (r : Fin 3) :
    Small (innerPolyFull r) 1421 innerCap := by
  have ht (l : Slot) : Small (∑ t, pairInnerPoly r l t) 1421 (9 * pairCap) := by
    exact (Small.sum (s:=univ) (f:=pairInnerPoly r l)
      (fun t _ => pairInnerPoly_small hA r l t)).weaken (by simp)
  exact (Small.sum (s:=univ) (f:=fun l => ∑ t, pairInnerPoly r l t)
    (fun l _ => ht l)).weaken (by simp [innerCap])

run_cmd do IO.FS.writeFile "logs/model.stage" "innerPolySym_small"
theorem innerPolySym_small (hA : OriginalBounds) (r : Fin 3) :
    Small (innerPolySym r) 1421 innerCap := by
  rw [← innerPolySym_eq]
  exact innerPolyFull_small hA r

run_cmd do IO.FS.writeFile "logs/model.stage" "inner_width"
theorem inner_width : innerCap < ((low/2:ℕ):ℤ) := by
  decide +kernel

run_cmd do IO.FS.writeFile "logs/model.stage" "outer_width"
theorem outer_width : outerCap < ((high/2:ℕ):ℤ) := by
  decide +kernel

run_cmd do IO.FS.writeFile "logs/model.stage" "finalPoly_small"
theorem finalPoly_small (hA : OriginalBounds) (r : Fin 3) :
    Small (finalPoly r) 1421 outerCap := by
  unfold finalPoly
  have h := ((matrix_small hA r 0 0).pow 35).mul (innerPolyFull_small hA r)
  exact h.weaken (by decide +kernel)

run_cmd do IO.FS.writeFile "logs/model.stage" "rebasedWord_eval"
theorem rebasedWord_eval (hA : OriginalBounds) (r : Fin 3) :
    rebasedWord r ≡ (innerPolyFull r).eval (high:ℤ) [ZMOD highMod] := by
  unfold rebasedWord highMod
  exact rebase (n:=1421) (d:=11) (b:=low) (z:=innerWord r) (innerPolyFull r) (by decide +kernel) (innerWord_eval r)
    (fun i hi => ((innerPolyFull_small hA r) i hi).trans_lt inner_width)
    high (by decide +kernel)

private theorem packedFinalEval {m x y b : ℤ} {X Y : Polynomial ℤ}
    (hx : x ≡ (X.eval b)^35 [ZMOD m]) (hy : y ≡ Y.eval b [ZMOD m]) :
    (x*y)%m ≡ (X^35*Y).eval b [ZMOD m] := by
  rw [Polynomial.eval_mul, Polynomial.eval_pow]
  exact (Int.mod_modEq _ m).trans (hx.mul hy)

run_cmd do IO.FS.writeFile "logs/model.stage" "finalWord_eval"
theorem finalWord_eval (hA : OriginalBounds) (r : Fin 3) :
    finalWord r ≡ (finalPoly r).eval (high:ℤ) [ZMOD highMod] := by
  unfold finalWord finalPoly
  exact packedFinalEval (power35_eval r) (rebasedWord_eval hA r)

run_cmd do IO.FS.writeFile "logs/model.stage" "read_T"
theorem read_T (hA : OriginalBounds) (r : Fin 3) :
    center high 1421 (finalWord r) = T r := by
  rw [← finalPoly_coeff r]
  apply read_coeff (z:=finalWord r) (n:=1421) (b:=high) (finalPoly r) (by decide +kernel) (finalWord_eval hA r)
  intro i hi
  exact ((finalPoly_small hA r) i hi).trans_lt outer_width

#print axioms matrix_small
#print axioms backWeight_small
#print axioms pairInnerPoly_small
#print axioms innerPolyFull_small
#print axioms innerPolySym_small
#print axioms inner_width
#print axioms outer_width
#print axioms finalPoly_small
#print axioms rebasedWord_eval
#print axioms finalWord_eval
#print axioms read_T
end PrimeGap37.ExtL
end
