import Target168ExtISigned
/-! The two original contraction polynomials, one evaluation base per bill.
The only tabulation conditions below are exact low digits of the original
word, erased weights and price convolution. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtI
open RoughCost RoughPack Helmert.SmallGram
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
set_option exponentiation.threshold 100000
set_option pp.maxSteps 350

open ExtL (multiplicity pairs sum_slots_sym total9 total9_eq)
attribute [local irreducible] matrix pairWord eraseWord RoughWitness.weight RoughWitness.profile
  RoughMass.word priceRadix convBits wordTab avgWord

theorem erased_recover {l : Slot} {z : ℤ} (hz : ExtJ.erased l = z)
    {i : ℕ} (hi : i ≤ 1421) :
    center ExtJ.eraseBase i z = eraseWord l (1421-i) := by
  let f : ℕ → ℤ := fun j => eraseWord l (1421-j)
  have h : z ≡ (direct 1422 f).eval (ExtJ.eraseBase:ℤ)
      [ZMOD (ExtJ.eraseBase:ℤ)^1422] := by
    rw [←hz]
    exact (ExtJ.erased_word l).trans (direct_eval f).symm
  have hs (j : ℕ) (hj : j ≤ i) : |(direct 1422 f).coeff j| < half ExtJ.eraseBase := by
    rw [direct_coeff _ (by omega : j ≤ 1422)]
    exact (ExtA.erase_cap l (Nat.sub_le 1421 j)).trans_lt (by decide +kernel)
  exact (read_coeff _ (by decide +kernel)
    (h.of_dvd (pow_dvd_pow _ (by omega : i+1 ≤ 1422))) hs).trans
      (direct_coeff f (by omega : i ≤ 1422))

def fromTab (u : ℤ) (j : ℕ) : ℤ := ((u.toNat >>> (wordBits*j)) % 2^wordBits : ℕ)
def fromConv (v : ℤ) (y : ℕ) : ℤ :=
  if y < 1132 then avgDiv else center priceRadix (position y) v

def matrixCode (u : ℤ) (b : ℕ) (l t : Slot) : ℤ :=
  padded b 1422 11 (fun i => fromTab u i * profAt l i * profAt t i)
def reverseCode (r : Bill) (e : Slot → ℤ) (v : ℤ) (l t : Slot) : ℤ :=
  padded (innerBase r) 1422 11 (fun i => match r with
    | .den => wgtAt l (1421-i) * wgtAt t (1421-i)
    | .num => fromConv v (1421-i) *
      (center ExtJ.eraseBase i (e l) * center ExtJ.eraseBase i (e t)))
def innerMod (r : Bill) : ℤ := (innerBase r:ℤ)^1422
def outerMod : ℤ := (outerBase:ℤ)^1422
def contribution (r : Bill) (u : ℤ) (e : Slot → ℤ) (v : ℤ) (l t : Slot) :=
  let a := matrixCode u (innerBase r)
  (((a l t * a 0 0 + (count r:ℤ) * (a l 0 * a 0 t)) % innerMod r) *
    reverseCode r e v l t) % innerMod r
def oneRow (r : Bill) (u : ℤ) (e : Slot → ℤ) (v : ℤ) (l : Slot) :=
  total9 (fun t => if t ≤ l then (multiplicity (l,t):ℤ) * contribution r u e v l t else 0)
def rowSum (r : Bill) (u : ℤ) (e : Slot → ℤ) (v : ℤ) :=
  total9 (oneRow r u e v) % innerMod r
def outPower (r : Bill) (u : ℤ) :=
  let z := matrixCode u outerBase 0 0
  match r with
  | .den => (pow34 outerMod z * z) % outerMod
  | .num => pow34 outerMod z
def readBill (r : Bill) (u s : ℤ) :=
  center outerBase 1421 ((outPower r u *
    padded outerBase 1422 11 (fun i => center (innerBase r) i s)) % outerMod)

theorem matrixCode_ok {u : ℤ} (hu : (wordTab:ℤ) = u) (b : ℕ) (l t : Slot) :
    matrixCode u b l t ≡ (matrix l t).eval (b:ℤ) [ZMOD (b:ℤ)^1422] := by
  unfold matrixCode
  apply padded_eval (matrix l t) b _ (by decide +kernel : 1422 ≤ 2^11)
  intro i hi
  rw [matrix_coeff l t (Nat.le_of_lt_succ hi),←hu,fromTab,Int.toNat_natCast]
  exact pairWord_eq l t (Nat.le_of_lt_succ hi)

theorem reverseCode_ok (r : Bill) {v : ℤ} {e : Slot → ℤ} (hv : convBits = v)
    (he : ∀ l, ExtJ.erased l = e l) (l t : Slot) :
    reverseCode r e v l t ≡ (back 1421 (weight r l t)).eval (innerBase r:ℤ)
      [ZMOD innerMod r] := by
  unfold reverseCode innerMod
  apply padded_eval _ _ _ (by decide +kernel : 1422 ≤ 2^11)
  intro i hi
  have h := Nat.le_of_lt_succ hi
  rw [back_coeff _ h]
  cases r with
  | den =>
    simp only [weight,qD,wgtAt_eq l (Nat.sub_le 1421 i),wgtAt_eq t (Nat.sub_le 1421 i)]
  | num =>
    have hq : fromConv v (1421-i) = avgWord (1421-i) := by
      rw [←hv]
      exact price_read (Nat.sub_le 1421 i)
    simp only [weight,qN,hq,erased_recover (he l) h,erased_recover (he t) h]

theorem sym_matrix (l t : Slot) : matrix l t = matrix t l := by
  unfold matrix
  refine sum_congr rfl fun j _ => ?_
  have hr : pairWord l t j.val = pairWord t l j.val := by
    unfold pairWord
    ring
  rw [hr]

theorem sym_factor (r : Bill) (l t : Slot) : factor r l t = factor r t l := by
  have h : weight r t l = weight r l t := by
    funext y
    cases r <;> simp only [weight,qD,qN] <;> ring
  unfold factor
  rw [sym_matrix t l,sym_matrix t 0,sym_matrix 0 l,h,mul_comm (matrix 0 t) (matrix l 0)]

private theorem join_eval {m x y u v c b : ℤ} (k : ℕ)
    {X Y U V C : Polynomial ℤ} (hx : x ≡ X.eval b [ZMOD m]) (hy : y ≡ Y.eval b [ZMOD m])
    (hu : u ≡ U.eval b [ZMOD m]) (hv : v ≡ V.eval b [ZMOD m]) (hc : c ≡ C.eval b [ZMOD m]) :
    (((x*y + k*(u*v)) % m)*c) % m ≡
      ((X*Y + k • (U*V)) * C).eval b [ZMOD m] := by
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_smul,
    nsmul_eq_mul,Polynomial.eval_mul]
  exact (Int.mod_modEq _ m).trans (((Int.mod_modEq _ m).trans
    ((hx.mul hy).add ((hu.mul hv).mul_left k))).mul hc)

theorem contribution_ok (r : Bill) {u v : ℤ} {e : Slot → ℤ}
    (hu : (wordTab:ℤ) = u) (hv : convBits = v) (he : ∀ l, ExtJ.erased l = e l) (l t : Slot) :
    contribution r u e v l t ≡ (factor r l t).eval (innerBase r:ℤ) [ZMOD innerMod r] := by
  have h := matrixCode_ok hu (innerBase r)
  unfold contribution factor
  exact join_eval (count r) (h l t) (h 0 0) (h l 0) (h 0 t) (reverseCode_ok r hv he l t)

theorem rowSum_ok (r : Bill) {u v : ℤ} {e : Slot → ℤ}
    (hu : (wordTab:ℤ) = u) (hv : convBits = v) (he : ∀ l, ExtJ.erased l = e l) :
    rowSum r u e v ≡ (coreSum r).eval (innerBase r:ℤ) [ZMOD innerMod r] := by
  have h : total9 (oneRow r u e v) =
      ∑ p ∈ pairs, (multiplicity p:ℤ) * contribution r u e v p.1 p.2 := by
    rw [pairs,sum_filter,Fintype.sum_prod_type,total9_eq]
    simp only [oneRow,total9_eq]
  rw [rowSum,h,coreSum,sum_slots_sym _ (sym_factor r)]
  simp only [Polynomial.eval_finsetSum,nsmul_eq_mul,Polynomial.eval_natCast_mul]
  exact (Int.mod_modEq _ _).trans (Int.ModEq.sum fun p _ =>
    (contribution_ok r hu hv he p.1 p.2).mul_left (multiplicity p))

theorem outPower_ok (r : Bill) {u : ℤ} (hu : (wordTab:ℤ) = u) :
    outPower r u ≡ (matrix 0 0).eval (outerBase:ℤ) ^ degree r [ZMOD outerMod] := by
  have hx := matrixCode_ok hu outerBase 0 0
  have ha := (pow34_correct outerMod (matrixCode u outerBase 0 0)).trans (hx.pow 34)
  cases r with
  | den =>
    rw [degree,pow_succ _ 34]
    exact (Int.mod_modEq _ _).trans (ha.mul hx)
  | num => exact ha

private theorem joint_final {m x y b : ℤ} {X Y : Polynomial ℤ} {d : ℕ}
    (hx : x ≡ (X.eval b)^d [ZMOD m]) (hy : y ≡ Y.eval b [ZMOD m]) :
    (x*y)%m ≡ (X^d*Y).eval b [ZMOD m] := by
  rw [Polynomial.eval_mul, Polynomial.eval_pow]
  exact (Int.mod_modEq _ m).trans (hx.mul hy)

theorem readBill_ok (r : Bill) {u v s : ℤ} {e : Slot → ℤ}
    (hu : (wordTab:ℤ) = u) (hv : convBits = v) (he : ∀ l, ExtJ.erased l = e l)
    (hs : rowSum r u e v = s) : readBill r u s = billValue r := by
  obtain ⟨hb,hi,ho⟩ := base_limits r
  have hd := rowSum_ok r hu hv he
  rw [hs] at hd
  have hz := rebase (n:=1421) (d:=11) (b:=innerBase r) (z:=s) (coreSum r) hb hd
    (fun i h => (core_small r i h).trans_lt hi) outerBase (by decide +kernel)
  let last := (outPower r u * padded outerBase 1422 11
    (fun i => center (innerBase r) i s)) % outerMod
  have hfinal : last ≡ (receiptPoly r).eval (outerBase:ℤ) [ZMOD (outerBase:ℤ)^(1421+1)] := by
    unfold receiptPoly
    exact joint_final (outPower_ok r hu) hz
  exact (read_coeff (z:=last) (n:=1421) (b:=outerBase) (receiptPoly r)
    (by decide +kernel) hfinal (fun i h => (outer_small r i h).trans_lt ho)).trans (receipt_eq r)

#print axioms erased_recover
#print axioms matrixCode_ok
#print axioms reverseCode_ok
#print axioms sym_matrix
#print axioms sym_factor
#print axioms contribution_ok
#print axioms rowSum_ok
#print axioms outPower_ok
#print axioms readBill_ok

end PrimeGap37.ExtI
end
