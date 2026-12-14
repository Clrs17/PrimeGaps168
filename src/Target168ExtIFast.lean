import Target168ExtIJoin
import Target168ExtJFields
/-! §9. Read the two long signed words by shifts after a single offset.
The small-base coefficients are the actual erased pair and the original
signed 40-subcell price. -/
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

open Helmert.DigitSplit (prepare prepare_eq fits)
attribute [local irreducible] eraseWord RoughMass.word matrix wordTab
  avgWord convPoly convBits

def atShift (w n : ℕ) (z : ℤ) (i : ℕ) :=
  readPacked w (prepare (2^w) n z).toNat i

theorem read_prepared (P : Polynomial ℤ) {w n : ℕ} (hw : 0 < w) {z : ℤ}
    (hz : z ≡ P.eval ((2^w:ℕ):ℤ) [ZMOD ((2^w:ℕ):ℤ)^n])
    (hf : ∀ i < n, |P.coeff i| < half (2^w)) {i : ℕ} (hi : i < n) :
    atShift w n z i = P.coeff i := by
  let f := fun j => (P.coeff j + half (2^w)).toNat
  have e (j : ℕ) (hj : j < n) : (f j:ℤ) = P.coeff j + half (2^w) :=
    Int.toNat_of_nonneg (fits (hf j hj)).1
  have hl (j : ℕ) (hj : j < n) : f j < 2^w := by
    have h := (fits (hf j hj)).2
    rw [←e j hj] at h
    exact_mod_cast h
  have he : (prepare (2^w) n z).toNat = ∑ k ∈ range n, f k * 2^(w*k) := by
    have hx : prepare (2^w) n z = ((∑ k ∈ range n, f k * 2^(w*k) : ℕ):ℤ) := by
      rw [prepare_eq P (Nat.one_lt_two_pow hw.ne') hz hf,Nat.cast_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [Nat.cast_mul,e k (mem_range.mp hk),pow_mul]
      simp only [Nat.cast_pow,Nat.cast_ofNat]
    exact (congrArg Int.toNat hx).trans (Int.toNat_natCast _)
  have hh : half (2^w) = (2:ℤ)^(w-1) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    rw [ha,half,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    simp
  rw [atShift,readPacked,he,Nat.shiftRight_eq_div_pow,digit_read _ _ _ _ hl hi,e i hi,hh,
    add_sub_cancel_right]

theorem erase_shift (l : Slot) {z : ℤ} (he : ExtJ.erased l = z)
    {i : ℕ} (hi : i < 1422) : atShift 216 1422 z i = eraseWord l (1421-i) := by
  let f := fun j => eraseWord l (1421-j)
  have hr : z ≡ (direct 1422 f).eval ((2^216:ℕ):ℤ) [ZMOD ((2^216:ℕ):ℤ)^1422] := by
    rw [←he]
    exact (ExtJ.erased_word l).trans (direct_eval f).symm
  have h (j : ℕ) (hj : j < 1422) : |(direct 1422 f).coeff j| < half (2^216) := by
    rw [direct_coeff _ hj.le]
    exact (ExtA.erase_cap l (Nat.sub_le 1421 j)).trans_lt (by decide +kernel)
  exact (read_prepared _ (by decide : 0 < 216) hr h hi).trans (direct_coeff f hi.le)

def fastPrice (v : ℤ) (y : ℕ) : ℤ :=
  if y < 1132 then avgDiv else atShift 336 6501 v (position y)

theorem fastPrice_eq {v : ℤ} (hv : convBits = v) {y : ℕ} (hy : y ≤ 1421) :
    fastPrice v y = avgWord y := by
  rw [fastPrice]
  split
  · exact (flat_avg (by assumption)).symm
  · have hl : 1132 ≤ y := by omega
    have he : position y < 6501 := by unfold position; omega
    have hc := conv_encoded
    rw [hv,priceRadix] at hc
    have hb : ∀ j < 6501, |convPoly.coeff j| < half (2^336) := by
      intro j hj
      rw [← show priceRadix = 2^336 from rfl]
      exact price_small (Nat.le_of_lt_succ hj)
    exact (read_prepared _ (by decide : 0 < 336) hc hb he).trans (price_coeff hl hy)

def fastBack (e : Slot → ℤ) (v : ℤ) (l t : Slot) : ℤ :=
  padded (innerBase .num) 1422 11 (fun i =>
    fastPrice v (1421-i) * (atShift 216 1422 (e l) i * atShift 216 1422 (e t) i))

theorem fastBack_eq {v : ℤ} {e : Slot → ℤ} (hv : convBits = v)
    (he : ∀ l, ExtJ.erased l = e l) (l t : Slot) :
    fastBack e v l t = reverseCode .num e v l t := by
  rw [fastBack,reverseCode,padded_eq _ _ (by decide : 1422 ≤ 2^11),
    padded_eq _ _ (by decide : 1422 ≤ 2^11)]
  refine sum_congr rfl fun i hi => ?_
  have hk := mem_range.mp hi
  have h := Nat.le_of_lt_succ hk
  have hq : fromConv v (1421-i) = avgWord (1421-i) := by
    rw [←hv]
    exact price_read (Nat.sub_le 1421 i)
  simp only [fastPrice_eq hv (Nat.sub_le 1421 i),erase_shift l (he l) hk,
    erase_shift t (he t) hk,hq,erased_recover (he l) h,erased_recover (he t) h]

def fastPiece (u : ℤ) (e : Slot → ℤ) (v : ℤ) (l t : Slot) :=
  let a := matrixCode u (innerBase .num)
  (((a l t * a 0 0 + (count .num:ℤ)*(a l 0 * a 0 t)) % innerMod .num) *
    fastBack e v l t) % innerMod .num

def fastRow (u : ℤ) (e : Slot → ℤ) (v : ℤ) (l : Slot) :=
  ExtL.total9 (fun t => if t ≤ l then (ExtL.multiplicity (l,t):ℤ)*fastPiece u e v l t else 0)

theorem fastPiece_eq {u v : ℤ} {e : Slot → ℤ} (hv : convBits = v)
    (he : ∀ l, ExtJ.erased l = e l) (l t : Slot) :
    contribution .num u e v l t = fastPiece u e v l t := by
  unfold contribution fastPiece
  rw [fastBack_eq hv he]

theorem fastRow_eq {u v : ℤ} {e : Slot → ℤ} (hv : convBits = v)
    (he : ∀ l, ExtJ.erased l = e l) (l : Slot) :
    oneRow .num u e v l = fastRow u e v l := by
  unfold oneRow fastRow
  simp only [fastPiece_eq hv he]

#print axioms read_prepared
#print axioms erase_shift
#print axioms fastPrice_eq
#print axioms fastBack_eq
#print axioms fastPiece_eq
#print axioms fastRow_eq

end PrimeGap37.ExtI
end
