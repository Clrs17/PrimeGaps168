import Target168RoughPriceReceipt
import Target168ExtAReadback
import Target168RoughPack
import Target168RoughBlock
import Target168RoughCoeff
import Target168RoughReverse

/-! Package I, data layer. target168_rough_integer.md §§2,4,8.

    The three frozen integer tables are read through the verified decoding
    of package A (`ExtA.read_profiles`, `ExtA.read_weights`) and through a
    packed table for `RoughMass.word`, so that every later evaluation is a
    shift and a residue on one literal.  The table is *defined* from the
    original `word`; its digit readout is proved here, nothing is assumed
    about a generated number. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtI
open PrimeGap37.RoughCost
open PrimeGap37.RoughPack

/-! ### Digit readout of a packed table of unsigned words -/

theorem sum_pow_lt (f : ℕ → ℕ) (w : ℕ) :
    ∀ n, (∀ i < n, f i < 2^w) → (∑ i ∈ range n, f i * 2^(w*i)) < 2^(w*n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hf
    rw [sum_range_succ]
    have h1 : (∑ i ∈ range n, f i * 2^(w*i)) < 2^(w*n) :=
      ih fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have h2 : f n * 2^(w*n) ≤ (2^w - 1) * 2^(w*n) :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hf n (Nat.lt_succ_self n)))
    have h3 : 2^(w*n) + (2^w - 1) * 2^(w*n) = 2^(w*n) * 2^w := by
      have h4 : 1 + (2^w - 1) = 2^w := Nat.add_sub_of_le Nat.one_le_two_pow
      calc 2^(w*n) + (2^w - 1) * 2^(w*n)
          = (1 + (2^w - 1)) * 2^(w*n) := by ring
        _ = 2^w * 2^(w*n) := by rw [h4]
        _ = 2^(w*n) * 2^w := by ring
    have h5 : 2^(w*n) * 2^w = 2^(w*(n+1)) := by
      rw [← pow_add, ← Nat.mul_succ]
    calc (∑ i ∈ range n, f i * 2^(w*i)) + f n * 2^(w*n)
        < 2^(w*n) + (2^w - 1) * 2^(w*n) := add_lt_add_of_lt_of_le h1 h2
      _ = 2^(w*(n+1)) := by rw [h3, h5]

theorem digit_read (f : ℕ → ℕ) (w n j : ℕ) (hf : ∀ i < n, f i < 2^w) (hj : j < n) :
    ((∑ i ∈ range n, f i * 2^(w*i)) / 2^(w*j)) % 2^w = f j := by
  have hsplit : (∑ i ∈ range n, f i * 2^(w*i)) =
      (∑ i ∈ range j, f i * 2^(w*i)) +
        2^(w*j) * (∑ i ∈ range (n-j), f (j+i) * 2^(w*i)) := by
    have h := sum_range_add (fun i => f i * 2^(w*i)) j (n-j)
    rw [Nat.add_sub_of_le hj.le] at h
    rw [h]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : w*(j+i) = w*j + w*i := by ring
    rw [he, pow_add]
    ring
  rw [hsplit]
  have hL : (∑ i ∈ range j, f i * 2^(w*i)) < 2^(w*j) :=
    sum_pow_lt f w j fun i hi => hf i (hi.trans hj)
  have hdiv : ((∑ i ∈ range j, f i * 2^(w*i)) +
        2^(w*j) * (∑ i ∈ range (n-j), f (j+i) * 2^(w*i))) / 2^(w*j) =
      ∑ i ∈ range (n-j), f (j+i) * 2^(w*i) := by
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num : (0:ℕ) < 2)),
      Nat.div_eq_of_lt hL, zero_add]
  rw [hdiv]
  obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n-j-1, by omega⟩
  rw [hm, sum_range_succ']
  have hR : (∑ i ∈ range m, f (j+(i+1)) * 2^(w*(i+1))) =
      2^w * ∑ i ∈ range m, f (j+(i+1)) * 2^(w*i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : w*(i+1) = w*i + w := by ring
    rw [he, pow_add]
    ring
  have hz : f (j+0) * 2^(w*0) = f j := by
    rw [Nat.add_zero, Nat.mul_zero, pow_zero, mul_one]
  rw [hR, hz]
  calc (2^w * (∑ i ∈ range m, f (j+(i+1)) * 2^(w*i)) + f j) % 2^w
      = (f j + 2^w * (∑ i ∈ range m, f (j+(i+1)) * 2^(w*i))) % 2^w := by rw [Nat.add_comm]
    _ = f j % 2^w := Nat.add_mul_mod_self_left _ _ _
    _ = f j := Nat.mod_eq_of_lt (hf j hj)

/-! ### The packed table of `RoughMass.word` -/

/-- One more bit than `RoughMass.base`, because `word 748 = 2^108` exactly. -/
def wordBits : ℕ := 109

noncomputable def wordTab : ℕ := ∑ j ∈ range 1422, RoughMass.word j * 2^(wordBits*j)

noncomputable def wordAt (j : ℕ) : ℤ := (((wordTab >>> (wordBits*j)) % 2^wordBits : ℕ) : ℤ)

theorem word_cap (j : ℕ) : RoughMass.word j ≤ 2^108 := by
  rw [RoughMass.word, RoughMass.base]
  exact min_le_left _ _

theorem wordAt_eq {j : ℕ} (hj : j ≤ 1421) : wordAt j = (RoughMass.word j : ℤ) := by
  unfold wordAt
  rw [Nat.shiftRight_eq_div_pow]
  have h : (((∑ i ∈ range 1422, RoughMass.word i * 2^(wordBits*i)) / 2^(wordBits*j))
      % 2^wordBits : ℕ) = RoughMass.word j :=
    digit_read RoughMass.word wordBits 1422 j
      (fun i _ => (word_cap i).trans_lt (by unfold wordBits; norm_num))
      (by omega)
  exact_mod_cast h

theorem wordAt_cap {j : ℕ} (hj : j ≤ 1421) : wordAt j ≤ 2^108 := by
  rw [wordAt_eq hj]
  exact_mod_cast word_cap j

/-! ### The two frozen decimal tables through the verified decoding -/

noncomputable def profAt (l : Fin 9) (j : ℕ) : ℤ := readPacked 42 ExtA.profileCode (1422*l.val + j)
noncomputable def wgtAt (l : Fin 9) (j : ℕ) : ℤ := readPacked 50 ExtA.weightCode (9*j + l.val)

theorem profAt_eq (l : Fin 9) {j : ℕ} (hj : j ≤ 1421) :
    profAt l j = RoughWitness.profile l j :=
  (ExtA.read_profiles l hj).symm

theorem wgtAt_eq (l : Fin 9) {j : ℕ} (hj : j ≤ 1421) :
    wgtAt l j = RoughWitness.weight l j :=
  (ExtA.read_weights l hj).symm

theorem profAt_cap (l : Fin 9) (j : ℕ) : |profAt l j| ≤ 2^41 :=
  read_limit 41 ExtA.profileCode (1422*l.val + j)

theorem wgtAt_cap (l : Fin 9) (j : ℕ) : |wgtAt l j| ≤ 2^49 :=
  read_limit 49 ExtA.weightCode (9*j + l.val)

theorem pairWord_eq (l t : Fin 9) {j : ℕ} (hj : j ≤ 1421) :
    wordAt j * profAt l j * profAt t j = pairWord l t j := by
  rw [wordAt_eq hj, profAt_eq l hj, profAt_eq t hj, pairWord]

theorem pairWord_cap (l t : Fin 9) {j : ℕ} (hj : j ≤ 1421) :
    |pairWord l t j| ≤ 2^190 := by
  rw [pairWord, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hw : (RoughMass.word j : ℤ) ≤ 2^108 := by exact_mod_cast word_cap j
  have hp : |RoughWitness.profile l j| ≤ 2^41 := by
    rw [← profAt_eq l hj]; exact profAt_cap l j
  have hq : |RoughWitness.profile t j| ≤ 2^41 := by
    rw [← profAt_eq t hj]; exact profAt_cap t j
  have h1 : (RoughMass.word j : ℤ) * |RoughWitness.profile l j| ≤ 2^108 * 2^41 :=
    mul_le_mul hw hp (abs_nonneg _) (by norm_num)
  have h2 : (RoughMass.word j : ℤ) * |RoughWitness.profile l j| *
      |RoughWitness.profile t j| ≤ (2^108 * 2^41) * 2^41 := by
    exact mul_le_mul h1 hq (abs_nonneg _) (by norm_num)
  calc (RoughMass.word j : ℤ) * |RoughWitness.profile l j| * |RoughWitness.profile t j|
      ≤ (2^108 * 2^41) * 2^41 := h2
    _ = 2^190 := by norm_num

#print axioms sum_pow_lt
#print axioms digit_read
#print axioms wordAt_eq
#print axioms profAt_eq
#print axioms wgtAt_eq
#print axioms profAt_cap
#print axioms wgtAt_cap
#print axioms pairWord_eq
#print axioms pairWord_cap
end PrimeGap37.ExtI
end
