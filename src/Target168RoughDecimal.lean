import Target168HelmCertReplayDigits

/-! target168_rough_integer.md §8. Returning the index in the original
    16-character decimal stream, never reading an unchecked numeric table. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughCost
open Helmert.SmallGram
variable {q z n j i : ℕ}

def dig (x j : ℕ) := x / 10^(15-j) % 10
def symbol (i : ℕ) := Char.ofNat (48+i)
def group (x : ℕ) : List Char :=
  (List.range 16).map (fun j => symbol (dig x j))
def rawCell (q z i : ℕ) : ℕ := (z >>> (q*i)) % (2^q) + (10^15 - 2^(q-1))
def charsR (q n z : ℕ) : List Char :=
  (List.range n).flatMap (fun i => group (rawCell q z i))
def byte (j : ℕ) := UInt8.ofNat (48+j)
def vecR (x : ℕ) := (List.range 16).map (fun j => byte (dig x j))

theorem enc_digit : ∀ a : Fin 10,
    String.utf8EncodeChar (symbol a.val) = [byte a.val] ∧
    (byte a.val).toNat - 48 = a.val := by decide +kernel
theorem dig_lt (x j : ℕ) : dig x j < 10 := Nat.mod_lt _ (by decide)

theorem vec_eq (x : ℕ) : (group x).flatMap String.utf8EncodeChar = vecR x := by
  rw [group,List.flatMap_map,vecR]
  have g : ∀ i, String.utf8EncodeChar (symbol (dig x i)) = [byte (dig x i)] :=
    fun i => (enc_digit ⟨_,dig_lt x i⟩).1
  simp only [g]
  simpa only [List.flatMap_map] using
    (List.flatMap_singleton' ((List.range 16).map fun j => byte (dig x j)))

theorem vec_len (x : ℕ) : (vecR x).length = 16 := by simp [vecR]

theorem text_length (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).flatMap (fun i => vecR (f i))).length = 16*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,List.flatMap_singleton,
        vec_len,Nat.mul_succ]

theorem restore_cell (hi : i < n) :
    ∃ t, ((charsR q n z).flatMap String.utf8EncodeChar).drop (16*i) =
        vecR (rawCell q z i) ++ t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [charsR,List.flatMap_assoc]
  simp only [vec_eq]
  rw [List.range_add,List.range_succ,List.flatMap_append,List.flatMap_append,
    List.flatMap_singleton,List.append_assoc,←text_length (rawCell q z) i,List.drop_append_length]
  exact ⟨_,rfl⟩

theorem number_at (x : ℕ) (t : List UInt8) (hj : j < 16) :
    ((vecR x ++ t)[j]?.getD 48).toNat - 48 = dig x j := by
  have h : j < (vecR x).length := by rw [vec_len]; exact hj
  rw [List.getElem?_append_left h]
  simp only [vecR,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some]
  exact (enc_digit ⟨_,dig_lt x j⟩).2
theorem fold16 {x : ℕ} (hx : x < 10^16) (t : List UInt8) {m : ℕ} (hm : m ≤ 16) :
    (List.range m).foldl (fun (a j : ℕ) =>
      10*a + (((vecR x ++ t)[j]?.getD 48).toNat - 48)) 0 = x / 10^(16-m) := by
  induction m with
  | zero => exact (Nat.div_eq_of_lt hx).symm
  | succ m ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih (by omega)]
    rw [number_at _ _ (by omega),dig, show 16-(m+1)=15-m by omega,
      show 16-m = 15-m+1 by omega,pow_succ,←Nat.div_div_eq_div_mul,Nat.div_add_mod]

theorem read_group {x : ℕ} (hx : x < 10^16) (t : List UInt8) :
    headCell (vecR x ++ t) = (x:ℤ) - 10^15 := by
  simp only [headCell,fold16 hx t (le_refl 16),Nat.sub_self,pow_zero,Nat.div_one]
  norm_num

def readPacked (q z i : ℕ) : ℤ := (((z >>> (q*i)) % (2^q):ℕ):ℤ) - 2^(q-1)
theorem read_chars (hi : i < n) (hq : q = 42 ∨ q = 50) :
    decimalCell (String.ofList (charsR q n z)) i = readPacked q z i := by
  obtain ⟨t,h⟩ := restore_cell (z:=z) (q:=q) hi
  have hu : rawCell q z i < 10^16 := by
    have hm := Nat.mod_lt (z >>> (q*i)) (show 0 < 2^q by positivity)
    unfold rawCell
    rcases hq with rfl | rfl <;> norm_num at * <;> omega
  rw [cell_formula,h,read_group hu,rawCell,readPacked,Nat.cast_add]
  rcases hq with rfl | rfl <;> norm_num <;> omega

theorem read_limit (k z i : ℕ) : |readPacked (k+1) z i| ≤ 2^k := by
  have hm := Nat.mod_lt (z >>> ((k+1)*i)) (show 0 < 2^(k+1) by positivity)
  rw [pow_succ] at hm
  rw [readPacked,Nat.add_sub_cancel,abs_le]
  exact_mod_cast (show -((2^k:ℕ):ℤ) ≤ (((z >>> ((k+1)*i)) % (2^(k+1)):ℕ):ℤ) - ((2^k:ℕ):ℤ) ∧
      (((z >>> ((k+1)*i)) % (2^(k+1)):ℕ):ℤ) - ((2^k:ℕ):ℤ) ≤ ((2^k:ℕ):ℤ) by
        rw [pow_succ]; omega)

#print axioms enc_digit
#print axioms dig_lt
#print axioms vec_eq
#print axioms vec_len
#print axioms text_length
#print axioms restore_cell
#print axioms number_at
#print axioms fold16
#print axioms read_group
#print axioms read_chars
#print axioms read_limit
end PrimeGap37.RoughCost
end
