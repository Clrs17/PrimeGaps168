import Target168RoughReverse

section


/-! target168_helmcert_smalltail.md §14.3. Apply the signed offset
once per word. No phantom digit is added above the last retained term. -/
open Finset
namespace PrimeGap37.Helmert.DigitSplit
open RoughPack

variable {b n : ℕ} {z : ℤ}
def prepare (b n : ℕ) (z : ℤ) :=
  (z + half b * (((b:ℤ)^n-1)/((b:ℤ)-1))) % (b:ℤ)^n

theorem fits {u : ℤ} (hu : |u| < half b) : 0 ≤ u + half b ∧ u + half b < b := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hu
  unfold half at *
  omega

theorem prepare_eq (P : Polynomial ℤ) (hb : 1 < b)
    (hz : z ≡ P.eval (b:ℤ) [ZMOD (b:ℤ)^n])
    (hc : ∀ i < n, |P.coeff i| < half b) :
    prepare b n z = ∑ i ∈ range n, (P.coeff i + half b) * (b:ℤ)^i := by
  have h := (hz.trans (prefix_eq P b n)).add_right
    (half b * (((b:ℤ)^n-1)/((b:ℤ)-1)))
  have he : (∑ i ∈ range n, P.coeff i * (b:ℤ)^i) +
      half b * (((b:ℤ)^n-1)/((b:ℤ)-1)) =
      ∑ i ∈ range n, (P.coeff i + half b) * (b:ℤ)^i := by
    rw [offset_eq hb,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => (add_mul _ _ _).symm
  rw [he] at h
  obtain ⟨hl,hu⟩ := digits_fit hb (n:=n) (fun i => P.coeff i+half b)
    (fun i hi => fits (hc i hi))
  unfold Int.ModEq at h
  exact h.trans (Int.emod_eq_of_lt hl hu)

theorem cut_lo_hi (a : ℕ → ℤ) (hb : 1 < b)
    (ha : ∀ i < n, 0 ≤ a i ∧ a i < b) {m : ℕ} (hm : m ≤ n) :
    (∑ i ∈ range n, a i * (b:ℤ)^i) % (b:ℤ)^m =
      ∑ i ∈ range m, a i * (b:ℤ)^i ∧
    (∑ i ∈ range n, a i * (b:ℤ)^i) / (b:ℤ)^m =
      ∑ i ∈ range (n-m), a (m+i) * (b:ℤ)^i := by
  have he : (∑ i ∈ range n, a i * (b:ℤ)^i) =
      (∑ i ∈ range m, a i * (b:ℤ)^i) +
      (b:ℤ)^m * ∑ i ∈ range (n-m), a (m+i) * (b:ℤ)^i := by
    conv_lhs => rw [←Nat.add_sub_of_le hm,sum_range_add]
    rw [mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [pow_add,mul_left_comm]
  obtain ⟨hl,hu⟩ := digits_fit hb (n:=m) a (fun i hi => ha i (hi.trans_le hm))
  rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hl hu,
    Int.add_mul_ediv_left _ _ (pow_ne_zero _ (span_pos hb).ne'),
    Int.ediv_eq_zero_of_lt hl hu,zero_add]
  exact ⟨rfl,rfl⟩

#print axioms fits
#print axioms prepare_eq
#print axioms cut_lo_hi
end PrimeGap37.Helmert.DigitSplit

end

section


/-! target168_helmcert_smalltail.md §14.3. Mixed input bases, position
dependent leaf map, and a common output base. The first index is zero. -/
open Finset
namespace PrimeGap37.Helmert.DigitSplit
open RoughPack

variable {α : Type*}
def tree (b : α → ℕ) (c : ℕ) (F : ℕ → (α → ℤ) → ℤ) :
    ℕ → ℕ → ℕ → (α → ℤ) → ℤ
  | 0, o, n, z => if n = 0 then 0 else F o (fun j => z j - half (b j))
  | d+1, o, n, z =>
    let m := n/2
    tree b c F d o m (fun j => z j % (b j:ℤ)^m) +
      (c:ℤ)^m * tree b c F d (o+m) (n-m) (fun j => z j / (b j:ℤ)^m)

def digits (b : α → ℕ) (n : ℕ) (a : α → ℕ → ℤ) : α → ℤ :=
  fun j => ∑ i ∈ range n, a j i * (b j:ℤ)^i
variable {b : α → ℕ} {d o n : ℕ} {a : α → ℕ → ℤ}

theorem tree_eq (c : ℕ) (F : ℕ → (α → ℤ) → ℤ) (hb : ∀ j, 1 < b j)
    (hn : n ≤ 2^d) (ha : ∀ j i, i < n → 0 ≤ a j i ∧ a j i < b j) :
    tree b c F d o n (digits b n a) =
      ∑ i ∈ range n, F (o+i) (fun j => a j i - half (b j)) * (c:ℤ)^i := by
  induction d generalizing o n a with
  | zero =>
    have he : n = 0 ∨ n = 1 := by rw [pow_zero] at hn; omega
    rcases he with rfl | rfl <;> simp [tree,digits]
  | succ d ih =>
    rw [pow_succ] at hn
    let m := n/2
    have hm : m ≤ n := by unfold m; omega
    have hg (j : α) := cut_lo_hi (a j) (hb j) (ha j) hm
    have hL : (fun j => digits b n a j % (b j:ℤ)^m) = digits b m a :=
      funext fun j => (hg j).1
    have hU : (fun j => digits b n a j / (b j:ℤ)^m) =
        digits b (n-m) (fun j i => a j (m+i)) := funext fun j => (hg j).2
    have hl : m ≤ 2^d := by unfold m; omega
    have hu : n-m ≤ 2^d := by unfold m; omega
    rw [tree]
    rw [hL,hU,ih hl (fun j i hi => ha j i (hi.trans_le hm)),
      ih hu (fun j i hi => ha j (m+i) (by omega))]
    conv_rhs => rw [←Nat.add_sub_of_le hm,sum_range_add]
    rw [mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Nat.add_assoc,pow_add,mul_left_comm]

#print axioms tree_eq
end PrimeGap37.Helmert.DigitSplit

end

section


/-! target168_helmcert_smalltail.md §14.3. The public signed readout
operation. The source congruences only involve the first n coefficients. -/
open Finset
namespace PrimeGap37.Helmert.DigitSplit
open RoughPack

variable {α : Type*}
def rebuild (b : α → ℕ) (c n d : ℕ) (F : ℕ → (α → ℤ) → ℤ) (z : α → ℤ) :=
  tree b c F d 0 n (fun j => prepare (b j) n (z j))

variable {b : α → ℕ} {n d : ℕ} {z : α → ℤ}
theorem rebuild_eq (P : α → Polynomial ℤ) (c : ℕ) (F : ℕ → (α → ℤ) → ℤ)
    (hb : ∀ j, 1 < b j) (hd : n ≤ 2^d)
    (hz : ∀ j, z j ≡ (P j).eval (b j:ℤ) [ZMOD (b j:ℤ)^n])
    (hc : ∀ j i, i < n → |(P j).coeff i| < half (b j)) :
    rebuild b c n d F z =
      ∑ i ∈ range n, F i (fun j => (P j).coeff i) * (c:ℤ)^i := by
  let a (j : α) (i : ℕ) := (P j).coeff i + half (b j)
  have he : (fun j => prepare (b j) n (z j)) = digits b n a :=
    funext fun j => prepare_eq (P j) (hb j) (hz j) (hc j)
  rw [rebuild,he,tree_eq c F hb hd (fun j i hi => fits (hc j i hi))]
  simp only [Nat.zero_add,add_sub_cancel_right]

theorem rebuild_eval (P : α → Polynomial ℤ) (c : ℕ) (F : ℕ → (α → ℤ) → ℤ)
    (Q : Polynomial ℤ) (hb : ∀ j, 1 < b j) (hd : n ≤ 2^d)
    (hz : ∀ j, z j ≡ (P j).eval (b j:ℤ) [ZMOD (b j:ℤ)^n])
    (hc : ∀ j i, i < n → |(P j).coeff i| < half (b j))
    (hq : ∀ i < n, F i (fun j => (P j).coeff i) = Q.coeff i) :
    rebuild b c n d F z ≡ Q.eval (c:ℤ) [ZMOD (c:ℤ)^n] := by
  rw [rebuild_eq P c F hb hd hz hc]
  refine Int.ModEq.trans ?_ (prefix_eq Q c n).symm
  have he : (∑ i ∈ range n, F i (fun j => (P j).coeff i) * (c:ℤ)^i) =
      ∑ i ∈ range n, Q.coeff i * (c:ℤ)^i :=
    sum_congr rfl fun i hi => by rw [hq i (mem_range.mp hi)]
  rw [he]

#print axioms rebuild_eq
#print axioms rebuild_eval
end PrimeGap37.Helmert.DigitSplit

end

section


/-! target168_helmcert_smalltail.md §14.3. Direct coefficient data or
single-input change of base use the same indexed block reader. -/
open Finset
namespace PrimeGap37.Helmert.DigitSplit
open RoughPack

variable {α : Type*} {b : α → ℕ} {n d : ℕ} {z : α → ℤ}
theorem rebuild_sum (f : α → ℕ → ℤ) (c : ℕ) (F : ℕ → (α → ℤ) → ℤ)
    (hb : ∀ j, 1 < b j) (hd : n ≤ 2^d)
    (hz : ∀ j, z j ≡ ∑ i ∈ range n, f j i * (b j:ℤ)^i [ZMOD (b j:ℤ)^n])
    (hc : ∀ j i, i < n → |f j i| < half (b j)) :
    rebuild b c n d F z = ∑ i ∈ range n, F i (fun j => f j i) * (c:ℤ)^i := by
  let P := fun j => direct n (f j)
  have hp (j : α) (i : ℕ) (hi : i < n) : (P j).coeff i = f j i :=
    direct_coeff (f j) hi.le
  have hz' (j : α) : z j ≡ (P j).eval (b j:ℤ) [ZMOD (b j:ℤ)^n] := by
    refine Int.ModEq.trans ?_ (prefix_eq (P j) (b j) n).symm
    have he : (∑ i ∈ range n, (P j).coeff i * (b j:ℤ)^i) =
        ∑ i ∈ range n, f j i * (b j:ℤ)^i :=
      sum_congr rfl fun i hi => by rw [hp j i (mem_range.mp hi)]
    rw [he]
    exact hz j
  rw [rebuild_eq P c F hb hd hz' (fun j i hi => by rw [hp j i hi]; exact hc j i hi)]
  refine sum_congr rfl fun i hi => ?_
  rw [show (fun j => (P j).coeff i) = (fun j => f j i) from
    funext fun j => hp j i (mem_range.mp hi)]

def changeWord (a c n d : ℕ) (x : ℤ) :=
  rebuild (fun _ : Unit => a) c n d (fun _ u => u ()) (fun _ => x)

theorem changeWord_eval (P : Polynomial ℤ) {a : ℕ} {x : ℤ} (c : ℕ)
    (ha : 1 < a) (hd : n ≤ 2^d)
    (hx : x ≡ P.eval (a:ℤ) [ZMOD (a:ℤ)^n])
    (hc : ∀ i < n, |P.coeff i| < half a) :
    changeWord a c n d x ≡ P.eval (c:ℤ) [ZMOD (c:ℤ)^n] :=
  rebuild_eval (fun _ : Unit => P) c (fun _ u => u ()) P
    (fun _ => ha) hd (fun _ => hx) (fun _ => hc) (fun _ _ => rfl)

#print axioms rebuild_sum
#print axioms changeWord_eval
end PrimeGap37.Helmert.DigitSplit

end
