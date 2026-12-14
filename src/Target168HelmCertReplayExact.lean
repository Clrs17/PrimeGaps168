import Target168HelmCertReplayReverse
import Target168RoughReadPrices

section


/-! research/dhl37/target168_helmcert_smalltail.md §14.10. Common denominator for
the single physical tag, including the last capped half-width. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

namespace LogInteger
def capHi (i : ℕ) := min (2*i+2) 1499
def gap (i : ℕ) := capHi i - 2*i
def span (i : ℕ) := capHi i + 2*i
def delta (i : ℕ) := span i ^ 2 - gap i ^ 2
def ordinary (i : ℕ) := ∑ k ∈ range 9,
  (RoughMass.f/(2*k+1)) * gap i^(2*k+1) * span i^(17-(2*k+1))
def topN (i : ℕ) :=
  2*codeScale * (delta i * ordinary i + RoughMass.f*gap i^19)
def topD (i : ℕ) := RoughMass.f * span i ^ 17 * delta i
def charge (p : Row) (i : ℕ) :=
  if cutD p ≤ i ∧ i ≤ 749 then topN i ⌈/⌉ topD i else 0
variable {i : ℕ}
theorem span_pos (h : 45 ≤ i) : 0 < span i := by unfold span; omega
theorem delta_pos (h : 45 ≤ i) : 0 < delta i := by
  have hm : gap i < span i := by unfold gap span capHi; omega
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hm (by decide : (2:ℕ) ≠ 0))
theorem den_pos (h : 45 ≤ i) : 0 < topD i :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (pow_pos (span_pos h) _)) (delta_pos h)

theorem span_cast (i : ℕ) : (span i:ℝ) = (capHi i:ℝ)+2*i := by
  rw [span,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
theorem gap_cast (hu : i ≤ 749) : (gap i:ℝ) = (capHi i:ℝ)-2*i := by
  have he : 2*i ≤ capHi i := by unfold capHi; omega
  rw [gap,Nat.cast_sub he,Nat.cast_mul,Nat.cast_ofNat]
theorem angle_cast {l : Label} (hu : l.val ≤ 749) :
    (markAngle l:ℝ) = (gap l.val:ℝ) / span l.val := by
  rw [gap_cast hu,span_cast]
  simp only [markAngle,Rat.cast_div,Rat.cast_sub,Rat.cast_add,
    Rat.cast_natCast,Rat.cast_mul,Rat.cast_ofNat,capHi]
theorem delta_cast (h : 45 ≤ i) :
    (delta i:ℝ) = (span i:ℝ)^2 - (gap i:ℝ)^2 := by
  have hd := delta_pos h
  unfold delta at hd
  rw [delta,Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_pow]

#print axioms span_pos
#print axioms delta_pos
#print axioms den_pos
#print axioms span_cast
#print axioms gap_cast
#print axioms angle_cast
#print axioms delta_cast
end LogInteger
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! research/dhl37/target168_helmcert_smalltail.md §14.10. Each factorial quotient
is the one already proved exact in RoughMass. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

namespace LogInteger
attribute [local irreducible] gap span delta RoughMass.f
variable {i : ℕ}

theorem translated (h : 45 ≤ i) {k : ℕ} (hk : k ≤ 17) :
    ((gap i:ℝ)/span i)^k * (span i:ℝ)^17 = (gap i:ℝ)^k * (span i:ℝ)^(17-k) := by
  have ht := (Nat.cast_pos (α:=ℝ)).mpr (span_pos h)
  rw [div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ ht.ne'),mul_assoc,
    ←pow_add,Nat.sub_add_cancel hk]

theorem ordinary_eq (h : 45 ≤ i) :
    (ordinary i:ℝ) = (RoughMass.f:ℝ) * (∑ k ∈ range 9,
      ((gap i:ℝ)/span i)^(2*k+1)/(2*k+1:ℝ)) * (span i:ℝ)^17 := by
  rw [ordinary,Nat.cast_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have he := mem_range.mp hk
  rw [Nat.cast_mul,Nat.cast_mul,RoughMass.exact_div (by omega : k < 40),
    Nat.cast_pow,Nat.cast_pow,mul_assoc (RoughMass.f:ℝ),
    div_mul_eq_mul_div _ _ ((span i:ℝ)^17),translated h (by omega : 2*k+1 ≤ 17)]
  ring

theorem extra_eq (h : 45 ≤ i) :
    (((gap i:ℝ)/span i)^19/(1-((gap i:ℝ)/span i)^2))*(span i:ℝ)^17*delta i =
    (gap i:ℝ)^19 := by
  have hs := (Nat.cast_pos (α:=ℝ)).mpr (span_pos h)
  have ht : (span i:ℝ)^2 - (gap i:ℝ)^2 ≠ 0 := by
    rw [←delta_cast h]
    exact (Nat.cast_pos.mpr (delta_pos h)).ne'
  rw [delta_cast h,div_pow,div_pow,one_sub_div (pow_ne_zero 2 hs.ne')]
  field_simp

#print axioms translated
#print axioms ordinary_eq
#print axioms extra_eq
end LogInteger
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! research/dhl37/target168_helmcert_smalltail.md §14.10. Integer-only rounding at
the true positive bin endpoints and at the half-cell cutoff. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

namespace LogInteger
attribute [local irreducible] gap span delta RoughMass.f codeScale
variable {l : Label}

theorem top_value (h : 45 ≤ l.val) (hu : l.val ≤ 749) :
    (logTop (markAngle l) * codeScale:ℚ) = (topN l.val:ℚ)/topD l.val := by
  have hd : (0:ℝ) < topD l.val := Nat.cast_pos.mpr (den_pos h)
  apply Rat.cast_injective (α:=ℝ)
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,eq_div_iff hd.ne',logTop,topN,topD]
  push_cast
  rw [angle_cast hu,ordinary_eq h]
  linear_combination 2*(codeScale:ℝ)*(RoughMass.f:ℝ)*extra_eq h

theorem nat_round (n : ℕ) {v : ℕ} (h : 0 < v) :
    ⌈(n:ℚ)/v⌉₊ = n ⌈/⌉ v := by
  apply le_antisymm
  · rw [Nat.ceil_le,div_le_iff₀ (Nat.cast_pos.mpr h),mul_comm]
    exact_mod_cast (ceilDiv_le_iff_le_mul h).mp (le_refl (n ⌈/⌉ v))
  rw [ceilDiv_le_iff_le_mul h]
  have he := (div_le_iff₀ (Nat.cast_pos (α:=ℚ) |>.mpr h)).mp (Nat.le_ceil ((n:ℚ)/v))
  rw [mul_comm] at he
  exact_mod_cast he

theorem charge_eq (p : Row) (l : Label) : charge p l.val = markWord p l := by
  unfold charge markWord
  split
  next h =>
    have hlo := (show 45 ≤ cutD p by fin_cases p <;> decide).trans h.1
    rw [top_value hlo h.2,nat_round _ (den_pos hlo)]
  exact rfl

#print axioms top_value
#print axioms nat_round
#print axioms charge_eq
end LogInteger
end
end PrimeGap37.Helmert.SmallGram

end

section



/-! research/dhl37/target168_helmcert_smalltail.md §14.10. Use the source-verified
50-bit price packing. Keep the positive guard at every index. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

namespace LogInteger
open RoughCost (priceCode readPacked read_prices)
def rawPrice (i : ℕ) :=
  if i < 1446 then max 1 (readPacked 50 priceCode i).toNat else 1
def actualQ (y : ℕ) := if 20*(y+36) ≤ 26248 then codeScale else
  max codeScale ((22369^2 * 2^132) ⌈/⌉ ((1157 * rawPrice ((20*(y+36)-26249)/2))^2))

attribute [local irreducible] RoughWitness.priceNumerator priceCode
theorem raw_price (i : ℕ) : rawPrice i = protectedPrice i := by
  rw [rawPrice,protectedPrice]
  split
  next h =>
    rw [read_prices]
  rfl

theorem raw_pos (i : ℕ) : 0 < rawPrice i := by
  unfold rawPrice
  split
  · exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  decide

theorem protected_ratio (i : ℕ) :
    (auxQuot i)^2 * (codeScale:ℚ) =
      ((22369^2*2^132:ℕ):ℚ) / (((1157*rawPrice i)^2:ℕ):ℚ) := by
  have hp : (0:ℚ) < rawPrice i := Nat.cast_pos.mpr (raw_pos i)
  rw [auxQuot,←raw_price,codeScale]
  push_cast
  field_simp
  norm_num

theorem rounded_max (u : ℕ) (x : ℚ) :
    ⌈max (u:ℚ) x⌉₊ = max u ⌈x⌉₊ := by
  rcases le_total (u:ℚ) x with h|h
  · have he := Nat.ceil_mono h
    rw [Nat.ceil_natCast] at he
    rw [max_eq_right h,max_eq_right he]
  have he := Nat.ceil_mono h
  rw [Nat.ceil_natCast] at he
  rw [max_eq_left h,max_eq_left he,Nat.ceil_natCast]

theorem actual_price (y : ℕ) : actualQ y = qWord y := by
  rw [actualQ,qWord,steppedQ]
  split
  · simp
  rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg _),one_mul,protected_ratio,
    rounded_max,nat_round _ (by have := raw_pos ((20*(y+36)-26249)/2); positivity)]

#print axioms raw_price
#print axioms raw_pos
#print axioms protected_ratio
#print axioms rounded_max
#print axioms actual_price
end LogInteger
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! research/dhl37/target168_helmcert_smalltail.md §14.11. Exact dyadic widening. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

namespace Spread

def pack (a n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i*(2^a)^i
def row (a w : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  pack a w (fun j => f (w*i+j))
def mask (a m : ℕ) : ℕ → ℕ
  | 0 => (1 <<< a) - 1
  | d+1 =>
    let v := mask a m d
    v + (v <<< (m <<< d))
variable {a b n : ℕ}

theorem pack_next (a n : ℕ) (f : ℕ → ℕ) :
    pack a (n+1) f = f 0 + 2^a * pack a n (fun i => f (i+1)) := by
  rw [pack,sum_range_succ',pack,mul_sum,add_comm]
  simp only [pow_zero,mul_one,pow_succ']
  exact congrArg (f 0 + ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)

theorem pack_both (a n : ℕ) (f : ℕ → ℕ) :
    pack a (2*n) f = pack a n f + pack a n (fun i => f (n+i)) * 2^(a*n) := by
  rw [two_mul,pack,sum_range_add,pack,pack,sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add,pow_mul]
  ring

theorem mask_eq (a m d : ℕ) :
    mask a m d = pack m (2^d) (fun _ => 2^a-1) := by
  induction d with
  | zero => simp [mask,pack,Nat.shiftLeft_eq]
  | succ d ih =>
    rw [mask,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_succ' (2:ℕ) d,pack_both,ih]

theorem split_low {x y : ℕ} (hx : x < 2^a) (hy : y < 2^a) (r t : ℕ) :
    (x + 2^a*r) &&& (y + 2^a*t) = (x &&& y) + 2^a*(r &&& t) := by
  rw [←Nat.mod_add_div ((x + 2^a*r) &&& (y + 2^a*t)) (2^a),
    Nat.and_mod_two_pow,Nat.and_div_two_pow,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_div_left _ _ (by positivity),Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,
    Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,zero_add,zero_add]

#print axioms pack_next
#print axioms pack_both
#print axioms mask_eq
#print axioms split_low
end Spread
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! research/dhl37/target168_helmcert_smalltail.md §14.11. Exact dyadic widening. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

namespace Spread

variable {a b n : ℕ}
theorem pack_and {u v : ℕ → ℕ} (hu : ∀ i, u i < 2^a) (hv : ∀ i, v i < 2^a) (n : ℕ) :
    pack a n u &&& pack a n v = pack a n (fun i => u i &&& v i) := by
  induction n generalizing u v with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_next,pack_next,pack_next,split_low (hu 0) (hv 0)]
    rw [ih (u:=fun i => u (i+1)) (v:=fun i => v (i+1))
      (fun i => hu (i+1)) (fun i => hv (i+1))]

theorem pack_bound {u : ℕ → ℕ} (hu : ∀ i, u i < 2^a) (n : ℕ) :
    pack a n u < 2^(a*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ]
    rw [show (∑ i ∈ range n, u i*(2^a)^i) = pack a n u from rfl,
      ←pow_mul,Nat.mul_succ,pow_add]
    have h := Nat.mul_le_mul_left (2^(a*n)) (show u n + 1 ≤ 2^a from hu n)
    rw [mul_add,mul_one,mul_comm _ (u n),add_comm] at h
    exact (Nat.add_lt_add_right ih _).trans_le h

theorem pack_wide {a m : ℕ} {u v : ℕ → ℕ}
    (hu : ∀ i, u i < 2^a) (hv : ∀ i, v i < 2^a) (hm : 2*a ≤ m) (d : ℕ) :
    pack m (2^d) (fun i => u i + 2^a * v i) &&& mask a m d =
      pack m (2^d) u := by
  have h (i : ℕ) : u i + 2^a * v i < 2^m := by
    have h₁ := Nat.mul_le_mul_left (2^a) (show v i + 1 ≤ 2^a from hv i)
    rw [mul_add,mul_one,add_comm] at h₁
    refine ((Nat.add_lt_add_right (hu i) _).trans_le h₁).trans_le ?_
    rw [←pow_add,←two_mul]
    exact Nat.pow_le_pow_right (by decide) hm
  have ha : 2^a-1 < 2^m := by
    have : 2^a ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    have : 0 < 2^m := by positivity
    omega
  rw [mask_eq,pack_and h (fun _ => ha)]
  apply congrArg (pack m (2^d))
  funext i
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hu i)]

#print axioms pack_and
#print axioms pack_bound
#print axioms pack_wide
end Spread
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! research/dhl37/target168_helmcert_smalltail.md §14.11. Exact dyadic widening. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

namespace Spread

theorem pack_pair (m n : ℕ) (f : ℕ → ℕ) :
    pack m (2*n) f =
      pack (2*m) n (fun i => f (2*i) + 2^m*f (2*i+1)) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [Nat.mul_succ,pack,sum_range_succ,sum_range_succ,
      show (∑ i ∈ range (2*n), f i*(2^m)^i) = pack m (2*n) f from rfl,ih,pack,
      pack,sum_range_succ,pow_succ]
    rw [←pow_mul,←pow_mul,show m*(2*n) = 2*m*n by ring]
    ring

theorem pack_pair_expand (m n : ℕ) (u v : ℕ → ℕ) (a : ℕ) :
    pack m n (fun i => u i + 2^a*v i) =
      pack m n u + 2^a*pack m n v := by
  simp only [pack,add_mul,sum_add_distrib,mul_assoc,mul_sum]

theorem row_pair (a w : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    row a (2*w) f i = row a w f (2*i) + 2^(a*w)*row a w f (2*i+1) := by
  rw [row,pack_both,row,row,mul_comm _ (2^(a*w))]
  have h : 2*w*i = w*(2*i) := by ring
  have e (j : ℕ) : w*(2*i) + (w+j) = w*(2*i+1)+j := by ring
  simp only [e,h]

def level (a b w g : ℕ) (f : ℕ → ℕ) :=
  pack (b*w) g (row a w f)
def halve (a b w d x : ℕ) :=
  let u := x &&& mask (a*w) (2*(b*w)) d
  u + ((x-u) <<< ((b-a)*w))

theorem halve_eq {a b w d : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f i < 2^a) (ha : a ≤ b) :
    halve a b w d (level a b (2*w) (2^d) f) = level a b w (2^(d+1)) f := by
  let u := fun i => row a w f (2*i)
  let v := fun i => row a w f (2*i+1)
  have hr (i : ℕ) : row a w f i < 2^(a*w) :=
    pack_bound (u:=fun j => f (w*i+j)) (fun j => hf _) w
  have hi : 2*(a*w) ≤ 2*(b*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
  have h := pack_wide (u:=u) (v:=v) (fun i => hr _) (fun i => hr _) hi d
  have he : level a b (2*w) (2^d) f =
      pack (2*(b*w)) (2^d) (fun i => u i + 2^(a*w)*v i) := by
    rw [level,show b*(2*w) = 2*(b*w) by ring]
    exact congrArg (pack (2*(b*w)) (2^d)) (funext (row_pair a w f))
  rw [halve,he,h,level,pow_succ' (2:ℕ) d,pack_pair]
  change _ = pack (2*(b*w)) (2^d) (fun i => u i + 2^(b*w)*v i)
  rw [pack_pair_expand,pack_pair_expand,Nat.add_sub_cancel_left,Nat.shiftLeft_eq,
    mul_right_comm,←pow_add,←Nat.add_mul,Nat.add_sub_of_le ha]

#print axioms pack_pair
#print axioms pack_pair_expand
#print axioms row_pair
#print axioms halve_eq
end Spread
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! research/dhl37/target168_helmcert_smalltail.md §14.11. Exact dyadic widening. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

namespace Spread

def widen (a b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | d+1, g, x => widen a b d (g+1) (halve a b (2^d) g x)

variable {a b d n : ℕ} {f : ℕ → ℕ}
theorem widen_aux (hf : ∀ i, f i < 2^a) (ha : a ≤ b) (d g : ℕ) :
    widen a b d g (level a b (2^d) (2^g) f) = pack b (2^(d+g)) f := by
  induction d generalizing g with
  | zero => simp [widen,level,row,pack]
  | succ d ih =>
    rw [widen,pow_succ' (2:ℕ) d,halve_eq hf ha,ih,Nat.succ_add,Nat.add_succ]

theorem widen_eq (hf : ∀ i, f i < 2^a) (ha : a ≤ b) (d : ℕ) :
    widen a b d 0 (pack a (2^d) f) = pack b (2^d) f := by
  have he : level a b (2^d) (2^0) f = pack a (2^d) f := by
    simp [level,pack,row]
  exact (congrArg (widen a b d 0) he.symm).trans (widen_aux hf ha d 0)

theorem pad_pack (q : ℕ) (h : n ≤ 2^d) :
    pack q (2^d) (fun i => if i < n then f i else 0) = pack q n f := by
  rw [pack,pack]
  refine (sum_subset (range_mono h) (f:=fun i => (if i < n then f i else 0)*(2^q)^i)
    (fun i _ hi => ?_)).symm.trans ?_
  · rw [ite_eq_right (mt mem_range.mpr hi),zero_mul]
  exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi)]

theorem widen_truncated (ha : a ≤ b) (h : n ≤ 2^d) (hf : ∀ i < n, f i < 2^a) :
    widen a b d 0 (pack a n f) = pack b n f := by
  have hh (i : ℕ) : (if i < n then f i else 0) < 2^a := by
    split
    · exact hf _ ‹_›
    positivity
  rw [←pad_pack (f:=f) a h,widen_eq hh ha,pad_pack b h]

#print axioms widen_aux
#print axioms widen_eq
#print axioms pad_pack
#print axioms widen_truncated
end Spread
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! research/dhl37/target168_helmcert_smalltail.md §14.11. Exact dyadic widening. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

namespace Spread

open RoughPack (half span_pos offset_eq)
open DigitSplit (prepare prepare_eq fits changeWord rebuild_eq)
variable {a b n d : ℕ} {x : ℤ}
def paddedDigits (a : ℕ) (P : Polynomial ℤ) (j : ℕ) :=
  (P.coeff j + half (2^a)).toNat

theorem digits_fit (P : Polynomial ℤ) (hc : ∀ i < n, |P.coeff i| < half (2^a))
    (j : ℕ) (hj : j < n) : paddedDigits a P j < 2^a := by
  have h := fits (hc j hj)
  rw [paddedDigits]
  omega

theorem restore (P : Polynomial ℤ) (hc : ∀ i < n, |P.coeff i| < half (2^a))
    (b : ℕ) :
    (pack b n (paddedDigits a P):ℤ) =
      ∑ i ∈ range n, (P.coeff i + half (2^a)) * ((2^b:ℕ):ℤ)^i := by
  rw [pack,Nat.cast_sum]
  exact sum_congr rfl fun i hi => by
    rw [Nat.cast_mul,Nat.cast_pow,paddedDigits,Int.toNat_of_nonneg
      (fits (hc i (mem_range.mp hi))).1]

def stepWord (a b n d : ℕ) (x : ℤ) :=
  (widen a b d 0 (prepare (2^a) n x).toNat:ℤ) -
    half (2^a) * ((((2^b:ℕ):ℤ)^n-1)/(((2^b:ℕ):ℤ)-1))

theorem raised (P : Polynomial ℤ) (ha : 0 < a) (hab : a ≤ b) (hd : n ≤ 2^d)
    (hx : x ≡ P.eval ((2^a:ℕ):ℤ) [ZMOD ((2^a:ℕ):ℤ)^n])
    (hc : ∀ i < n, |P.coeff i| < half (2^a)) :
    stepWord a b n d x = ∑ i ∈ range n, P.coeff i * ((2^b:ℕ):ℤ)^i := by
  have h₁ : 1 < (2:ℕ)^a := Nat.one_lt_two_pow ha.ne'
  have h₂ : 1 < (2:ℕ)^b := Nat.one_lt_two_pow (ha.trans_le hab).ne'
  rw [stepWord,prepare_eq P h₁ hx hc,←restore P hc,Int.toNat_natCast,
    widen_truncated hab hd (digits_fit P hc),restore P hc,offset_eq h₂,mul_sum,
    ←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem raised_eq (P : Polynomial ℤ) (ha : 0 < a) (hab : a ≤ b) (hd : n ≤ 2^d)
    (hx : x ≡ P.eval ((2^a:ℕ):ℤ) [ZMOD ((2^a:ℕ):ℤ)^n])
    (hc : ∀ i < n, |P.coeff i| < half (2^a)) :
    stepWord a b n d x = changeWord (2^a) (2^b) n d x := by
  rw [raised P ha hab hd hx hc,changeWord]
  exact (rebuild_eq (fun _ : Unit => P) (2^b) (fun _ z => z ())
    (b:=fun _ => 2^a) (z:=fun _ => x)
    (fun _ => Nat.one_lt_two_pow ha.ne') hd (fun _ => hx) (fun _ => hc)).symm

#print axioms digits_fit
#print axioms restore
#print axioms raised
#print axioms raised_eq
end Spread
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! research/dhl37/target168_helmcert_smalltail.md §14.11. Exact dyadic widening. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent erased)
open GateAuditFrozen (fixed)

namespace Spread

variable {p : Row} {r : ReceiptLine} {a x : PackedPairs}
def advanced (p : Row) (r : ReceiptLine) (a x : PackedPairs) :=
  RoughPack.center largeBase (edge p)
    (staple p r (stepWord 1056 7104 (lengthN p) 17 (a 0 0)) *
    stepWord 1056 7104 (lengthN p) 17 (orderedPack p r a x))

theorem front_eq (h : OriginalBounds) (ha : inputMatrix p a) :
    stepWord 1056 7104 (lengthN p) 17 (a 0 0) = raiseWord p (a 0 0) :=
  raised_eq (Zmatrix p 0 0) (by decide) (by decide) (depth_ok p).2
    (ha 0 0) (fun i _ => axisFits h p 0 0 i)

theorem back_eq (h : OriginalBounds) (ha : inputMatrix p a) (hx : inputPrice p r x) :
    stepWord 1056 7104 (lengthN p) 17 (orderedPack p r a x) =
      raiseWord p (orderedPack p r a x) :=
  raised_eq (slotBlock p r) (by decide) (by decide) (depth_ok p).2
    (pack_reduce ha hx) (fun i _ => smallFits h p r i)

theorem advanced_eq (h : OriginalBounds) (ha : inputMatrix p a) (hx : inputPrice p r x) :
    advanced p r a x = exactCharge p r := by
  rw [advanced,front_eq h ha,back_eq h ha hx]
  exact readPair_exact h ha hx

#print axioms front_eq
#print axioms back_eq
#print axioms advanced_eq
end Spread
end
end PrimeGap37.Helmert.SmallGram

end
