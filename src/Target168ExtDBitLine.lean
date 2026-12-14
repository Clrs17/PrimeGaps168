-- Package D private aggregate `Target168ExtDBitLine`. Assembled from formal/ drafts by assemble.ps1;
-- aggregation order and dependencies follow .tools/target168-gateaudit-band/replayBitLine.ps1.
import Target168ExtDPaint
section



/-! research/dhl37/target168_gateaudit_price.md §19. The inversion
constant, incidences and first-colour score read from the same word. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtD
open PrimeGap37.GateAuditSpectrum
export PrimeGap37.GateAuditSpectrum (Flag)
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)


def bitTerm (n T m : ℕ) : ℤ := if T.testBit m then (-1:ℤ)^(digitSuffix n m 0) else 0
def bitInc (n T i m : ℕ) : ℤ := if m.testBit i then -bitTerm n T m else 0
def bitVote (T i m : ℕ) : ℤ := if T.testBit m then (if m.testBit i then -1 else 1) else 0
def bitC (n T : ℕ) := foldTo (bitTerm n T) (2^n)
def bitL (n T i : ℕ) := foldTo (bitInc n T i) (2^n)
def bitBal (n T i : ℕ) := foldTo (bitVote T i) (2^n)
def bitThree (n T q : ℕ) := 3 * foldTo (fun i => if i < q then bitBal n T i else 0) n

variable {k T m : ℕ} {M : Mask n}

theorem bit_term (he : M (unpackSet n m) = T.testBit m) :
    inversionUnit M (unpackSet n m) = bitTerm n T m := by
  rw [inversionUnit,he,digit_card,bitTerm]

theorem bit_constant (h : linked M T) : lowC M = bitC n T :=
  link_sum h (fun _ _ he => bit_term he)

theorem bit_incidence (h : linked M T) (i : Fin n) :
    highInc M i = bitL n T i.val := by
  unfold highInc bitL
  apply link_sum h
  intro m _ he
  rw [incUnit]
  simp only [unpack_mem]
  rw [bit_term he,bitInc]

theorem bit_balance (h : linked M T) (i : Fin n) :
    balance M i = bitBal n T i.val := by
  unfold balance bitBal
  apply link_sum h
  intro m _ he
  rw [scoreM]
  simp only [unpack_mem]
  rw [countM,he,bitVote]
  cases T.testBit m <;> cases m.testBit i.val <;> norm_num

theorem bit_three (h : linked M T) (q : ℕ) :
    3 * markedBalance M (rankFlag n q) = bitThree n T q := by
  rw [bitThree,foldTo_eq,Finset.sum_range]
  simp only [markedBalance,rankFlag,decide_eq_true_eq,bit_balance h]

#print axioms bit_term
#print axioms bit_constant
#print axioms bit_incidence
#print axioms bit_balance
#print axioms bit_three
end
end PrimeGap37.ExtD
end
section


/-! research/dhl37/target168_gateaudit_price.md §19. The tag line
uses an existential, not the sum of the removable indices. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtD
open PrimeGap37.GateAuditSpectrum
export PrimeGap37.GateAuditSpectrum (Flag)
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)


def bitRemove (n T q m : ℕ) :=
  oneTo (fun i => m.testBit i && decide (i < q) && T.testBit (m ^^^ 2^i)) n
def bitFlag (n T q m : ℕ) := decide (2 ≤ digitSuffix n m 0 ∧ digitSuffix n m 0 ≤ 5)
  && bitRemove n T q m
def bitUnit (n k T q m : ℕ) : ℤ :=
  if T.testBit m then 0
  else if bitFlag n T q m then rawHigh k (digitSuffix n m 0 + 3) else 0
def bitU (n k T q : ℕ) := foldTo (bitUnit n k T q) (2^n)

variable {k T m : ℕ} {M : Mask n}

theorem bit_remove (h : linked M T) (hm : m < 2^n) (q : ℕ) :
    (∃ i ∈ unpackSet n m, rankFlag n q i = true ∧ M ((unpackSet n m).erase i) = true) ↔
      bitRemove n T q m = true := by
  simp only [bitRemove,oneTo_iff,mem_range,Bool.and_eq_true,decide_eq_true_eq,
    unpack_mem,rankFlag]
  constructor
  · rintro ⟨i,hi,hl,he⟩
    rw [link_erased h hm i hi] at he
    exact ⟨i.val,i.isLt,⟨hi,hl⟩,he⟩
  rintro ⟨i,hb,⟨hi,hl⟩,he⟩
  exact ⟨⟨i,hb⟩,hi,hl,(link_erased h hm ⟨i,hb⟩ hi).trans he⟩

theorem bit_flag (h : linked M T) (hm : m < 2^n) (q : ℕ) :
    flagU M (rankFlag n q) (unpackSet n m) = bitFlag n T q m := by
  apply Bool.eq_iff_iff.mpr
  simp only [flagU,bitFlag,Bool.and_eq_true,decide_eq_true_eq,digit_card,bit_remove h hm,
    and_assoc]

theorem bit_external (h : linked M T) (k q : ℕ) :
    highU k M (rankFlag n q) = bitU n k T q := by
  unfold highU bitU
  apply link_sum h
  intro m hm he
  rw [unitU,he,bit_flag h hm,digit_card,bitUnit]

#print axioms bit_remove
#print axioms bit_flag
#print axioms bit_external
end
end PrimeGap37.ExtD
end
section


/-! research/dhl37/target168_gateaudit_price.md §§13,18,19. Match
the integer evaluation with the original affine height on each active
chamber. The tricolour reduction is used only at a nonzero density. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtD
open PrimeGap37.GateAuditSpectrum
export PrimeGap37.GateAuditSpectrum (Flag)
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)


def bitPrice (n k T q r : ℕ) : ℤ :=
  6000 * bitC n T + 6 * bitU n k T q +
    (if k ≤ 14 then bitThree n T r else 0) * rawHigh k 4

def bitHeight (k T q r : ℕ) (d : ℤ) (v : digs n) : ℤ :=
  1000000*d*bitPrice n k T q r +
    ∑ i, 6 * bitL n T i.val * intLine1 k d (rankFlag n r i) (v i)

variable {k T q r : ℕ} {M : Mask (n+1)}

theorem bit_base (hl : 6 ≤ k) (hh : linked M T) (hn : 2 ≤ n)
    {y : cube n} (hy : densityKK k y ≠ 0)
    (hm : fits k (finish y) M) (hc : readsCut k (finish y) (rankFlag (n+1) r)) (q : ℕ) :
    intBase k M (rankFlag (n+1) q) (rankFlag (n+1) r) = bitPrice (n+1) k T q r := by
  rw [intBase,bit_constant hh,bit_external hh,bitPrice]
  by_cases hk : k ≤ 14
  · rw [ite_eq_left hk,highR_actual hl hk hn hy hm hc,bit_three hh]
  rw [ite_eq_right hk,colour_skipped (not_le.mp hk)]

theorem bit_row (hl : 6 ≤ k) (hh : linked M T) (hn : 2 ≤ n)
    {y : cube n} (hy : densityKK k y ≠ 0)
    (hm : fits k (finish y) M) (hc : readsCut k (finish y) (rankFlag (n+1) r))
    (q : ℕ) (d : ℤ) (v : digs (n+1)) :
    intHigh k d M (rankFlag (n+1) q) (rankFlag (n+1) r) v = bitHeight k T q r d v := by
  simp only [intHigh,bit_base hl hh hn hy hm hc,bit_incidence hh,bitHeight]

theorem bit_tracks (hl : 6 ≤ k) (hk : k < 18) (hh : linked M T) (hn : 2 ≤ n)
    {d : ℤ} (hd : 0 < d) {Z : intRows (n+1)} (hz : normalized (scaleRows d Z))
    {D : Set (cube n)}
    (hg : ∀ x ∈ D, densityKK k x ≠ 0 →
      fits k (finish x) M ∧ rankAt (zeta k) (finish x) q ∧
        readsCut k (finish x) (rankFlag (n+1) r)) :
    tracks k D (scaleRows d Z)
      (scaleVec (6000000000*d) (fun i => bitHeight k T q r d (Z i))) := by
  intro x hx hD hK
  obtain ⟨hm,_,hc⟩ := hg _ hD hK
  have he (i) := bit_row hl hh hn hK hm hc q d (Z i)
  simp_rw [←he]
  rw [intHigh_rows k d hd]
  exact high_tracks hl hk hz M _ _ hg x hx hD hK

#print axioms bit_base
#print axioms bit_row
#print axioms bit_tracks
end
end PrimeGap37.ExtD
end
