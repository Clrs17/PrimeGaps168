import Target168HelmCertReplayReceipt

section


/-! target168_helmcert_audit.md §14.1. The untruncated tables are
labelled with positive indices. Both physical cutoffs use the same
integer level test, and the underlying owner box always has 5904 slots. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Extra (Wide)
open Bridge (Tables)
open FullTail (LowIndex HighIndex)
open PrimeGap37.HelmHighLoss (packet_loss)

def allLow : Finset Tag := univ.image Frequency.tag
def Z₀ (t : Tables) : Wide → ℝ := synthesis allLow (Bridge.z t)
def Z (t : Tables) : Wide → ℝ := synthesis Band.space (Bridge.z t)
def W (t : Tables) : Wide → ℝ := synthesis Band.space (Band.coeff t.b t.chi)
def X₀ (t : Tables) : Wide → ℝ := synthesis Extra.base (Bridge.upper t)

theorem low_subset : Band.space ⊆ allLow := filter_subset _ _
theorem high_subset : Extra.kept ⊆ Extra.base := filter_subset _ _

theorem all_valid {j : Tag} (hj : ∀ i, 0 < j i ∧ j i < 5904) :
    valid 5904 (37*5904) j := by
  refine ⟨hj,?_⟩
  have he := sum_le_sum (s:=univ) (f:=j) (g:=fun _ => (5904:ℕ)) fun i _ => (hj i).2.le
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using he

private theorem low_set (s : Finset Frequency.Multi) (j : Tag) (hj : j ∈ s.image Frequency.tag) : valid 5904 (37*5904) j := by
  rw [mem_image] at hj
  obtain ⟨a,_,rfl⟩ := hj
  apply all_valid
  intro i
  exact ⟨Nat.succ_pos _,lt_trans (Nat.succ_lt_succ (a i).isLt) (by norm_num : 2952 < 5904)⟩

theorem low_valid : ∀ j ∈ allLow, valid 5904 (37*5904) j := low_set univ

private theorem high_set (s : Finset Extra.Tuple) (j : Tag)
    (hj : j ∈ (s.image Extra.asTag).filter Extra.single) : valid 5904 (37*5904) j := by
  rw [mem_filter,mem_image] at hj
  obtain ⟨⟨a,_,rfl⟩,_⟩ := hj
  exact all_valid (fun i => ⟨Nat.succ_pos _,Nat.succ_lt_succ (a i).isLt⟩)

theorem high_valid : ∀ j ∈ Extra.base, valid 5904 (37*5904) j := high_set univ

theorem low_inj : Function.Injective Frequency.tag :=
  fun _ _ e => funext fun i => Fin.ext (Nat.succ.inj (congrFun e i))

theorem high_inj : Function.Injective Extra.asTag :=
  fun _ _ e => funext fun i => Fin.ext (Nat.succ.inj (congrFun e i))

theorem removed_low (t : Tables) :
    (∑ x, (Z₀ t x - Z t x)^2) = ∑ j ∈ allLow \ Band.space, (Bridge.z t j)^2 := by
  rw [sum_sdiff_eq_sub low_subset]
  exact packet_loss _ low_valid low_subset

theorem removed_high (t : Tables) :
    (∑ x, (X₀ t x - Bridge.X t x)^2) =
      ∑ j ∈ Extra.base \ Extra.kept, (Bridge.upper t j)^2 := by
  rw [sum_sdiff_eq_sub high_subset]
  exact packet_loss _ high_valid high_subset

theorem low_power (j : Frequency.Multi) :
    Bridge.argument (Frequency.tag j) = Frequency.physical j := by
  rw [Bridge.argument,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,←Nat.cast_sum]
  rfl

theorem high_power (j : Extra.Tuple) :
    FullTail.power j ≤ 0.49999 ↔ Band.level (Extra.asTag j) ≤ 14810 := by
  have he : FullTail.power j =
      Bridge.H * (((Band.level (Extra.asTag j)):ℝ)+37) := by
    unfold FullTail.power Band.level Extra.asTag Bridge.H
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      Nat.cast_add,Nat.cast_sum,Nat.cast_ofNat]
    ring
  rw [he]
  exact actual_cut_index _

theorem low_cut {j : Frequency.Multi} (hj : 14810 < Band.level (Frequency.tag j)) :
    0.49999 < Frequency.physical j :=
  lt_of_not_ge (fun h => hj.not_ge ((Frequency.physical_cut j).mp h))

theorem high_cut {j : Extra.Tuple} (hj : 14810 < Band.level (Extra.asTag j)) :
    0.49999 < FullTail.power j :=
  lt_of_not_ge (fun h => hj.not_ge ((high_power j).mp h))

theorem Y_decomp (t : Tables) (x : Wide) :
    Bridge.Y t x = 1.01811921 * Z t x + W t x := by
  rw [Bridge.Y,Z,W,synthesis,synthesis,synthesis,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Band.combined,add_mul,mul_assoc]

theorem energyY_le (t : Tables) (h : Band.Data (Bridge.z t) t.b t.chi) :
    energyY t ≤ 0.001117510922 := by
  unfold energyY Bridge.Y
  rw [Extra.old_energy]
  exact Band.full_gram h

theorem energyX_eq (t : Tables) :
    energyX t = ∑ j ∈ Extra.kept, (Bridge.upper t j)^2 :=
  synthesis_energy Extra.kept Extra.kept_valid _

#print axioms low_subset
#print axioms high_subset
#print axioms all_valid
#print axioms low_valid
#print axioms high_valid
#print axioms low_inj
#print axioms high_inj
#print axioms removed_low
#print axioms removed_high
#print axioms low_power
#print axioms high_power
#print axioms low_cut
#print axioms high_cut
#print axioms Y_decomp
#print axioms energyY_le
#print axioms energyX_eq
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §14.1. Removal of the actual labels
from the two positive-index tables. The only row norm hypotheses are
on the stored dyadics and not on a freely chosen profile. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Bridge (Tables)
open FullTail (LowIndex HighIndex)
open Frequency (Multi)

def pulses (t : Tables) (g : Fin 16) (m : Fin 32) := (t.pulse g m:ℝ)/2^1074
def amplitude (t : Tables) (i : LowIndex) : ℂ := Bridge.dyadic (t.weight i) 1074
def carrier (t : Tables) (i : LowIndex) (k : Frequency.Label) : ℂ :=
  Bridge.dyadic (t.labels i (k.val+1)) 27

structure Rows (t : Tables) : Prop where
  low : ∀ i, ∑ k, ‖carrier t i k‖^2 ≤ 1
  price : ∑ i, ‖amplitude t i‖ * ∑ m, |pulses t (t.group i) m| ≤ 42.518
  high : ∀ i, ∑ k, ‖Extra.low (Bridge.lowCarrier t i) k‖^2 ≤ 1
  positive : ∀ i, 0 < FullTail.size (Bridge.highCarrier t i)
  highPrice : ∑ i, FullTail.size (Bridge.highCarrier t i) ≤ 0.940

def lowError (t : Tables) (j : Multi) : ℝ :=
  (∑ i, FullTail.lowScale (pulses t) t.group (amplitude t) i j *
    Frequency.carrier (carrier t i) j).re
def highError (t : Tables) (j : Extra.Tuple) : ℝ :=
  FullTail.multiplier j * (∑ i, Extra.row (Bridge.lowCarrier t i) (Bridge.highCarrier t i) j).re

theorem label_table (t : Tables) (i : LowIndex) (j : Multi) (k : Box.Owner) :
    Bridge.coefficient t i (Frequency.tag j k) = carrier t i (j k) := by
  have h : Frequency.tag j k < 2952 := Nat.succ_lt_succ (j k).isLt
  rw [Bridge.coefficient,ite_eq_left h]
  rfl

theorem lowError_eq (t : Tables) (j : Multi) (hj : 14810 < Band.level (Frequency.tag j)) :
    Bridge.z t (Frequency.tag j) = lowError t j := by
  simp only [Bridge.z,low_power,label_table,lowError,FullTail.lowScale,
    ite_eq_left (low_cut (j:=j) hj),Frequency.carrier]
  rfl

theorem highError_eq (t : Tables) (j : Extra.Tuple)
    (hj : 14810 < Band.level (Extra.asTag j)) :
    Bridge.upper t (Extra.asTag j) = highError t j := by
  rw [Bridge.upper_row,highError,FullTail.multiplier,ite_eq_left (high_cut (j:=j) hj)]

private theorem removed_eq {ι : Type} {f : ι → Tag} {g : ι → ℝ} {c : Tag → ℝ}
    (s : Finset Tag) (he : ∀ i, 14810 < Band.level (f i) → c (f i) = g i) :
    ∀ i, f i ∈ s \ s.filter (fun k => Band.level k ≤ 14810) → c (f i) = g i :=
  fun i h => he i (lt_of_not_ge fun ht =>
    (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,ht⟩))

private theorem extend_sq {ι : Type} [Fintype ι] {s : Finset Tag}
    (f : ι → Tag) (hf : Function.Injective f) (hs : s ⊆ univ.image f)
    (c : Tag → ℝ) (g : ι → ℝ) (he : ∀ i, f i ∈ s → c (f i) = g i) :
    ∑ j ∈ s, (c j)^2 ≤ ∑ i, (g i)^2 := by
  let a := univ.filter fun i => f i ∈ s
  have ht : a.image f = s := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp hi).2
    intro hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp (hs hj)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  calc
    _ = ∑ i ∈ a, (c (f i))^2 := by rw [←ht,sum_image hf.injOn]
    _ = ∑ i ∈ a, (g i)^2 := sum_congr rfl fun i hi => by rw [he i (mem_filter.mp hi).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem low_error (t : Tables) (h : Rows t) :
    ∑ x, (Z₀ t x - Z t x)^2 ≤ (42.518 * 0.0000000137)^2 := by
  rw [removed_low]
  refine (extend_sq Frequency.tag low_inj sdiff_subset (Bridge.z t) (lowError t)
    (removed_eq allLow (lowError_eq t))).trans ?_
  exact FullTail.low_tail _ _ _ _ h.low h.price

theorem high_error (t : Tables) (h : Rows t) :
    ∑ x, (X₀ t x - Bridge.X t x)^2 ≤ (0.000000376 : ℝ)^2 := by
  rw [removed_high]
  have hs : Extra.base \ Extra.kept ⊆ univ.image Extra.asTag :=
    sdiff_subset.trans (filter_subset _ _)
  refine (extend_sq Extra.asTag high_inj hs (Bridge.upper t) (highError t)
    (removed_eq Extra.base (highError_eq t))).trans ?_
  exact FullTail.high_tail _ _ h.high h.positive h.highPrice

#print axioms label_table
#print axioms lowError_eq
#print axioms highError_eq
#print axioms low_error
#print axioms high_error
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §14.2. Numeric interface at the actual
F3 cells and the two stored tables. The finite input enclosures are
separate obligations, including the 98-row loss and the two Gram sums. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Bridge (Tables)

def mixZ₀ (t : Tables) := ∑ x, originalCell x * Z₀ t x
def mixW (t : Tables) := ∑ x, originalCell x * W t x
def mixX₀ (t : Tables) := ∑ x, originalCell x * X₀ t x

structure Numbers (t : Tables) : Prop where
  rows : Rows t
  original : Receipt.original ≤ 1.000001490586118
  z : 0.00111640522 ≤ mixZ₀ t
  w : 0.0000171581713 ≤ mixW t
  x : 0.00043735056 ≤ mixX₀ t
  low : Band.Data (Bridge.z t) t.b t.chi
  high : ∑ j ∈ Extra.base, (Bridge.upper t j)^2 ≤ 0.00043673553

theorem high_norm (t : Tables) (h : Numbers t) : energyX t ≤ 0.00043673553 := by
  rw [energyX_eq]
  exact (sum_le_sum_of_subset_of_nonneg high_subset fun _ _ _ => sq_nonneg _).trans h.high

theorem low_drop (t : Tables) (h : Numbers t) :
    mixZ₀ t - ∑ x, originalCell x * Z t x ≤ 1.000001*(42.518*0.0000000137) := by
  have he := sum_mul_sq_le_sq_mul_sq univ originalCell (fun x => Z₀ t x - Z t x)
  have hf : ∑ x, originalCell x ^ 2 ≤ 1.000001^2 :=
    originalCell_norm.trans (h.original.trans (by norm_num))
  have hb := he.trans (mul_le_mul hf (low_error t h.rows)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  simp only [mul_sub,sum_sub_distrib] at hb
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow]
  exact hb

theorem high_drop (t : Tables) (h : Numbers t) :
    mixX₀ t - mixX t ≤ 0.000000376001 := by
  have he := sum_mul_sq_le_sq_mul_sq univ originalCell (fun x => X₀ t x - Bridge.X t x)
  have hf : ∑ x, originalCell x ^ 2 ≤ 1.000001^2 :=
    originalCell_norm.trans (h.original.trans (by norm_num))
  have hb := he.trans (mul_le_mul hf (high_error t h.rows)
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  simp only [mul_sub,sum_sub_distrib] at hb
  exact le_of_sq_le_sq (hb.trans (by norm_num)) (by norm_num)

theorem low_mixed (t : Tables) (h : Numbers t) : 0.001153198719 ≤ mixY t := by
  have he : mixY t = 1.01811921*(∑ x, originalCell x * Z t x) + mixW t := by
    rw [mixY,mixW,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Y_decomp,mul_add,mul_left_comm]
  rw [he]
  linarith only [low_drop t h,h.z,h.w]

theorem high_mixed (t : Tables) (h : Numbers t) : 0.000436974559 ≤ mixX t := by
  linarith only [high_drop t h,h.x]

theorem low_credit (t : Tables) (h : Numbers t) (hl : lostY t ≤ 0.000028597656) :
    0.0011317361879893375720989592 ≤
      2*1.00634458*(mixY t - lostY t) - 1.00634458^2*energyY t := by
  linarith only [low_mixed t h,hl,energyY_le t h.low]

theorem high_credit (t : Tables) (h : Numbers t) (hh : lostX t ≤ 0.000034474654372) :
    0.000370948004220194970474432 ≤
      2*0.92161016*(mixX t - lostX t) - 0.92161016^2*energyX t := by
  linarith only [high_mixed t h,hh,high_norm t h]

theorem gain (t : Tables) (h : Numbers t)
    (hl : lostY t ≤ 0.000028597656) (hh : lostX t ≤ 0.000034474654372) :
    0.00150268419220953254 < after - Partition.integral t := by
  rw [credit_eq]
  linarith only [low_credit t h hl,high_credit t h hh]

#print axioms high_norm
#print axioms low_drop
#print axioms high_drop
#print axioms low_mixed
#print axioms high_mixed
#print axioms low_credit
#print axioms high_credit
#print axioms gain
end
end PrimeGap37.Helmert.Receipt

end
