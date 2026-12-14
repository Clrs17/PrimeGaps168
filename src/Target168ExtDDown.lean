-- Package D private aggregate `Target168ExtDDown`. Assembled from formal/ drafts by assemble.ps1;
-- aggregation order and dependencies follow .tools/target168-gateaudit-band/replayDown.ps1.
import Target168GateAuditPairBase
section


/-! target168_gateaudit_price.md §14. Tail counts of monotone
coordinates determine the true lower ideal of small subsets. -/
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

abbrev Maxima (n : ℕ) := Finset (SetN n)
def preValue (z : cube n) (t : ℕ) :=
  if t = 0 then (0:ℝ) else if h : t-1 < n then z ⟨t-1,h⟩ else 0
def stepValue (z : cube n) (t : ℕ) := preValue z (t+1) - preValue z t
def suffixCount (D : SetN n) (t : ℕ) := (D.filter (fun i => t ≤ i.val)).card
def dominated (D E : SetN n) : Bool :=
  decide (∀ t ∈ range n, suffixCount D t ≤ suffixCount E t)
def down (P : Maxima n) : Mask n := fun D =>
  decide (∃ E ∈ P, dominated D E = true)
def exhaustive (P : Maxima n) : Prop :=
  ∀ D ∈ (univ : SetN n).powerset, down P D = true ∨ down P Dᶜ = true
instance exhaustiveDec (P : Maxima n) : Decidable (exhaustive P) := by
  unfold exhaustive
  infer_instance
def holds (k : ℕ) (z : cube n) (P : Maxima n) := ∀ D ∈ P, small k z D

variable {z : cube n} {k : ℕ} {P : Maxima n}

theorem preValue_succ (z : cube n) (i : Fin n) : preValue z (i.val+1) = z i := by
  simp [preValue,i.isLt]

theorem step_pos (hm : Monotone z) (hp : ∀ i, 0 ≤ z i) (t : ℕ) (ht : t ∈ range n) :
    0 ≤ stepValue z t := by
  have ht' := mem_range.mp ht
  rw [stepValue,sub_nonneg,preValue_succ z (⟨t,ht'⟩ : Fin n)]
  by_cases h : t = 0
  · rw [preValue,ite_eq_left h]
    exact hp _
  rw [preValue,ite_eq_right h,dite_eq_left (by omega : t-1<n)]
  exact hm (show (⟨t-1,_⟩:Fin n) ≤ ⟨t,ht'⟩ from Nat.sub_le _ _)

theorem step_sum (z : cube n) (i : Fin n) :
    (∑ t ∈ range n, if t ≤ i.val then stepValue z t else 0) = z i := by
  have he : (range n).filter (fun t => t ≤ i.val) = range (i.val+1) := by
    ext t
    simp only [mem_filter,mem_range]
    omega
  rw [←sum_filter,he]
  unfold stepValue
  rw [sum_range_sub,preValue_succ]
  simp [preValue]

theorem suffix_formula (z : cube n) (D : SetN n) :
    total z D = ∑ t ∈ range n, (suffixCount D t:ℝ) * stepValue z t := by
  have he (t : ℕ) : (suffixCount D t:ℝ) * stepValue z t =
      ∑ i ∈ D, if t ≤ i.val then stepValue z t else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,suffixCount]
  simp_rw [he]
  rw [sum_comm]
  exact (sum_congr rfl (fun i _ => step_sum z i)).symm

theorem dominated_small (hm : Monotone z) (hp : ∀ i, 0 ≤ z i)
    {D E : SetN n} (he : dominated D E = true) (hs : small k z E) : small k z D := by
  unfold small at *
  rw [suffix_formula] at hs ⊢
  simp only [dominated,decide_eq_true_eq] at he
  exact lt_of_le_of_lt (sum_le_sum (fun t ht =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast he t ht) (step_pos hm hp t ht))) hs

theorem down_small (hm : Monotone z) (hp : ∀ i, 0 ≤ z i)
    (hs : holds k z P) {D : SetN n} (hd : down P D = true) : small k z D := by
  simp only [down,decide_eq_true_eq] at hd
  obtain ⟨E,hE,he⟩ := hd
  exact dominated_small hm hp he (hs E hE)

theorem total_down (hk : k < 18) (hm : Monotone z) (ht : ∑ i, z i = 1)
    (hs : support k z) (hp : holds k z P) (hc : exhaustive P) : fits k z (down P) := by
  have hn (i : Fin n) : 0 ≤ z i := (margins hk).low.1.le.trans (hs.1 i)
  intro D
  refine ⟨fun h => ?_,down_small hm hn hp⟩
  exact (hc D (mem_powerset.mpr (subset_univ _))).resolve_right
    (fun hd => (small_compl hk ht hs D).mp h (down_small hm hn hp hd))

theorem small_branch (hm : ∑ i, z i = 1) (hs : support k z) (D E : SetN n) (he : Dᶜ = E) :
    small k z D ∨ small k z E := by
  rcases hs.2 D (mem_powerset.mpr (subset_univ _)) with h | h
  · exact Or.inl h
  right
  rw [←he,small]
  linarith [total_compl hm D]

theorem total_display (z : cube n) (D : SetN n) :
    total z D = ∑ i, if i ∈ D then z i else 0 := by
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,total]

#print axioms preValue_succ
#print axioms step_pos
#print axioms step_sum
#print axioms suffix_formula
#print axioms dominated_small
#print axioms down_small
#print axioms total_down
#print axioms small_branch
#print axioms total_display
end
end PrimeGap37.ExtD
end
section


/-! research/dhl37/target168_gateaudit_price.md §14. The bit evaluator
is bijective on the original subsets. Encoding changes no term in the
ordered R,U sums or the inversion formula. -/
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


def unpackSet (n m : ℕ) : SetN n := univ.filter fun i => m.testBit i.val

theorem unpack_mem (m : ℕ) (i : Fin n) :
    i ∈ unpackSet n m ↔ m.testBit i.val = true := by
  simp [unpackSet]

theorem unpack_bijective (n : ℕ) :
    Function.Bijective (fun m : Fin (2^n) => unpackSet n m.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [SetN,Fintype.card_finset]⟩
  intro u v he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have e := Finset.ext_iff.mp he (⟨i,hi⟩ : Fin n)
    simp only [unpack_mem] at e
    change u.val.testBit i = true ↔ v.val.testBit i = true at e
    exact Bool.eq_iff_iff.mpr e
  have h : 2^n ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (u.isLt.trans_le h),Nat.testBit_lt_two_pow (v.isLt.trans_le h)]

theorem unpack_xor (m : ℕ) :
    unpackSet n (m ^^^ (2^n-1)) = (unpackSet n m)ᶜ := by
  ext i
  rw [unpack_mem,mem_compl,unpack_mem,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    decide_eq_true i.isLt]
  cases m.testBit i.val <;> decide

theorem unpack_remove (m : ℕ) (i : Fin n) (hi : m.testBit i.val = true) :
    unpackSet n (m ^^^ 2^i.val) = (unpackSet n m).erase i := by
  ext j
  rw [unpack_mem,mem_erase,unpack_mem,Nat.testBit_xor]
  by_cases h : j = i
  · subst j
    simp [hi]
  have hv : i.val ≠ j.val := fun he => h (Fin.ext he.symm)
  rw [Nat.testBit_two_pow_of_ne hv]
  simp [h]

theorem unpack_sum {B : Type} [AddCommMonoid B] (f : SetN n → B) :
    (∑ D ∈ (univ : SetN n).powerset, f D) = ∑ m ∈ range (2^n), f (unpackSet n m) := by
  have he : (univ : SetN n).powerset = univ := by
    ext D
    simp
  rw [he,Finset.sum_range]
  exact (Equiv.sum_comp (Equiv.ofBijective _ (unpack_bijective n)) f).symm

def testTo (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => p m && testTo p m

def oneTo (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | m+1 => p m || oneTo p m

def foldTo {B : Type} [AddCommMonoid B] (f : ℕ → B) : ℕ → B
  | 0 => 0
  | m+1 => foldTo f m + f m

theorem testTo_iff (p : ℕ → Bool) (m : ℕ) :
    testTo p m = true ↔ ∀ i ∈ range m, p i = true := by
  induction m with
  | zero => simp [testTo]
  | succ m ih => simp [testTo,range_add_one,ih]

theorem oneTo_iff (p : ℕ → Bool) (m : ℕ) :
    oneTo p m = true ↔ ∃ i ∈ range m, p i = true := by
  induction m with
  | zero => simp [oneTo]
  | succ m ih => simp [oneTo,range_add_one,ih]

theorem foldTo_eq {B : Type} [AddCommMonoid B] (f : ℕ → B) (m : ℕ) :
    foldTo f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [foldTo]
  | succ m ih => rw [foldTo,sum_range_succ,ih]

#print axioms unpack_mem
#print axioms unpack_bijective
#print axioms unpack_xor
#print axioms unpack_remove
#print axioms unpack_sum
#print axioms testTo_iff
#print axioms oneTo_iff
#print axioms foldTo_eq
end
end PrimeGap37.ExtD
end
section


/-! research/dhl37/target168_gateaudit_price.md §14. The same
complementary-pair proof using suffix counts on bounded bit words. -/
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


def digitSuffix (n m t : ℕ) := foldTo
  (fun i => if t ≤ i ∧ m.testBit i = true then 1 else 0 : ℕ → ℕ) n
def digitBelow (n m e : ℕ) := testTo
  (fun t => decide (digitSuffix n m t ≤ digitSuffix n e t)) n
def digitMask (n : ℕ) (P : List ℕ) (m : ℕ) := P.any (digitBelow n m)
def digitCover (n : ℕ) (P : List ℕ) := testTo
  (fun m => digitMask n P m || digitMask n P (m ^^^ (2^n-1))) (2^n)
def maximaOf (n : ℕ) (P : List ℕ) : Maxima n := (P.map (unpackSet n)).toFinset

theorem digit_suffix (n m t : ℕ) :
    suffixCount (unpackSet n m) t = digitSuffix n m t := by
  unfold digitSuffix suffixCount
  rw [foldTo_eq,Finset.sum_range]
  have he : ((unpackSet n m).filter fun i => t ≤ i.val) =
       univ.filter (fun i : Fin n => t ≤ i.val ∧ m.testBit i.val = true) := by
    ext i
    simp [unpack_mem,and_comm]
  rw [he,←sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

theorem digit_card (n m : ℕ) : (unpackSet n m).card = digitSuffix n m 0 := by
  simp [←digit_suffix,suffixCount]

theorem digit_dominated (n m e : ℕ) :
    dominated (unpackSet n m) (unpackSet n e) = digitBelow n m e := by
  apply Bool.eq_iff_iff.mpr
  simp only [dominated,digitBelow,decide_eq_true_eq,testTo_iff,digit_suffix]

theorem digit_down (n m : ℕ) (P : List ℕ) :
    down (maximaOf n P) (unpackSet n m) = digitMask n P m := by
  apply Bool.eq_iff_iff.mpr
  simp only [down,maximaOf,digitMask,decide_eq_true_eq,List.mem_toFinset,List.mem_map,List.any_eq_true]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,h⟩
    exact ⟨e,he,(digit_dominated _ _ _).symm.trans h⟩
  rintro ⟨e,he,h⟩
  exact ⟨_,⟨e,he,rfl⟩,(digit_dominated _ _ _).trans h⟩

theorem exhaustive_digital {P : Maxima n} (Q : List ℕ) (he : maximaOf n Q = P)
    (h : digitCover n Q = true) : exhaustive P := by
  subst P
  intro D _
  obtain ⟨m,rfl⟩ := (unpack_bijective n).2 D
  rw [←unpack_xor,digit_down,digit_down]
  exact Bool.or_eq_true_iff.mp ((testTo_iff _ _).mp h m.val (mem_range.mpr m.isLt))

#print axioms digit_suffix
#print axioms digit_card
#print axioms digit_dominated
#print axioms digit_down
#print axioms exhaustive_digital
end
end PrimeGap37.ExtD
end
section


/-! research/dhl37/target168_gateaudit_price.md §19. Verify each
truth word against the original maximum sets, bit by bit. -/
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


def linked (M : Mask n) (T : ℕ) := ∀ m < 2^n, M (unpackSet n m) = T.testBit m
def digitLink (n : ℕ) (P : List ℕ) (T : ℕ) :=
  testTo (fun m => digitMask n P m == T.testBit m) (2^n)
def digitTotal (n T : ℕ) :=
  testTo (fun m => T.testBit m || T.testBit (m ^^^ (2^n-1))) (2^n)

theorem link_verified {P : Maxima n} (Q : List ℕ) (he : maximaOf n Q = P)
    (T : ℕ) (h : digitLink n Q T = true) : linked (down P) T := by
  subst P
  intro m hm
  rw [digit_down]
  exact eq_of_beq ((testTo_iff _ _).mp h m (mem_range.mpr hm))

theorem link_complete {P : Maxima n} {T : ℕ} (he : linked (down P) T)
    (h : digitTotal n T = true) : exhaustive P := by
  intro D _
  obtain ⟨m,rfl⟩ := (unpack_bijective n).2 D
  have h' : m.val ^^^ (2^n-1) < 2^n :=
    Nat.xor_lt_two_pow m.isLt (Nat.sub_lt (by positivity) (by decide))
  rw [←unpack_xor,he _ m.isLt,he _ h']
  exact Bool.or_eq_true_iff.mp ((testTo_iff _ _).mp h m.val (mem_range.mpr m.isLt))

theorem link_erased {M : Mask n} {T m : ℕ} (he : linked M T) (hm : m < 2^n)
    (i : Fin n) (hi : m.testBit i.val = true) :
    M ((unpackSet n m).erase i) = T.testBit (m ^^^ 2^i.val) := by
  rw [←unpack_remove m i hi]
  exact he _ (Nat.xor_lt_two_pow hm (Nat.pow_lt_pow_right (by decide) i.isLt))

theorem link_sum {M : Mask n} {T : ℕ} {f : SetN n → ℤ} {g : ℕ → ℤ}
    (he : linked M T) (h : ∀ m < 2^n, M (unpackSet n m) = T.testBit m →
      f (unpackSet n m) = g m) :
    (∑ D ∈ (univ : SetN n).powerset, f D) = foldTo g (2^n) := by
  rw [unpack_sum,foldTo_eq]
  exact sum_congr rfl fun m hm => h m (mem_range.mp hm) (he m (mem_range.mp hm))

#print axioms link_verified
#print axioms link_complete
#print axioms link_erased
#print axioms link_sum
end
end PrimeGap37.ExtD
end
section


/-! target168_gateaudit_price.md §15. The rank tests for zeta,
the selector cut, and the R singleton cut are exhaustive on the
literal ordered simplex, even before removing the cut planes. -/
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


def rankFlag (n j : ℕ) : Flag n := fun i => decide (i.val < j)
def rankAt (t : ℝ) (z : cube n) (j : ℕ) := reads t z (rankFlag n j)

theorem rank_iff (t : ℝ) (z : cube n) (j : ℕ) :
    rankAt t z j ↔ ∀ i, z i < t ↔ i.val < j := by
  simp only [rankAt,reads,rankFlag,decide_eq_true_eq]

theorem rank_exists (t : ℝ) {z : cube n} (hz : Monotone z) :
    ∃ j ∈ range (n+1), rankAt t z j := by
  let F := univ.filter (fun i => t ≤ z i)
  by_cases he : F.Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image F (fun i => i.val) he
    have hi' : t ≤ z i := (mem_filter.mp hi).2
    refine ⟨i.val,mem_range.mpr (by omega),(rank_iff _ _ _).mpr ?_⟩
    intro r
    refine ⟨fun h => ?_,fun h => ?_⟩
    · apply lt_of_not_ge
      intro hn
      exact h.not_ge (hi'.trans (hz hn))
    apply lt_of_not_ge
    intro hn
    exact h.not_ge (hmin r (mem_filter.mpr ⟨mem_univ _,hn⟩))
  refine ⟨n,mem_range.mpr (Nat.lt_succ_self _),(rank_iff _ _ _).mpr ?_⟩
  exact fun i => ⟨fun _ => i.isLt,
    fun _ => lt_of_not_ge (fun h => he ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)⟩

#print axioms rank_iff
#print axioms rank_exists
end
end PrimeGap37.ExtD
end
