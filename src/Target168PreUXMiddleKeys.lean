import Target168PreUXWordSW
import Target168PreUXColumnDelta

/-! Actual finite middle boxes and chosen physical coefficient.
The key and every witness precede the colour and actual modulus. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open Helmert.Box (Owner)
variable {x R m n d j k : ℕ} {T : Test} {i : Owner}

abbrev Slot := (Σ _ : ℕ, List ℕ) × ℕ
abbrev MiddleKey := Slot × Slot

def slots (x R : ℕ) : Finset Slot :=
  ((range 12).sigma (words (cap R x))) ×ˢ (range (cap R x))
def wholeKeys (x R : ℕ) : Finset MiddleKey := slots x R ×ˢ slots x R
def slotValue (x R : ℕ) (s : Slot) := axis (normRun x R s.1.2) R x s.2
def cellValue (x R : ℕ) (s : MiddleKey) :=
  conv (slotValue x R s.1) (slotValue x R s.2)

def LiveMiddle (T : Test) (i : Owner) (x R : ℕ) (s : MiddleKey) (m d : ℕ) : Prop :=
  m ∈ ExtY.interval i x ∧ Squarefree m ∧ d ∈ m.divisors ∧
    slotValue x R s.1 d ≠ 0 ∧ slotValue x R s.2 (m/d) ≠ 0 ∧
    middleEntry T x d (m/d) ≠ 0
def liveKeys (T : Test) (i : Owner) (x R : ℕ) : Finset MiddleKey :=
  (wholeKeys x R).filter fun s => ∃ m d, LiveMiddle T i x R s m d

def midCoeff (T : Test) (i : Owner) (x R : ℕ) (s : MiddleKey) : ℝ :=
  if h : ∃ m d, LiveMiddle T i x R s m d then
    middleEntry T x h.choose_spec.choose (h.choose / h.choose_spec.choose) else 0

def midGroup (T : Test) (i : Owner) (x R n : ℕ) :=
  ∑ s ∈ liveKeys T i x R, midCoeff T i x R s * cellValue x R s n

theorem live_count (T : Test) (i : Owner) (x R : ℕ) :
    (liveKeys T i x R).card ≤ (12*(cap R x)^12)^2 := by
  have hc : (slots x R).card ≤ 12*(cap R x)^12 := by
    have h1 : 1 ≤ cap R x := by unfold cap; omega
    rw [slots,card_product,card_sigma,card_range]
    simp only [words_card]
    refine (Nat.mul_le_mul_right _ (sum_le_sum (s:=range 12)
      (f:=fun s => cap R x ^ s) (g:=fun _ => cap R x ^ 11)
      (fun s h => Nat.pow_le_pow_right h1 (by have := mem_range.mp h; omega)))).trans ?_
    simp [pow_succ,mul_assoc]
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [wholeKeys,card_product,sq]
  exact Nat.mul_le_mul hc hc

theorem live_witness {s : MiddleKey} (h : s ∈ liveKeys T i x R) :
    ∃ m d, LiveMiddle T i x R s m d ∧ midCoeff T i x R s = middleEntry T x d (m/d) := by
  have he := (mem_filter.mp h).2
  exact ⟨he.choose,he.choose_spec.choose,he.choose_spec.choose_spec,
    by rw [midCoeff,dite_eq_left he]⟩

theorem slot_mem {s : Slot} (h : slotValue x R s m ≠ 0) :
    m ∈ slab R x s.2 ∧ normRun x R s.1.2 m ≠ 0 := by
  rw [slotValue,axis] at h
  split at h
  · exact ⟨by assumption,h⟩
  exact (h rfl).elim

theorem live_ranges (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ R, ∀ s ∈ liveKeys T i x R, ∃ y z,
      y ∈ slab R x s.1.2 ∧ z ∈ slab R x s.2.2 ∧ y*z ∈ ExtY.interval i x ∧
      target T x ≤ y ∧ target T x ≤ z ∧
      s.1.1.2 ≠ [] ∧ s.2.1.2 ≠ [] := by
  filter_upwards [middle_scale hl i,eventually_gt_atTop 1] with x hm hx
  intro R s hs
  obtain ⟨m,d,⟨h1,_,h3,h4,h5,h6⟩,_⟩ := live_witness hs
  obtain ⟨_,hd,he,_⟩ := hm m h1 d h3 h6
  have h1' : (1:ℝ) < target T x := Real.one_lt_rpow (by exact_mod_cast hx)
    (by linarith [(height_range hl).1])
  exact ⟨d,m/d,(slot_mem h4).1,(slot_mem h5).1,by rwa [Nat.mul_div_cancel'
    (Nat.mem_divisors.mp h3).1],hd,he,
    no_empty_run (by exact_mod_cast h1'.trans_le hd) (slot_mem h4).2,
    no_empty_run (by exact_mod_cast h1'.trans_le he) (slot_mem h5).2⟩

theorem slots_mass (R : ℕ) (hm : m ∈ Icc 1 (2*x)) :
    ∑ s ∈ slots x R, slotValue x R s m = wordMass x R m := by
  rw [slots,sum_product,sum_sigma,normalized_mass]
  refine sum_congr rfl fun r _ => sum_congr rfl fun l _ => ?_
  rw [sum_eq_single_of_mem _ (mem_cap R hm)]
  · simp [slotValue,axis,slab,hm]
  intro b _ hb
  simp [slotValue,axis,slab,Ne.symm hb]

theorem whole_mass (R : ℕ) (hm : 0 < m) (hu : m ≤ 2*x) (hd : d ∈ m.divisors) :
    ∑ s ∈ wholeKeys x R, slotValue x R s.1 d * slotValue x R s.2 (m/d) =
      wordMass x R d * wordMass x R (m/d) := by
  have hd' := (Nat.mem_divisors.mp hd).1
  have he := Nat.div_dvd_of_dvd hd'
  rw [wholeKeys,sum_product,←slots_mass R (mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos hd' hm,(Nat.le_of_dvd hm hd').trans hu⟩),
    ←slots_mass R (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos he hm,(Nat.le_of_dvd hm he).trans hu⟩)]
  rw [sum_mul]
  simp only [mul_sum]

#print axioms live_count
#print axioms live_witness
#print axioms live_ranges
#print axioms slots_mass
#print axioms whole_mass
end PrimeGap37.PreUX
