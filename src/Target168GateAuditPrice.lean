import Target168GateAuditPhysical
import Target168RoughOverlap
section



/-! Prices in target168_rough_base.md §3, on the physical millionth grid.
    The price table of the frozen trial is used in difference form. The
    endpoint checker also verifies that this reconstructs every raw entry.
    No monotonicity test on a floating approximation is used. -/
namespace PrimeGap37.RoughPrice
open Finset
open RoughWitness (priceNumerator errorNumerator levelNumerator)
open RoughFlag (first cutoff side out)
noncomputable section

/-- Endpoint differences in units 2^(-28). -/
def dropAt (k : ℕ) : ℕ :=
  if h : k < 1446 then
    if g : k + 1 < 1446 then
      (priceNumerator ⟨k,h⟩ - priceNumerator ⟨k+1,g⟩).toNat
    else (priceNumerator ⟨k,h⟩ - 1).toNat + 1
  else 0

def units (j : ℕ) : ℕ := ∑ k ∈ (range 1446).filter (j ≤ ·), dropAt k

theorem antitone_units : Antitone units := by
  intro i j h
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1,h.trans (mem_filter.mp hk).2⟩
  · exact fun _ _ _ => Nat.zero_le _

theorem units_pos (j : ℕ) (hj : j < 1446) : 0 < units j := by
  have he : 1445 ∈ (range 1446).filter (j ≤ ·) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  have hl : 0 < dropAt 1445 := by
    unfold dropAt
    rw [dite_eq_left (by omega),dite_eq_right (by omega)]
    exact Nat.succ_pos _
  exact hl.trans_le (single_le_sum (f:=dropAt) (fun _ _ => Nat.zero_le _) he)

theorem beyond (j : ℕ) (hj : 1446 ≤ j) : units j = 0 := by
  have h : (range 1446).filter (j ≤ ·) = ∅ := by
    ext k
    simp only [mem_filter,mem_range,notMem_empty,iff_false]
    omega
  rw [units,h,sum_empty]

/-- Exactly the 18 paid sections, including the initial prime comparison.
    The final ordinary direction has budget 0.763 and no paid section. -/
def rawT (i : ℕ) : ℕ :=
  if h : i < 18 then (levelNumerator ⟨i,h⟩).toNat else 0

def rawB (i : ℕ) : ℕ :=
  if h : i < 19 then (errorNumerator ⟨i,h⟩).toNat else 0

def sectionT (i : ℕ) : ℕ := (range (i+1)).sup rawT

def boundB (i : ℕ) : ℝ := ((range i).sup (fun k => rawB (k+1)) : ℕ) / (10:ℝ)^8

theorem monoT : Monotone sectionT := by
  intro i j hij
  exact sup_mono (range_mono (Nat.succ_le_succ hij))

theorem monoB : Monotone boundB := by
  intro i j hij
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (sup_mono (f:=fun k => rawB (k+1)) (range_mono hij))

theorem firstBound : boundB 0 = 0 := by simp [boundB]

def ticks (l y : ℕ) := cutoff units 262480 (sectionT l) y 20
def opening (l y : ℕ) : ℝ := (ticks l y : ℝ) / 2^28
def fee (y : ℕ) : ℝ :=
  ∑ l ∈ range 18, opening l y * (boundB (l+1)-boundB l)

theorem openings_dec (y : ℕ) : Antitone (fun l => opening l y) := by
  intro i j hij
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h : ticks j y ≤ ticks i y :=
    RoughFlag.cutoff_dec antitone_units (monoT hij)
  exact_mod_cast h

theorem openings_inc (l : ℕ) : Monotone (opening l) := by
  intro i j hij
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have h : ticks l i ≤ ticks l j := RoughFlag.cutoff_inc antitone_units hij
  exact_mod_cast h

theorem openings_pos (l y : ℕ) : 0 ≤ opening l y := by
  unfold opening
  positivity

theorem fee_nonneg (y : ℕ) : 0 ≤ fee y := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (openings_pos i y) (sub_nonneg.mpr (monoB (Nat.le_succ i)))

theorem fee_mono : Monotone fee := by
  intro u v huv
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (openings_inc i huv)
    (sub_nonneg.mpr (monoB (Nat.le_succ i)))

def inner (y : ℕ) : ℝ := 1 / (1 + fee y)
def auxCost : ℝ := 996000 / 208000 + 4000 / 89000
def outer (j : ℕ) : ℝ := -(auxCost * 2^28) / units j
/-- k is the rounded-up 10^(-5) position. -/
def physical (k : ℕ) : ℝ :=
  if k ≤ 26248 then inner (10*k) else outer ((k-26249)/2)

theorem inner_range (y : ℕ) : 0 < inner y ∧ inner y ≤ 1 := by
  have h := fee_nonneg y
  constructor
  · unfold inner
    positivity
  · exact (div_le_iff₀ (by linarith : 0 < 1+fee y)).mpr (by linarith)

theorem inner_dec : Antitone inner := by
  intro u v h
  exact one_div_le_one_div_of_le (by linarith [fee_nonneg u]) (by linarith [fee_mono h])

theorem outer_nonpos (j : ℕ) : outer j ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg
  · unfold auxCost
    norm_num
  · positivity

theorem outer_dec {i j : ℕ} (h : i ≤ j) (hj : j < 1446) : outer j ≤ outer i := by
  rw [outer,outer,neg_div,neg_div,neg_le_neg_iff]
  have hp : (0:ℝ) < units j := by exact_mod_cast units_pos j hj
  exact div_le_div_of_nonneg_left (by unfold auxCost; norm_num) hp
    (by exact_mod_cast antitone_units h)

theorem physical_dec {i j : ℕ} (h : i ≤ j) (hj : j ≤ 29140) :
    physical j ≤ physical i := by
  unfold physical
  by_cases hu : i ≤ 26248
  · rw [ite_eq_left hu]
    split
    · exact inner_dec (by omega)
    · exact (outer_nonpos _).trans (inner_range _).1.le
  · rw [ite_eq_right hu,ite_eq_right (by omega)]
    exact outer_dec (by omega) (by omega)

theorem physical_cap (j : ℕ) : physical j ≤ 1 := by
  unfold physical
  split
  · exact (inner_range _).2
  · exact (outer_nonpos _).trans zero_le_one

theorem known_overlap (y l j : ℕ) (hj : j < 1446)
    (ho : sectionT l < y + (262480+(j+1)*20)) :
    (∑ u ∈ range (units 0), side (ticks l y) u * out (units j) u) = 1 :=
  RoughFlag.paid_overlap antitone_units (by decide : 0 < 20) ho (units_pos j hj)

theorem actual_abel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : ℕ → E) (y : ℕ)
    (hl : ∀ k ≤ 18, RoughFlag.loss U k ≤ boundB k) :
    (∑ l ∈ range 18, opening l y * ‖RoughFlag.layer U l‖^2) ≤ fee y :=
  RoughFlag.price_abel U 18 (fun l => opening l y) boundB
    (fun i _ => openings_pos i y) (openings_dec y) firstBound hl

theorem actual_shrink (y : ℕ) :
    2 * inner y - inner y ^ 2 - fee y * inner y ^ 2 = inner y :=
  RoughFlag.price_shrink (fee_nonneg y)

#print axioms antitone_units
#print axioms units_pos
#print axioms beyond
#print axioms monoT
#print axioms monoB
#print axioms firstBound
#print axioms openings_dec
#print axioms openings_inc
#print axioms openings_pos
#print axioms fee_nonneg
#print axioms fee_mono
#print axioms inner_range
#print axioms inner_dec
#print axioms outer_nonpos
#print axioms outer_dec
#print axioms physical_dec
#print axioms physical_cap
#print axioms known_overlap
#print axioms actual_abel
#print axioms actual_shrink
end
end PrimeGap37.RoughPrice

end
section


/-! target168_rough_tail.md §3 and target168_rough_flag.md §2.
    The auxiliary square for the small failures lives on the whole integer
    progression.  No distribution assertion is used on the failed cells. -/
namespace PrimeGap37.RoughCompare
open Finset
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (Ret ownerRoot BR retained shift)
open GateAuditOrdinary (eraseValue physical cell sieve erasedSieve aux)
open RoughWitness (trial)
open scoped Classical
noncomputable section

variable {x W b n : ℕ} {i : Owner}

def threshold (l : Fin 45) := 0.009 * (5/6:ℝ)^(l.val+1)

/-- The half-open bands of GateAuditRestore.lowerOK, evaluated on the retained roots. -/
def passes (r : Ret i x) : Prop :=
  ∀ l, 1.8 * threshold l ≤ ∑ k, ∑ p ∈ (ownerRoot (r k)).primeFactors,
    if physical x p ≤ threshold l then physical x p else 0

abbrev Sample := Owner × ℕ

def base (x W b : ℕ) : Finset Sample :=
  univ ×ˢ ((Icc x (2*x-168)).filter fun n => n ≡ b [MOD W])

def detected (x W b : ℕ) := (base x W b).filter fun u => (u.2+shift u.1).Prime

def passed (x W : ℕ) (z : Sample) : ℝ :=
  (BR x W)⁻¹^36 * ∑ s : Ret z.1 x,
    if passes s then eraseValue trial W z.1 s * retained z.1 z.2 s else 0

def failed (x W : ℕ) (z : Sample) : ℝ :=
  (BR x W)⁻¹^36 * ∑ s : Ret z.1 x,
    if passes s then 0 else eraseValue trial W z.1 s * retained z.1 z.2 s

def test (x W : ℕ) (z : Sample) : ℝ :=
  (BR x W)⁻¹^36 * ∑ s : Ret z.1 x,
    if passes s ∧ cell s ≤ 26248 then
      RoughPrice.inner (10*cell s) * eraseValue trial W z.1 s * retained z.1 z.2 s else 0

def auxSq (x W : ℕ) (z : Sample) : ℝ :=
  0.996 * (aux x W z.2 z.1 .wide)^2 + 0.004 * (aux x W z.2 z.1 .small)^2

def target (x W b : ℕ) : ℝ :=
  ∑ z ∈ detected x W b, (sieve trial x W z.2)^2
def core (x W b : ℕ) : ℝ :=
  ∑ z ∈ detected x W b, (2 * test x W z * passed x W z - (test x W z)^2)
def risk (x W b : ℕ) : ℝ :=
  ∑ z ∈ base x W b, auxSq x W z * (failed x W z)^2
def control (x W b : ℕ) : ℝ :=
  ∑ z ∈ detected x W b, (test x W z)^2

theorem split_all (x W : ℕ) (z : Sample) :
    erasedSieve trial x W z.2 z.1 = passed x W z + failed x W z := by
  unfold erasedSieve passed failed
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  by_cases h : passes s <;> simp [h]

theorem window {z : Sample} (hz : z ∈ detected x W b) :
    x ≤ z.2 ∧ (z.2+shift z.1).Prime := by
  obtain ⟨h,hp⟩ := mem_filter.mp hz
  exact ⟨(mem_Icc.mp (mem_filter.mp (mem_product.mp h).2).1).1,hp⟩

theorem split_detected {z : Sample} (hz : z ∈ detected x W b) :
    sieve trial x W z.2 = passed x W z + failed x W z := by
  rw [RoughWitness.erased W z.1 (window hz).1 (window hz).2]
  exact split_all x W z

theorem auxSq_prime (hx : 1 < x) {z : Sample} (hz : z ∈ detected x W b) :
    auxSq x W z = 1 := by
  obtain ⟨hn,hp⟩ := window hz
  unfold auxSq
  rw [GateAuditOrdinary.aux_prime _ hx hn hp .wide,
      GateAuditOrdinary.aux_prime _ hx hn hp .small]
  norm_num

theorem failure_enlargement (hx : 1 < x) (W b : ℕ) :
    (∑ z ∈ detected x W b, (failed x W z)^2) ≤ risk x W b := by
  calc
    _ = ∑ z ∈ detected x W b, auxSq x W z * (failed x W z)^2 := by
      apply sum_congr rfl
      intro z hz
      rw [auxSq_prime hx hz, one_mul]
    _ ≤ risk x W b := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
      intro z _ _
      unfold auxSq
      positivity

theorem square_on_detected (x W b : ℕ) :
    core x W b + 2 * (∑ z ∈ detected x W b, test x W z * failed x W z)
      ≤ target x W b := by
  unfold core target
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  rw [split_detected hz]
  nlinarith only [sq_nonneg (passed x W z + failed x W z - test x W z)]

theorem joint_CS (hx : 1 < x) (W b : ℕ) :
    (∑ z ∈ detected x W b, test x W z * failed x W z)^2
       ≤ control x W b * risk x W b := by
  exact (sum_mul_sq_le_sq_mul_sq (detected x W b) (test x W) (failed x W)).trans
    (mul_le_mul_of_nonneg_left (failure_enlargement hx W b)
      (sum_nonneg fun _ _ => sq_nonneg _))

/-- One application of Cauchy on all 37 positions jointly. -/
theorem compare (hx : 1 < x) (W b : ℕ) :
    core x W b - 2 * Real.sqrt (control x W b * risk x W b) ≤ target x W b := by
  have h := Real.sqrt_le_sqrt (joint_CS hx W b)
  rw [Real.sqrt_sq_eq_abs] at h
  have h' := (abs_le.mp h).1
  linarith only [h',square_on_detected x W b]

#print axioms split_all
#print axioms window
#print axioms split_detected
#print axioms auxSq_prime
#print axioms failure_enlargement
#print axioms square_on_detected
#print axioms joint_CS
#print axioms compare
end
end PrimeGap37.RoughCompare

end
