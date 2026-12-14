import Target168PreUXCollection
import Target168PreUXBin

/-! Freeze the comparison with the remaining quotient at the terminal
prime cell. All comparisons internal to y=d·t·p remain exact. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open SwitchStopping
open ExtQ (factorProduct)
variable {Z B : ℝ} {p R m y : ℕ}

def frozenAfter (Z : ℝ) (R b w : ℕ) : ℝ :=
  if ∀ q, q.Prime → q ∣ w → ¬(b < bin R q ∧ (q:ℝ) < Z) then 1 else 0

def cell (Z : ℝ) (R b : ℕ) := (smallPrimes Z).filter fun p => bin R p = b
def cells (Z : ℝ) (R : ℕ) := (smallPrimes Z).image (bin R)

def frozenHead (A : ℕ → ℝ) (Z B : ℝ) (R b y : ℕ) : ℝ :=
  ∑ p ∈ cell Z R b, crossCoeff A Z B p y

def frozen (A : ℕ → ℝ) (Z B : ℝ) (R m : ℕ) : ℝ :=
  (∑ b ∈ cells Z R, conv (frozenHead A Z B R b) (frozenAfter Z R b) m) +
    conv (freeCoeff A Z B) (fun _ => 1) m

theorem frozen_expand (A : ℕ → ℝ) (Z B : ℝ) (R m : ℕ) :
    frozen A Z B R m =
      (∑ p ∈ smallPrimes Z, conv (crossCoeff A Z B p) (frozenAfter Z R (bin R p)) m) +
        conv (freeCoeff A Z B) (fun _ => 1) m := by
  have hm : ∀ p ∈ smallPrimes Z, bin R p ∈ cells Z R :=
    fun _ h => mem_image_of_mem _ h
  rw [frozen,←sum_fiberwise_of_maps_to hm]
  apply congrArg (· + conv (freeCoeff A Z B) (fun _ => 1) m)
  refine sum_congr rfl fun b _ => ?_
  unfold conv frozenHead cell
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem cross_dvd (A : ℕ → ℝ) (h : crossCoeff A Z B p y ≠ 0) : p ∣ y := by
  by_contra! hn
  apply h
  apply sum_eq_zero
  intro S _
  exact ite_eq_right (fun hd => hn (dvd_trans (dvd_mul_left _ _) hd))

theorem freeze_comparison (hp : p ∈ smallPrimes Z) (hy : y ∣ m)
    (hpy : p ∣ y) (h : ¬∃ d ∈ pairMarks R Z, d ∣ m) :
    after Z p (m/y) = frozenAfter Z R (bin R p) (m/y) := by
  unfold after frozenAfter
  have he : (∀ q, q.Prime → q ∣ m/y → ¬(p < q ∧ (q:ℝ) < Z)) ↔
      (∀ q, q.Prime → q ∣ m/y → ¬(bin R p < bin R q ∧ (q:ℝ) < Z)) := by
    constructor
    · rintro ht q hq hd ⟨hb,hz⟩
      exact ht q hq hd ⟨lt_of_not_ge fun hh => hb.not_ge (bin_mono R hh),hz⟩
    rintro ht q hq hd ⟨hpq,hz⟩
    have hb := bin_mono R hpq.le
    have he := hb.eq_or_lt.resolve_right fun hl => ht q hq hd ⟨hl,hz⟩
    have h1 : p ∈ firsts R Z := mem_filter.mpr ⟨hp,same_bin_large hpq he⟩
    have h2 : q ∈ seconds R Z p :=
      mem_filter.mpr ⟨mem_smallPrimes.mpr ⟨hq,hz⟩,hpq,he⟩
    have h3 := Nat.mul_dvd_mul hpy hd
    rw [Nat.mul_div_cancel' hy] at h3
    exact h ⟨p*q,mem_biUnion.mpr ⟨p,h1,mem_image_of_mem (p*·) h2⟩,h3⟩
  rw [he]

theorem frozen_off (A : ℕ → ℝ) (B : ℝ) (h : ¬∃ d ∈ pairMarks R Z, d ∣ m) :
    stopped A Z B m = frozen A Z B R m := by
  rw [stopped,frozen_expand]
  apply congrArg (· + conv (freeCoeff A Z B) (fun _ => 1) m)
  refine sum_congr rfl fun p hp => ?_
  refine sum_congr rfl fun y hy => ?_
  by_cases hn : crossCoeff A Z B p y = 0
  · simp [hn]
  rw [freeze_comparison hp (Nat.mem_divisors.mp hy).1 (cross_dvd A hn) h]

#print axioms frozen_expand
#print axioms cross_dvd
#print axioms freeze_comparison
#print axioms frozen_off
end PrimeGap37.PreUX
