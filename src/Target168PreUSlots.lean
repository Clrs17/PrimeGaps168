import Target168PreUSW
import Target168PreUOrdered

/-! 176:10_preli.tex:1261–1269, target168_rough_inverse.md §5.
Reinsert p ∤ d in the literal ExtU.Slot. Each excluded prime contributes
a singleton with opposite sign at the *same* cofactor. It is charged once
in the reciprocal cofactor budget, with X unchanged. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreU
open ExtU (Slot)

def exclusions (S : Slot) : Finset ℕ :=
  (Icc S.lo S.hi).filter fun p => p.Prime ∧ p ∣ S.d

theorem zero_not_excluded (S : Slot) : 0 ∉ exclusions S := by
  exact fun h => (mem_filter.mp h).2.1.ne_zero rfl

theorem slot_primes (S : Slot) :
    S.coeff = ∑ p ∈ S.primes, Finsupp.single (S.d*p) S.sign := by
  ext n
  rw [Slot.coeff_apply,Finsupp.finsetSum_apply]
  by_cases hn : n ∈ S.support
  · rw [ite_eq_left hn]
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    rw [sum_eq_single_of_mem p hp, Finsupp.single_eq_same]
    intro q _ hqp
    exact Finsupp.single_eq_of_ne (fun he => hqp (Nat.eq_of_mul_eq_mul_left S.d_pos he.symm))
  rw [ite_eq_right hn]
  symm
  exact sum_eq_zero fun p hp => Finsupp.single_eq_of_ne (fun he => hn (he ▸ mem_image_of_mem _ hp))

theorem slot_signed (S : Slot) :
    S.coeff = primeInterval S.d S.lo S.hi S.sign +
      ∑ p ∈ exclusions S, primeInterval S.d p p (-S.sign) := by
  rw [slot_primes,Slot.primes,exclusions,primeInterval,sum_filter,sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.Prime <;> by_cases hd : p ∣ S.d <;>
    simp [primeInterval,h,hd]

def choices (S : Slot) : Finset ℕ := insert 0 (exclusions S)
def lower (S : Slot) (p : ℕ) : ℕ := if p = 0 then S.lo else p
def upper (S : Slot) (p : ℕ) : ℕ := if p = 0 then S.hi else p
def weight (S : Slot) (p : ℕ) : ℂ := if p = 0 then S.sign else -S.sign

theorem slot_windows (S : Slot) :
    S.coeff = ∑ p ∈ choices S, primeInterval S.d (lower S p) (upper S p) (weight S p) := by
  rw [slot_signed,choices,sum_insert (zero_not_excluded S)]
  simp only [lower,upper,weight,ite_true]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_filter.mp hp).2.1.ne_zero
  simp [h]

theorem slot_price (S : Slot) :
    (∑ p ∈ choices S, ‖weight S p‖/(S.d:ℝ)) =
      (1+((exclusions S).card:ℝ))/(S.d:ℝ) := by
  have hn (p : ℕ) : ‖weight S p‖ = 1 := by
    unfold weight
    split <;> simp [S.sign_norm]
  simp only [hn,sum_const,nsmul_eq_mul,choices,card_insert_of_notMem (zero_not_excluded S),
    Nat.cast_add,Nat.cast_one]
  ring

theorem scaled_slot (S : Slot) (c : ℂ) :
    c • S.coeff = ∑ p ∈ choices S,
      primeInterval S.d (lower S p) (upper S p) (c * weight S p) := by
  rw [slot_windows,smul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [primeInterval,primeInterval,smul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b.Prime <;> simp [hb,Finsupp.smul_single]

theorem scaled_price (S : Slot) (c : ℂ) :
    (∑ p ∈ choices S, ‖c * weight S p‖/(S.d:ℝ)) =
      ‖c‖ * ((1+((exclusions S).card:ℝ))/(S.d:ℝ)) := by
  simp_rw [norm_mul,mul_div_assoc]
  rw [← mul_sum,slot_price]

variable {σ : Type*} {x N C B H : ℝ}

def HasSlots (σ : Type*) (x N C B H : ℝ) (f : ℕ →₀ ℂ) : Prop :=
  ∃ (I : Finset σ) (S : σ → Slot) (c : σ → ℂ) (X : σ → ℕ),
    (∀ j ∈ I, Real.exp (Real.sqrt (Real.log x)) ≤ (X j:ℝ)) ∧
    (∀ j ∈ I, (X j:ℝ) ≤ C*N/((S j).d:ℝ)) ∧
    (∀ j ∈ I, (S j).hi ≤ X j) ∧
    (∑ j ∈ I, ‖c j‖ * ((1+((exclusions (S j)).card:ℝ))/((S j).d:ℝ))) ≤ H*(Real.log x)^B ∧
    f = ∑ j ∈ I, c j • (S j).coeff

theorem windows_of_slots {f : ℕ →₀ ℂ} (h : HasSlots σ x N C B H f) :
    HasWindows (Σ _ : σ, ℕ) x N C B H f := by
  obtain ⟨I,S,c,X,hL,hU,hu,hb,rfl⟩ := h
  refine ⟨I.sigma (fun j => choices (S j)), fun jp => (S jp.1).d,
    fun jp => c jp.1 * weight (S jp.1) jp.2, fun jp => lower (S jp.1) jp.2,
    fun jp => upper (S jp.1) jp.2, fun jp => X jp.1,
    fun jp _ => (S jp.1).d_pos, fun jp hp => hL _ (mem_sigma.mp hp).1,
    fun jp hp => hU _ (mem_sigma.mp hp).1, ?_,?_,?_⟩
  · rintro ⟨j,p⟩ hp
    obtain ⟨hj,hh⟩ := mem_sigma.mp hp
    change upper (S j) p ≤ X j
    unfold upper
    split
    · exact hu j hj
    next hne =>
      have he := (mem_insert.mp hh).resolve_left hne
      exact (mem_Icc.mp (mem_filter.mp he).1).2.trans (hu j hj)
  · rw [sum_sigma]
    simp_rw [scaled_price]
    exact hb
  · rw [sum_sigma]
    exact sum_congr rfl fun j _ => scaled_slot (S j) (c j)

#print axioms slot_primes
#print axioms slot_signed
#print axioms slot_windows
#print axioms slot_price
#print axioms scaled_slot
#print axioms scaled_price
#print axioms windows_of_slots
end PrimeGap37.PreU
