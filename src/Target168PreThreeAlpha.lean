import Target168PreThreeProduct
import Target168PreHighLosses
/-! The short coefficient is the sum of the three genuine Möbius
signs times the frozen scalar. The labelled primes are recovered
from their product. No count of possible short labels is lost outside. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PreUX SwitchStopping
open ExtQ (factorProduct)
set_option maxHeartbeats 1500000
variable {x w d : ℕ} {a l J : ℝ}

variable {P u v n e f : ℕ}

open ExtP (labelProd)
abbrev ShortTag := Finset ℕ × ℕ × ℕ × ℕ
def shortN (z : ShortTag) := labelProd z.1*z.2.1*z.2.2.1*z.2.2.2
def sign3 (z : ShortTag) := mob z.2.1*mob z.2.2.1*mob z.2.2.2
def tagsAt (D : Finset ShortTag) (n : ℕ) := D.filter fun z => shortN z = n
def shortAlpha (D : Finset ShortTag) (c : ℝ) (m : ℕ+) : ℂ :=
  ∑ z ∈ tagsAt D m.val, ((c * sign3 z:ℝ):ℂ)

theorem tag_count (D : Finset ShortTag) (hn : 0 < n)
    (hp : ∀ z ∈ D, ∀ p ∈ z.1, p.Prime) : ((tagsAt D n).card:ℝ) ≤ tau n ^ 3 := by
  let f := fun z : ShortTag => z.2
  have hsub : ∀ z ∈ tagsAt D n, f z ∈ n.divisors ×ˢ n.divisors ×ˢ n.divisors := by
    intro z hz
    have he := (mem_filter.mp hz).2
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩,Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩⟩⟩
    · exact ⟨labelProd z.1*z.2.2.1*z.2.2.2,by rw [← he]; unfold shortN;dsimp [f];ring⟩
    · exact ⟨labelProd z.1*z.2.1*z.2.2.2,by rw [← he]; unfold shortN;dsimp [f];ring⟩
    exact ⟨labelProd z.1*z.2.1*z.2.2.1,by rw [← he]; unfold shortN;dsimp [f];ring⟩
  have hi : Set.InjOn f ↑(tagsAt D n) := by
    rintro ⟨L,d,e,f⟩ hl ⟨M,d',e',f'⟩ hm he
    change (d,e,f) = (d',e',f') at he
    cases he
    have h₁ := (mem_filter.mp hl).2
    have h₂ := (mem_filter.mp hm).2
    have h₃ : labelProd L*(d*e*f) = n := (by simpa only [shortN,mul_assoc] using h₁)
    have h₄ : labelProd M*(d*e*f) = n := (by simpa only [shortN,mul_assoc] using h₂)
    have hz : 0 < d*e*f := Nat.pos_of_dvd_of_pos ⟨_,h₃.symm.trans (mul_comm _ _)⟩ hn
    have hh := Nat.eq_of_mul_eq_mul_right hz (h₃.trans h₄.symm)
    have hL : (labelProd L).primeFactors = L := Nat.primeFactors_prod (hp _ (mem_filter.mp hl).1)
    have hM : (labelProd M).primeFactors = M := Nat.primeFactors_prod (hp _ (mem_filter.mp hm).1)
    rw [hh,hM] at hL
    rw [hL]
  have hc := card_le_card_of_injOn f hsub hi
  rw [card_product,card_product] at hc
  exact (Nat.cast_le.mpr hc).trans_eq (by unfold tau;push_cast;ring)

theorem alpha_bound (D : Finset ShortTag) (c : ℝ) (m : ℕ+)
    (hp : ∀ z ∈ D, ∀ p ∈ z.1, p.Prime) :
    ‖shortAlpha D c m‖ ≤ |c| * ExtH.tau m ^ 3 := by
  have hmob (d : ℕ) : |mob d| ≤ 1 := by
    unfold mob
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _ ∈ tagsAt D m.val, |c|) ?_ ?_
  · refine sum_le_sum fun z _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs,abs_mul,sign3,abs_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right (by positivity) (hmob _)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hmob _)).trans (hmob _)))
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (tag_count D m.property hp) (abs_nonneg _)

#print axioms tag_count
#print axioms alpha_bound
end PrimeGap37.PreThree
end
