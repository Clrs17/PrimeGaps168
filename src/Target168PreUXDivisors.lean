import Target168PreUAudit
import Target168PreMarkerSum

/-! target168_rough_inverse.md §§2,3. Literal integer products for marked
prime sets and their unmarked complementary quotients. The convolution
uses the same integer coefficients as the full discrepancy. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open ExtQ (factorProduct cofactor)
variable {x m d : ℕ}

theorem sq_div (hs : Squarefree m) (hd : d ∣ m) : Squarefree d :=
  fun y hy => hs y (dvd_trans hy hd)

theorem divisor_sum (hs : Squarefree m) (f : ℕ → ℝ) :
    (∑ d ∈ m.divisors, f d) =
    ∑ D ∈ m.primeFactors.powerset, f (factorProduct D) := by
  symm
  refine sum_bij (fun D _ => factorProduct D) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro D hD
    exact Nat.mem_divisors.mpr ⟨ExtQ.factorProduct_dvd hs (mem_powerset.mp hD),hs.ne_zero⟩
  · intro D hD E hE he
    rw [←ExtQ.factorProduct_primeFactors (mem_powerset.mp hD),
      ←ExtQ.factorProduct_primeFactors (mem_powerset.mp hE),he]
  intro d hd
  have h := (Nat.mem_divisors.mp hd).1
  exact ⟨d.primeFactors,mem_powerset.mpr (Nat.primeFactors_mono h hs.ne_zero),
    ExtQ.factorProduct_all (sq_div hs h)⟩

def conv (A B : ℕ → ℝ) (m : ℕ) : ℝ := ∑ d ∈ m.divisors, A d * B (m/d)

theorem conv_subsets (hs : Squarefree m) (A B : ℕ → ℝ) :
    conv A B m = ∑ D ∈ m.primeFactors.powerset, A (factorProduct D) * B (cofactor m D) :=
  divisor_sum hs (fun d => A d * B (m/d))

theorem conv_add (A B C : ℕ → ℝ) (m : ℕ) :
    conv (fun n => A n+B n) C m = conv A C m + conv B C m := by
  simp only [conv,add_mul,sum_add_distrib]

theorem point_sum (f : ℕ →₀ ℂ) (m : ℕ) :
    (∑ t ∈ f.support, f t * (if t=m then (1:ℂ) else 0)) = f m := by
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq']
  split
  · rfl
  next h => exact (Finsupp.notMem_support_iff.mp h).symm

theorem point_product (α β : ℕ →₀ ℂ) (hm : 0 < m) (d : ℕ) :
    (∑ n ∈ β.support, α d * β n * (if d*n = m then (1:ℂ) else 0)) =
    if d ∈ m.divisors then α d * β (m/d) else 0 := by
  by_cases hd : d ∈ m.divisors
  · rw [ite_eq_left hd]
    have hmul := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_mem_divisors hd
    have he (n : ℕ) : d*n = m ↔ n = m/d :=
      ⟨fun e => Nat.eq_of_mul_eq_mul_left hd0 (e.trans hmul.symm),fun e => e.symm ▸ hmul⟩
    simp_rw [he]
    rw [←point_sum β (m/d),mul_sum]
    exact sum_congr rfl fun n _ => mul_assoc _ _ _
  rw [ite_eq_right hd]
  refine sum_eq_zero fun n _ => ?_
  have hne : d*n ≠ m := fun h => hd (Nat.mem_divisors.mpr ⟨⟨n,h.symm⟩,hm.ne'⟩)
  simp [hne]

theorem finite_apply (α β : ℕ →₀ ℂ) (hm : 0 < m) :
    finiteConvolution α β m = ∑ d ∈ m.divisors, α d * β (m/d) := by
  rw [←point_sum (finiteConvolution α β) m,finiteConvolution_pairing]
  simp_rw [point_product α β hm]
  rw [←sum_filter]
  refine sum_subset (fun d hd => (mem_filter.mp hd).2) ?_
  intro d hd hn
  have h : d ∉ α.support := fun h => hn (mem_filter.mpr ⟨h,hd⟩)
  simp [Finsupp.notMem_support_iff.mp h]

#print axioms divisor_sum
#print axioms conv_subsets
#print axioms finite_apply
end PrimeGap37.PreUX
