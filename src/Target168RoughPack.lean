import Mathlib

/-! target168_rough_integer.md §5. Exact recovery of signed coefficients
    under Kronecker substitution. No bound on high coefficients is needed. -/
open Finset
namespace PrimeGap37.RoughPack
variable {b n : ℕ} {P : Polynomial ℤ} {z : ℤ}

def half (b : ℕ) := ((b/2:ℕ):ℤ)
def center (b n : ℕ) (z : ℤ) : ℤ :=
  ((z + half b * (((b:ℤ)^(n+1)-1)/((b:ℤ)-1))) %
    (b:ℤ)^(n+1)) / (b:ℤ)^n - half b

theorem prefix_eq (P : Polynomial ℤ) (b n : ℕ) :
    P.eval (b:ℤ) ≡ ∑ i ∈ range n, P.coeff i * (b:ℤ)^i [ZMOD (b:ℤ)^n] := by
  rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < n+(P.natDegree+1)),sum_range_add]
  apply Int.ModEq.symm
  apply Int.modEq_iff_add_fac.mpr
  refine ⟨∑ j ∈ range (P.natDegree+1), P.coeff (n+j) * (b:ℤ)^j,?_⟩
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by rw [pow_add,mul_left_comm]

theorem span_pos (hb : 1 < b) : 0 < (b:ℤ) := by omega

theorem offset_eq (hb : 1 < b) (n : ℕ) :
    ((b:ℤ)^n-1)/((b:ℤ)-1) = ∑ i ∈ range n, (b:ℤ)^i := by
  rw [←geom_sum_mul,Int.mul_ediv_cancel _ (by omega : (b:ℤ) - 1 ≠ 0)]

theorem digits_fit (hb : 1 < b) (f : ℕ → ℤ)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < b) :
    0 ≤ ∑ i ∈ range n, f i * (b:ℤ)^i ∧
    (∑ i ∈ range n, f i * (b:ℤ)^i) < (b:ℤ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih fun i hi => hf i (Nat.lt_succ_of_lt hi)
    obtain ⟨ha,hc⟩ := hf n (Nat.lt_succ_self n)
    have hp := pow_nonneg (span_pos hb).le n
    have h₁ := mul_le_mul_of_nonneg_right (by omega : f n ≤ (b:ℤ)-1) hp
    rw [sum_range_succ,pow_succ]
    exact ⟨add_nonneg hl (mul_nonneg ha hp), by linarith only [h₁,hu]⟩

theorem read_coeff (P : Polynomial ℤ) (hb : 1 < b)
    (hz : z ≡ P.eval (b:ℤ) [ZMOD (b:ℤ)^(n+1)])
    (hc : ∀ i ≤ n, |P.coeff i| < ((b/2:ℕ):ℤ)) :
    center b n z = P.coeff n := by
  let f := fun i => P.coeff i + half b
  have hf : ∀ i < n+1, 0 ≤ f i ∧ f i < b := by
    intro i hi
    obtain ⟨hl,hu⟩ := abs_lt.mp (hc i (by omega))
    unfold f half
    omega
  have h := (hz.trans (prefix_eq P b (n+1))).add_right
    (half b * (((b:ℤ)^(n+1)-1)/((b:ℤ)-1)))
  have hsum :
      (∑ i ∈ range (n+1), P.coeff i * (b:ℤ)^i) +
        half b * (((b:ℤ)^(n+1)-1)/((b:ℤ)-1)) =
        ∑ i ∈ range (n+1), f i * (b:ℤ)^i := by
    rw [offset_eq hb,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => (add_mul _ _ _).symm
  rw [hsum] at h
  obtain ⟨hl,hu⟩ := digits_fit hb f hf
  obtain ⟨ha,hc'⟩ := digits_fit hb f (n:=n) (fun i hi => hf i (Nat.lt_succ_of_lt hi))
  unfold Int.ModEq at h
  rw [center,h,Int.emod_eq_of_lt hl hu,sum_range_succ,
    Int.add_mul_ediv_right _ _ (pow_ne_zero _ (span_pos hb).ne'),
    Int.ediv_eq_zero_of_lt ha hc',zero_add]
  exact add_sub_cancel_right _ _

#print axioms prefix_eq
#print axioms span_pos
#print axioms offset_eq
#print axioms digits_fit
#print axioms read_coeff
end PrimeGap37.RoughPack
