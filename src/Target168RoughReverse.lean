import Target168RoughCoeff

/-! target168_rough_integer.md §6. Exact coefficient readout of a signed
    contraction using the reversed finite polynomial, in both dimensions. -/
open Finset
namespace PrimeGap37.RoughPack
variable {b n : ℕ} {P : Polynomial ℤ} {z : ℤ}

noncomputable section
def direct (n : ℕ) (f : ℕ → ℤ) : Polynomial ℤ :=
  ∑ i ∈ range (n+1), Polynomial.monomial i (f i)
def back (n : ℕ) (f : ℕ → ℤ) : Polynomial ℤ :=
  ∑ i ∈ range (n+1), Polynomial.monomial (n-i) (f i)

theorem direct_coeff (f : ℕ → ℤ) {i : ℕ} (hi : i ≤ n) : (direct n f).coeff i = f i := by
  simp only [direct,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,sum_ite_eq',
    ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hi))]

theorem back_coeff (f : ℕ → ℤ) {i : ℕ} (hi : i ≤ n) :
    (back n f).coeff i = f (n-i) := by
  rw [back,Polynomial.finsetSum_coeff,sum_eq_single_of_mem (n-i)
    (mem_range.mpr (show n-i < n+1 by omega))]
  · rw [Polynomial.coeff_monomial]
    simp [show n-(n-i)=i by omega]
  intro j hj hne
  have h := mem_range.mp hj
  rw [Polynomial.coeff_monomial]
  simp [show n-j ≠ i by omega]

theorem back_small (f : ℕ → ℤ) {a : ℤ} (h : ∀ i ≤ n, |f i| ≤ a) :
    Small (back n f) n a := by
  intro i hi
  rw [back_coeff _ hi]
  exact h _ (Nat.sub_le n i)

theorem back_contraction (P : Polynomial ℤ) (n : ℕ) (f : ℕ → ℤ) :
    (P * back n f).coeff n = ∑ i ∈ range (n+1), f i * P.coeff i := by
  rw [back,mul_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun i hi => ?_
  have h := Polynomial.coeff_mul_monomial P (n-i) i (f i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),mul_comm (P.coeff i)] at h
  exact h

theorem rebase (P : Polynomial ℤ) (hb : 1 < b)
    (hz : z ≡ P.eval (b:ℤ) [ZMOD (b:ℤ)^(n+1)])
    (hc : ∀ i ≤ n, |P.coeff i| < ((b/2:ℕ):ℤ))
    (c : ℕ) {d : ℕ} (hd : n+1 ≤ 2^d) :
    padded c (n+1) d (fun i => center b i z) ≡ P.eval (c:ℤ) [ZMOD (c:ℤ)^(n+1)] := by
  apply padded_eval _ _ _ hd
  intro i hi
  have h := Nat.le_of_lt_succ hi
  exact read_coeff P hb (hz.of_dvd (pow_dvd_pow _ hi)) (fun j hj => hc j (hj.trans h))

#print axioms direct_coeff
#print axioms back_coeff
#print axioms back_small
#print axioms back_contraction
#print axioms rebase
end
end PrimeGap37.RoughPack
