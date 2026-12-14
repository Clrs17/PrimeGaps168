import Target168PreRowsWCRT
/-! 80:1668, one inactive prime with the actual shared κ₃.
No factor of φ(p) is lost in passing from the matched cells to the sum. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreShared
open PreW ExtSixthMean
variable {m n : Type*} [Fintype m] [Fintype n] {p : ℕ}
set_option maxHeartbeats 1800000

def localMask (a b t : Unit p) : ℂ :=
  (if b=t^3*a then (p:ℂ) else 0) - kappa3 p
def single (B : Matrix m n ℂ) (ρ : m → Unit p) (σ : n → Unit p) (t : Unit p) :
    Matrix m n ℂ := fun i k => localMask (ρ i) (σ k) t * B i k

omit [Fintype m] [Fintype n] in
theorem single_eq (B : Matrix m n ℂ) (ρ : m → Unit p) (σ : n → Unit p) (t : Unit p) :
    single B ρ σ t = (p:ℂ) • retain B ρ σ (fun a => t^3*a) + (-kappa3 p) • B := by
  ext i k
  simp only [single,localMask,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,retain]
  split_ifs <;> ring

theorem single_bound (B : Matrix m n ℂ) (ρ : m → Unit p) (σ : n → Unit p) (t : Unit p) :
    sixthTrace (single B ρ σ t) ≤
    32 * ((p:ℝ)^6 * sixthTrace (retain B ρ σ (fun a => t^3*a)) + ‖kappa3 p‖^6 * sixthTrace B) := by
  rw [single_eq]
  apply (sixth_triangle _ _).trans_eq
  rw [sixth_smul,sixth_smul,norm_neg,Complex.norm_natCast]

theorem single_price (hp : p.Prime) :
    32*((p:ℝ)^6*3 + p.totient*‖kappa3 p‖^6) ≤ p.totient * (9:ℝ)^6 * p^5 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht : (p.totient:ℝ) = (p:ℝ)-1 := by
    rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (kappa3_norm hp) 6
  have h4 := one_le_pow₀ (show (1:ℝ) ≤ p by linarith) (n := 5)
  have h5 := mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ 2*p.totient by linarith)
    (show 0 ≤ (p:ℝ)^5 by positivity)
  have h6 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) p.totient)
  have h7 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) p.totient)
  linarith only [h5,h6,h7,show 0 ≤ (p.totient:ℝ)*(p:ℝ)^5 by positivity]

theorem single_sum [NeZero p] (hp : p.Prime)
    (B : Matrix m n ℂ) (ρ : m → Unit p) (σ : n → Unit p) :
    ∑ t : Unit p, sixthTrace (single B ρ σ t) ≤
      p.totient * (9:ℝ)^6 * p^5 * sixthTrace B := by
  have h := masked_average hp.squarefree B ρ σ
  rw [hp.primeFactors,card_singleton,pow_one,div_mul_eq_mul_div] at h
  have ht : (0:ℝ) < p.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)
  have h' := (div_le_div_iff_of_pos_right ht).mp h
  apply (sum_le_sum (fun t _ => single_bound B ρ σ t)).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,ZMod.card_units_eq_totient,
    nsmul_eq_mul]
  calc
    _ ≤ 32*((p:ℝ)^6*(3*sixthTrace B) + p.totient * (‖kappa3 p‖^6 * sixthTrace B)) := by gcongr
    _ = 32*((p:ℝ)^6*3 + p.totient*‖kappa3 p‖^6) * sixthTrace B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (single_price hp) (sixthTrace_nonneg _)

end PrimeGap37.PreShared
end
