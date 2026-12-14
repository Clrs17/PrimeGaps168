import Target168PreHighFrame
/-! Split each dyadic group into two half-octaves, by exact integer
squares. This cut only depends on the original modulus and removed parts. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

def halfBin (n : ℕ) := Nat.log 2 (n^2)
def cutoff (X : ℕ) := Nat.log 2 (X^4) + 1
def grid (X : ℕ) := range (cutoff X) ×ˢ range (cutoff X)

theorem halfBin_width {n m : ℕ} (hm : 0 < m) (he : halfBin n = halfBin m) :
    (n:ℝ) ≤ Real.sqrt 2 * m := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n^2)
  change n^2 < 2^(halfBin n + 1) at h
  rw [he,pow_succ 2 (halfBin m),Nat.mul_comm _ 2] at h
  have h' : n^2 < 2*m^2 :=
    h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (pow_pos hm 2).ne'))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  exact_mod_cast h'.le

theorem factor_grid {q v X : ℕ} (hq : q ≤ X^2) (hv : v ∣ q) (hp : 0 < q) :
    (halfBin q,halfBin v) ∈ grid X := by
  have h (n : ℕ) (hh : n ≤ X^2) : halfBin n < cutoff X := by
    have hs := Nat.pow_le_pow_left hh 2
    rw [← pow_mul] at hs
    exact Nat.lt_succ_of_le (Nat.log_mono_right hs)
  exact mem_product.mpr ⟨mem_range.mpr (h q hq),
    mem_range.mpr (h v ((Nat.le_of_dvd hp hv).trans hq))⟩

theorem grid_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((grid X).card:ℝ) ≤ (X:ℝ)^ε := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop 1,
    power_log he ((1+4/Real.log 2)^2) (by positivity) 2] with X hx h
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hL := Real.log_pos hx'
  have hn : (2:ℝ)^(Nat.log 2 (X^4)) ≤ (X:ℝ)^4 := by
    exact_mod_cast Nat.pow_log_le_self 2 (pow_pos (show 0 < X by omega) 4).ne'
  have hb := Real.log_le_log (by positivity) hn
  rw [Real.log_pow,Real.log_pow] at hb
  have hc : (cutoff X:ℝ) ≤ (1+4/Real.log 2)*logCap X := by
    unfold cutoff logCap
    push_cast at *
    field_simp
    nlinarith [mul_pos hp hL]
  rw [grid,card_product,card_range,Nat.cast_mul,← sq]
  rw [Real.rpow_zero,mul_one,← mul_pow] at h
  exact (pow_le_pow_left₀ (by positivity) hc _).trans h

#print axioms halfBin_width
#print axioms factor_grid
#print axioms grid_small

end PrimeGap37.PreDiv
end
