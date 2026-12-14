import Target168ExtHUnitMean
import Target168ExtHDivisor

/-! target168_rough_initial.md §§1–2. The corrected per-modulus estimate
and its dyadic sum, with the actual nonzero frequency boxes, N/q³, short
coprimality mask and fixed divisor powers. The coherent unit label drops
out of the absolute value of the mean, as shown by actual_mean. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtH
open PrimeGap37.ExtV (unitAverage)
set_option maxHeartbeats 1700000
theorem viaAtQ {x ε Bw : ℝ} (hx : 0 < x) (h : UnitMeanAtQ x ε 8 Bw)
    (q : ℕ) [NeZero q] (hq : Squarefree q) (χ : AddChar (ZMod q) ℂ)
    (hc : Function.Injective χ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ) {Q N₁ N₂ N₃ : ℝ}
    (hQ : 0 < Q) (hQq : Q ≤ (q : ℝ)) (h1 : 0 < N₁) (h2 : 0 < N₂) (h3 : 0 < N₃)
    (hw₁ : ∀ t, ‖ψ₁ t‖ ≤ Bw) (hw₂ : ∀ t, ‖ψ₂ t‖ ≤ Bw) (hw₃ : ∀ t, ‖ψ₃ t‖ ≤ Bw) :
    unitAverage q χ ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁) (x ^ (ε / 2) * Q / N₂)
        (x ^ (ε / 2) * Q / N₃) (N₁ * N₂ * N₃) ≤
      8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * x ^ (3 * ε / 2) / (Nat.totient q : ℝ) := by
  have hle := h.bound q χ ψ₁ ψ₂ ψ₃ Q N₁ N₂ N₃ hQ hQq hq hc h1 h2 h3 hw₁ hw₂ hw₃
  have hs := ExtV.unit_mean_scale (t := x ^ (ε / 2)) hQ.ne' h1.ne' h2.ne' h3.ne'
  have hr := ExtV.rpow_three (ε := ε) hx
  have key : 8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * (N₁ * N₂ * N₃) *
      (x ^ (ε / 2) * Q / N₁) * (x ^ (ε / 2) * Q / N₂) * (x ^ (ε / 2) * Q / N₃) /
      (Q ^ 3 * (Nat.totient q : ℝ)) =
      8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * x ^ (3 * ε / 2) / (Nat.totient q : ℝ) := by
    rw [← div_div]
    have hnum : 8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * (N₁ * N₂ * N₃) *
        (x ^ (ε / 2) * Q / N₁) * (x ^ (ε / 2) * Q / N₂) * (x ^ (ε / 2) * Q / N₃) / Q ^ 3 =
        8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * x ^ (3 * ε / 2) := by
      calc 8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * (N₁ * N₂ * N₃) *
            (x ^ (ε / 2) * Q / N₁) * (x ^ (ε / 2) * Q / N₂) * (x ^ (ε / 2) * Q / N₃) / Q ^ 3
          = 8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 *
              ((N₁ * N₂ * N₃) * (x ^ (ε / 2) * Q / N₁) * (x ^ (ε / 2) * Q / N₂) *
                (x ^ (ε / 2) * Q / N₃) / Q ^ 3) := by ring
        _ = 8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * x ^ (3 * ε / 2) := by rw [hs, hr]
    rw [hnum]
  exact hle.trans_eq key

abbrev Axis := ℕ+ → ℕ+ → ℝ → ℂ
def tau (n : ℕ+) : ℝ := ((n : ℕ).divisors.card : ℝ)

theorem tau_nonneg (n : ℕ+) : 0 ≤ tau n := Nat.cast_nonneg _

theorem dyadic_card {s : Finset ℕ+} {X : ℝ} (hX : 0 ≤ X)
    (hs : ∀ n ∈ s, (n.val : ℝ) ≤ 2*X) : (s.card : ℝ) ≤ 2*X := by
  have h : s.card ≤ (Icc 1 ⌊2*X⌋₊).card := by
    apply card_le_card_of_injOn (fun n : ℕ+ => n.val)
    · intro n hn
      exact mem_Icc.mpr ⟨n.property, Nat.le_floor (hs n hn)⟩
    · intro a _ b _ e
      exact Subtype.ext e
  rw [Nat.card_Icc] at h
  have h' : s.card ≤ ⌊2*X⌋₊ := by omega
  exact (Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity))

/-- Absolute cost in the nonzero boxes, with the actual short mask. -/
def masked (x ε Q N₁ N₂ N₃ : ℝ) (ψ₁ ψ₂ ψ₃ : Axis) (W : ℕ+ → ℕ+ → ℂ)
    (q m : ℕ+) : ℝ :=
  if m.val.Coprime q.val then
    ‖W q m‖ * unitAverage q.val ZMod.stdAddChar (ψ₁ q m) (ψ₂ q m) (ψ₃ q m)
      N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁) (x ^ (ε / 2) * Q / N₂)
      (x ^ (ε / 2) * Q / N₃) (N₁*N₂*N₃)
  else 0

theorem totient_dyadic {Q : ℝ} (hQ : 0 < Q) (q : ℕ+) (hq : Q ≤ (q.val : ℝ)) :
    1 / (q.val.totient : ℝ) ≤ tau q / Q := by
  have hp : 0 < (q.val.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr q.property)
  rw [le_div_iff₀ hQ, div_mul_eq_mul_div, one_mul]
  exact (div_le_div_of_nonneg_right hq hp.le).trans (Vendor.div_totient_le_card_divisors q.val)

theorem masked_le {x ε Q N₁ N₂ N₃ Bw B : ℝ} (hx : 0 < x) (hQ : 0 < Q)
    (h1 : 0 < N₁) (h2 : 0 < N₂) (h3 : 0 < N₃)
    (hb : 0 ≤ Bw) (hB : 0 ≤ B)
    {ψ₁ ψ₂ ψ₃ : Axis} {W : ℕ+ → ℕ+ → ℂ} (d e : ℕ) (q m : ℕ+)
    (hQq : Q ≤ (q.val : ℝ)) (hs : Squarefree q.val)
    (hw₁ : ∀ t, ‖ψ₁ q m t‖ ≤ Bw) (hw₂ : ∀ t, ‖ψ₂ q m t‖ ≤ Bw)
    (hw₃ : ∀ t, ‖ψ₃ q m t‖ ≤ Bw)
    (hw : m.val.Coprime q.val → ‖W q m‖ ≤ B * tau q ^ d * tau m ^ e) :
    masked x ε Q N₁ N₂ N₃ ψ₁ ψ₂ ψ₃ W q m ≤
      8 * B * Bw^3 * x^(3*ε/2) * (tau q^(d+4) * tau m^e) / Q := by
  have tq := tau_nonneg q
  have tm := tau_nonneg m
  rw [masked]
  split
  · rename_i h
    have hu := viaAtQ (ε:=ε) hx (unitMeanAtQ_holds hx) q.val hs ZMod.stdAddChar
      ZMod.injective_stdAddChar (ψ₁ q m) (ψ₂ q m) (ψ₃ q m) hQ hQq h1 h2 h3 hw₁ hw₂ hw₃
    refine (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans ?_
    let A := 8 * tau q ^ 3 * Bw ^ 3 * x^(3*ε/2)
    have ha : 0 ≤ A := by unfold A; positivity
    calc
      _ = ‖W q m‖ * (A * (1/(q.val.totient:ℝ))) := by unfold A tau; ring
      _ ≤ B * tau q ^ d * tau m ^ e * (A * (tau q / Q)) :=
        mul_le_mul (hw h) (mul_le_mul_of_nonneg_left (totient_dyadic hQ q hQq) ha)
          (by positivity) (by positivity)
      _ = _ := by unfold A; rw [pow_add]; ring
  · positivity

#print axioms viaAtQ
#print axioms tau_nonneg
#print axioms dyadic_card
#print axioms totient_dyadic
#print axioms masked_le
end PrimeGap37.ExtH
end
