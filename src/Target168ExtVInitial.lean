import Mathlib
import Target168RoughCRT

/-! `research/dhl37/target168_rough_initial.md` §§1–3 and
`research/dhl37/target168_periodfront_rows.md` §1.

Package V, part 1.  The finite three-frequency identities and the CRT
normalization produced by the initial Poisson step of the three smooth axes.

Every statement is about the actual objects of `PrimeGap37.RoughInitial`
(`phase`, `ram`, `complete`, `centered`, `trace3`, `split`): no replacement
weight, measure or error function is introduced.  The analytic estimate of the
unit average is package H and is **not** proved here; `UnitMean` records the
exact proposition H has to deliver for the actual sum `unitAverage`, and
`unit_mean_at_q` performs the arithmetic of `target168_rough_initial.md` §2
from it. -/

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtV
open PrimeGap37.RoughInitial

/-! ### §1. An integer zero coordinate is removed before the square root -/

/-- `target168_rough_initial.md` §1: a triple with an integer zero coordinate
has zero unit deviation, so it can be deleted before opening the square. -/
theorem zero_coord_int {q : ℕ} [NeZero q] (χ : AddChar (ZMod q) ℂ) (A : Root q)
    (h k l : ℤ) (hz : h = 0 ∨ k = 0 ∨ l = 0) :
    centered χ A (h : ZMod q) (k : ZMod q) (l : ZMod q) = 0 := by
  rcases hz with rfl | rfl | rfl
  · exact zero_entry χ A _ _ _ (Or.inl (by simp))
  · exact zero_entry χ A _ _ _ (Or.inr (Or.inl (by simp)))
  · exact zero_entry χ A _ _ _ (Or.inr (Or.inr (by simp)))

/-! ### §1. The coprime mask: `A = a_q/m` is a unit exactly on `(m,q) = 1` -/

/-- `target168_rough_initial.md` §1: on the support of the mask `1_{(m,q)=1}`
the coherent unit divided by the short label is again a unit of `ZMod q`. -/
theorem unit_of_coprime {q : ℕ} [NeZero q] (a : Root q) {m : ℕ} (h : Nat.Coprime m q) :
    ∃ A : Root q, (A : ZMod q) * (m : ZMod q) = (a : ZMod q) := by
  refine ⟨a * (ZMod.unitOfCoprime m h)⁻¹, ?_⟩
  have h1 : (a * (ZMod.unitOfCoprime m h)⁻¹) * ZMod.unitOfCoprime m h = a := by group
  have h2 := congrArg (Units.val : Root q → ZMod q) h1
  simpa only [Units.val_mul, ZMod.coe_unitOfCoprime] using h2

/-! ### §3. The local value at a prime, by the number of vanishing frequencies -/

/-- How many of the three frequencies vanish at the prime `p`. -/
def vanish {p : ℕ} (a b c : ZMod p) : ℕ :=
  (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if c = 0 then 1 else 0)

/-- `target168_rough_initial.md` §3: with `j` of the three coordinates divisible
by `p`, the local complete sum is `1`, `-(p-1)` and `(p-1)^2` for `j = 1,2,3`. -/
theorem local_value {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ)
    (hi : Function.Injective ψ) (A : Root p) (a b c : ZMod p) :
    (vanish a b c = 1 → complete ψ A a b c = 1) ∧
    (vanish a b c = 2 → complete ψ A a b c = -(Nat.totient p : ℂ)) ∧
    (vanish a b c = 3 → complete ψ A a b c = (Nat.totient p : ℂ) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
    · simp [vanish, ha, hb, hc] at h
    · simp [vanish, ha, hb, hc] at h
    · simp [vanish, ha, hb, hc] at h
    · rw [ha, drop_first, prime_ram ψ hi hb, prime_ram ψ hi hc]; ring
    · simp [vanish, ha, hb, hc] at h
    · rw [hb, exchange, drop_first, prime_ram ψ hi ha, prime_ram ψ hi hc]; ring
    · rw [hc]; exact one_removed ψ hi A ha hb
    · simp [vanish, ha, hb, hc] at h
  · intro h
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
    · simp [vanish, ha, hb, hc] at h
    · rw [ha, hb, drop_first, ram_zero, prime_ram ψ hi hc]; ring
    · rw [ha, hc, drop_third, ram_zero, prime_ram ψ hi hb]; ring
    · simp [vanish, ha, hb, hc] at h
    · rw [hb, hc]; exact two_removed ψ hi A ha
    · simp [vanish, ha, hb, hc] at h
    · simp [vanish, ha, hb, hc] at h
    · simp [vanish, ha, hb, hc] at h
  · intro h
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
    · rw [ha, hb, hc]; exact three_removed ψ A
    · simp [vanish, ha, hb, hc] at h
    · simp [vanish, ha, hb, hc] at h
    · simp [vanish, ha, hb, hc] at h
    · simp [vanish, ha, hb, hc] at h
    · simp [vanish, ha, hb, hc] at h
    · simp [vanish, ha, hb, hc] at h
    · simp [vanish, ha, hb, hc] at h

/-- `target168_rough_initial.md` §3: the normalized local sums `S_p/p` are
`1/p`, `-(p-1)/p` and `(p-1)^2/p`. -/
theorem local_normalized {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ)
    (hi : Function.Injective ψ) (A : Root p) (a b c : ZMod p) :
    (vanish a b c = 1 → complete ψ A a b c / (p : ℂ) = 1 / (p : ℂ)) ∧
    (vanish a b c = 2 → complete ψ A a b c / (p : ℂ) = -(Nat.totient p : ℂ) / (p : ℂ)) ∧
    (vanish a b c = 3 →
      complete ψ A a b c / (p : ℂ) = (Nat.totient p : ℂ) ^ 2 / (p : ℂ)) := by
  obtain ⟨h1, h2, h3⟩ := local_value ψ hi A a b c
  exact ⟨fun h => by rw [h1 h], fun h => by rw [h2 h], fun h => by rw [h3 h]⟩

/-- `target168_rough_initial.md` §3: when no coordinate vanishes, the normalized
sum is the rank-three Kloosterman sum `Kl_3(A h k l;p)`, i.e. `trace3` of the
unit `A h k l`. -/
theorem kl3_of_nonzero {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (A : Root p)
    {a b c : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ r s t : Root p, (r : ZMod p) = a ∧ (s : ZMod p) = b ∧ (t : ZMod p) = c ∧
      complete ψ A a b c / (p : ℂ) = trace3 ψ (A * r * s * t) := by
  refine ⟨Units.mk0 a ha, Units.mk0 b hb, Units.mk0 c hc, by simp, by simp, by simp, ?_⟩
  have h := unit_trace ψ A (Units.mk0 a ha) (Units.mk0 b hb) (Units.mk0 c hc)
  rw [Units.val_mk0, Units.val_mk0, Units.val_mk0] at h
  exact h

/-! ### §3. CRT separation of the three coordinates, with the normalization -/

/-- `target168_rough_initial.md` §3: on any coprime block the three-frequency
complete sum factors, and after the division by the modulus the two normalized
factors are exactly the two normalized local sums. -/
theorem complete_crt_normalized {f q : ℕ} [NeZero f] [NeZero q] (h : Nat.Coprime f q)
    (χ : AddChar (ZMod (f * q)) ℂ) (A : Root (f * q)) (a b c : ZMod (f * q)) :
    complete χ A a b c / ((f * q : ℕ) : ℂ) =
      complete (PeriodFront.Gram.fstPart h χ) (split h A).1
        ((ZMod.chineseRemainder h a).1) ((ZMod.chineseRemainder h b).1)
        ((ZMod.chineseRemainder h c).1) / (f : ℂ) *
      complete (PeriodFront.Gram.sndPart h χ) (split h A).2
        ((ZMod.chineseRemainder h a).2) ((ZMod.chineseRemainder h b).2)
        ((ZMod.chineseRemainder h c).2) / (q : ℂ) := by
  rw [complete_crt h χ A a b c]
  have hf : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  push_cast
  field_simp

/-! ### §2. The initial Fourier normalization `N/q³ · q = Q/H₀` -/

/-- `target168_rough_initial.md` §2: `H₀ = Q³/N`, so multiplying the Poisson
factor `N/q³` back by `q ≍ Q` gives the bounded modulus weight `Q/H₀`. -/
theorem initial_scale {N Q H₀ : ℝ} (hN : N ≠ 0) (hQ : Q ≠ 0) (hH : H₀ = Q ^ 3 / N) :
    N / Q ^ 3 * Q = Q / H₀ := by
  subst hH
  field_simp

/-- The three frequency intervals `L_i = x^{ε/2} Q/N_i` are nonempty on the
actual ranges of `target168_rough_initial.md` §2 (`N_i ≪ x^{.43663}`,
`Q ≥ x^{.49998}`). -/
theorem freq_usable {ε q n₁ n₂ n₃ : ℝ} (hε : 0 ≤ ε)
    (hn₁ : n₁ ≤ 0.43663) (hn₂ : n₂ ≤ 0.43663) (hn₃ : n₃ ≤ 0.43663) (hq : 0.49998 ≤ q) :
    0 < ε / 2 + q - n₁ ∧ 0 < ε / 2 + q - n₂ ∧ 0 < ε / 2 + q - n₃ := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `target168_rough_initial.md` §2: with `N = N₁N₂N₃` and `L_i = x^{ε/2}Q/N_i`,
`N L₁L₂L₃/Q³ = x^{3ε/2}` in `log_x` exponents. -/
theorem unit_mean_exponent (ε q n₁ n₂ n₃ : ℝ) :
    (n₁ + n₂ + n₃) + (ε / 2 + q - n₁) + (ε / 2 + q - n₂) + (ε / 2 + q - n₃) - 3 * q =
      3 * ε / 2 := by ring

/-- `target168_rough_continuous.md` §1: the actual short coefficient exponent
`m ≤ u + 10⁻⁶` with `u ≤ .129485` is `m ≤ .129486`, the cap used in
`target168_rough_initial.md` §2. -/
theorem short_cap {m u : ℝ} (hm : m ≤ u + 0.000001) (hu : u ≤ 0.129485) :
    m ≤ 0.129486 := by linarith

/-! ### §2. The actual support `0 < |h| ≤ L` and the unit average -/

/-- The actual frequency support `0 < |h| ≤ L` of `target168_rough_initial.md` §2. -/
def freqBox (L : ℝ) : Finset ℤ :=
  Finset.Icc 1 (Int.floor L) ∪ Finset.Icc (-Int.floor L) (-1)

theorem mem_freqBox {L : ℝ} {h : ℤ} : h ∈ freqBox L ↔ h ≠ 0 ∧ |h| ≤ L := by
  simp only [freqBox, Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨by omega, ?_⟩
      have hh : (0 : ℤ) ≤ h := by omega
      rw [abs_of_nonneg hh]
      exact le_trans (by exact_mod_cast h2) (Int.floor_le L)
    · refine ⟨by omega, ?_⟩
      have hh : h < 0 := by omega
      rw [abs_of_neg hh]
      have h3 : -h ≤ Int.floor L := by omega
      exact le_trans (by exact_mod_cast h3) (Int.floor_le L)
  · rintro ⟨h0, hL⟩
    by_cases hh : (0 : ℤ) ≤ h
    · left
      refine ⟨by omega, ?_⟩
      rw [abs_of_nonneg hh] at hL
      exact Int.le_floor.mpr hL
    · right
      have hneg : h < 0 := by omega
      refine ⟨?_, by omega⟩
      rw [abs_of_neg hneg] at hL
      have h3 : -h ≤ Int.floor L := Int.le_floor.mpr hL
      omega

/-- The Fourier multiplier of one free axis at the initial modulus, evaluated at
the actual Poisson argument `h N_i/q` of `target168_rough_initial.md` §3. -/
def axisWeight (ψ : ℝ → ℂ) (Nᵢ : ℝ) (q : ℕ) (h : ℤ) : ℂ :=
  ψ ((h : ℝ) * Nᵢ / (q : ℝ))

/-- The unit average of `target168_rough_initial.md` §2 for one modulus `q` and
one short factor: the three actual frequency boxes, the three actual free-axis
multipliers at `h_i N_i/q`, the actual `ram` sums, the Poisson factor `N/q³` and
the totient normalization.  The multipliers are taken in absolute value, as in
the cited paragraph; the short factor is restricted to `(m,q) = 1` by the mask
of §1, on whose support `unit_of_coprime` exhibits the unit `A = a_q/m`. -/
def unitAverage (q : ℕ) [NeZero q] (χ : AddChar (ZMod q) ℂ)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℂ) (N₁ N₂ N₃ L₁ L₂ L₃ N : ℝ) : ℝ :=
  ∑ h₁ ∈ freqBox L₁, ∑ h₂ ∈ freqBox L₂, ∑ h₃ ∈ freqBox L₃,
    ‖axisWeight ψ₁ N₁ q h₁‖ * ‖axisWeight ψ₂ N₂ q h₂‖ * ‖axisWeight ψ₃ N₃ q h₃‖ *
      ‖ram χ (h₁ : ZMod q)‖ * ‖ram χ (h₂ : ZMod q)‖ * ‖ram χ (h₃ : ZMod q)‖ *
      (N / (q : ℝ) ^ 3) / (Nat.totient q : ℝ)

/-- The proposition delivered by package H for the actual object `unitAverage`:
for every modulus, every short factor and every triple of free-axis
multipliers bounded by `Bw`, the average over the three nonzero frequency boxes
is at most `C·Bw³·N·L₁L₂L₃/(Q³φ(q))` with the actual truncations
`L_i = x^{ε/2}Q/N_i` and `N = N₁N₂N₃`.  `C·Bw³` is the fixed log power written
`x^{o(1)}` in the cited paragraph. -/
structure UnitMean (x ε C Bw : ℝ) : Prop where
  bound : ∀ (q : ℕ) [NeZero q] (χ : AddChar (ZMod q) ℂ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ)
    (Q N₁ N₂ N₃ : ℝ),
    0 < Q → 0 < N₁ → 0 < N₂ → 0 < N₃ →
    (∀ t, ‖ψ₁ t‖ ≤ Bw) → (∀ t, ‖ψ₂ t‖ ≤ Bw) → (∀ t, ‖ψ₃ t‖ ≤ Bw) →
    unitAverage q χ ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁) (x ^ (ε / 2) * Q / N₂)
        (x ^ (ε / 2) * Q / N₃) (N₁ * N₂ * N₃) ≤
      C * Bw ^ 3 * (N₁ * N₂ * N₃) * (x ^ (ε / 2) * Q / N₁) * (x ^ (ε / 2) * Q / N₂) *
        (x ^ (ε / 2) * Q / N₃) / (Q ^ 3 * (Nat.totient q : ℝ))

theorem unit_mean_scale {t Q N₁ N₂ N₃ : ℝ} (hQ : Q ≠ 0) (h1 : N₁ ≠ 0) (h2 : N₂ ≠ 0)
    (h3 : N₃ ≠ 0) :
    (N₁ * N₂ * N₃) * (t * Q / N₁) * (t * Q / N₂) * (t * Q / N₃) / Q ^ 3 = t ^ 3 := by
  field_simp

theorem rpow_three {x ε : ℝ} (hx : 0 < x) : (x ^ (ε / 2)) ^ 3 = x ^ (3 * ε / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1
  ring

/-- `target168_rough_initial.md` §2, second `≪`: from the per-modulus bound of
package H, `N L₁L₂L₃/Q³ = x^{3ε/2}` gives `C·x^{3ε/2}/φ(q)`. -/
theorem unit_mean_at_q {x ε C Bw : ℝ} (hx : 0 < x) (h : UnitMean x ε C Bw)
    (q : ℕ) [NeZero q] (χ : AddChar (ZMod q) ℂ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ) {Q N₁ N₂ N₃ : ℝ}
    (hQ : 0 < Q) (h1 : 0 < N₁) (h2 : 0 < N₂) (h3 : 0 < N₃)
    (hw₁ : ∀ t, ‖ψ₁ t‖ ≤ Bw) (hw₂ : ∀ t, ‖ψ₂ t‖ ≤ Bw) (hw₃ : ∀ t, ‖ψ₃ t‖ ≤ Bw) :
    unitAverage q χ ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁) (x ^ (ε / 2) * Q / N₂)
        (x ^ (ε / 2) * Q / N₃) (N₁ * N₂ * N₃) ≤
      C * Bw ^ 3 * x ^ (3 * ε / 2) / (Nat.totient q : ℝ) := by
  have hb := h.bound q χ ψ₁ ψ₂ ψ₃ Q N₁ N₂ N₃ hQ h1 h2 h3 hw₁ hw₂ hw₃
  have hs := unit_mean_scale (t := x ^ (ε / 2)) hQ.ne' h1.ne' h2.ne' h3.ne'
  have hr := rpow_three (ε := ε) hx
  have key : C * Bw ^ 3 * (N₁ * N₂ * N₃) * (x ^ (ε / 2) * Q / N₁) *
      (x ^ (ε / 2) * Q / N₂) * (x ^ (ε / 2) * Q / N₃) / (Q ^ 3 * (Nat.totient q : ℝ)) =
      C * Bw ^ 3 * x ^ (3 * ε / 2) / (Nat.totient q : ℝ) := by
    rw [← div_div]
    have hnum : C * Bw ^ 3 * (N₁ * N₂ * N₃) * (x ^ (ε / 2) * Q / N₁) *
        (x ^ (ε / 2) * Q / N₂) * (x ^ (ε / 2) * Q / N₃) / Q ^ 3 =
        C * Bw ^ 3 * x ^ (3 * ε / 2) := by
      calc C * Bw ^ 3 * (N₁ * N₂ * N₃) * (x ^ (ε / 2) * Q / N₁) * (x ^ (ε / 2) * Q / N₂) *
            (x ^ (ε / 2) * Q / N₃) / Q ^ 3
          = C * Bw ^ 3 * ((N₁ * N₂ * N₃) * (x ^ (ε / 2) * Q / N₁) *
              (x ^ (ε / 2) * Q / N₂) * (x ^ (ε / 2) * Q / N₃) / Q ^ 3) := by ring
        _ = C * Bw ^ 3 * x ^ (3 * ε / 2) := by rw [hs, hr]
    rw [hnum]
  exact hb.trans_eq key

#print axioms zero_coord_int
#print axioms unit_of_coprime
#print axioms local_value
#print axioms local_normalized
#print axioms kl3_of_nonzero
#print axioms complete_crt_normalized
#print axioms initial_scale
#print axioms freq_usable
#print axioms unit_mean_exponent
#print axioms short_cap
#print axioms mem_freqBox
#print axioms unit_mean_scale
#print axioms rpow_three
#print axioms unit_mean_at_q
end PrimeGap37.ExtV
end
