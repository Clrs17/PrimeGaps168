import Target168ExtHRam
import Target168ExtVInitial

/-! `research/dhl37/target168_rough_initial.md` §2 (second half).

Package H, part 2.  The unit average on the nonzero triples, for the **actual**
object `PrimeGap37.ExtV.unitAverage` of package V: the three frequency boxes
`0 < |h_i| ≤ L_i`, the three free-axis Fourier multipliers at `h_i N_i/q`,
the three `ram` sums, the Poisson factor `N/q³` and the totient
normalization `φ(q)`.

The paragraph of the cited source is
`≪ x^{o(1)} N L₁L₂L₃/(Q³φ(q)) ≪ x^{3ε/2+o(1)}/φ(q)`.
The first `≪` is `unitAverage_le` below, with the fixed log power `x^{o(1)}`
written out as the explicit `8·τ(q)³·Bw³`; the second `≪` is
`unit_mean_at_q`, which consumes `ExtV.unit_mean_scale` and `ExtV.rpow_three`.

**Interface correction.**  `ExtV.UnitMean x ε C Bw` as literally stated is
refuted in this module (`not_unitMean`): `unitAverage` carries `N/q³` while
the claimed bound carries `N/Q³` with no relation between `q` and `Q`, and
its constant `C` is `q`-independent while the divisor power `τ(q)³` is not.
The faithful interface is `UnitMeanAtQ` below: `q ≍ Q` enters as `Q ≤ q`
(the direction used by the source), `q` is squarefree, `χ` is injective, and
the divisor power is explicit. -/

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtH
open PrimeGap37.RoughInitial
open PrimeGap37.ExtV (unitAverage axisWeight UnitMean)

/-- The frequency box of package H is the same object as the one of package V. -/
theorem freqBox_eq_v (L : ℝ) :
    PrimeGap37.ExtH.freqBox L = PrimeGap37.ExtV.freqBox L := rfl

/-- The cardinality of the frequency box. -/
theorem card_freqBox (L : ℝ) (hL : 0 ≤ L) :
    (PrimeGap37.ExtH.freqBox L).card = 2 * (Int.floor L).toNat := by
  have h := card_filter_dvd_freqBox L hL 1 (by omega)
  have hf : (PrimeGap37.ExtH.freqBox L).filter (fun h : ℤ => ((1 : ℕ) : ℤ) ∣ h) =
      PrimeGap37.ExtH.freqBox L := by
    ext h
    simp
  rw [hf] at h
  simpa using h

private lemma sum_mul_distrib (s : Finset ℤ) (f : ℤ → ℝ) (a b : ℝ) :
    (∑ x ∈ s, a * f x * b) = a * (∑ x ∈ s, f x) * b := by
  have h1 : (∑ x ∈ s, a * f x * b) = (∑ x ∈ s, a * f x) * b := by
    rw [Finset.sum_mul]
  have h2 : (∑ x ∈ s, a * f x) = a * ∑ x ∈ s, f x := by
    rw [Finset.mul_sum]
  rw [h1, h2]

private lemma sum_triple (s₁ s₂ s₃ : Finset ℤ) (f₁ f₂ f₃ : ℤ → ℝ) (K : ℝ) :
    (∑ x ∈ s₁, ∑ y ∈ s₂, ∑ z ∈ s₃, K * f₁ x * f₂ y * f₃ z) =
      K * (∑ x ∈ s₁, f₁ x) * (∑ y ∈ s₂, f₂ y) * (∑ z ∈ s₃, f₃ z) := by
  calc (∑ x ∈ s₁, ∑ y ∈ s₂, ∑ z ∈ s₃, K * f₁ x * f₂ y * f₃ z)
      = ∑ x ∈ s₁, ∑ y ∈ s₂, (K * f₁ x * f₂ y) * ∑ z ∈ s₃, f₃ z := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have h := sum_mul_distrib s₃ f₃ (K * f₁ x * f₂ y) 1
        simp only [mul_one] at h
        calc (∑ z ∈ s₃, K * f₁ x * f₂ y * f₃ z)
            = ∑ z ∈ s₃, (K * f₁ x * f₂ y) * f₃ z := by
              refine Finset.sum_congr rfl fun z _ => by ring
          _ = (K * f₁ x * f₂ y) * ∑ z ∈ s₃, f₃ z := h
    _ = ∑ x ∈ s₁, (K * f₁ x) * (∑ y ∈ s₂, f₂ y) * (∑ z ∈ s₃, f₃ z) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have h := sum_mul_distrib s₂ f₂ (K * f₁ x) (∑ z ∈ s₃, f₃ z)
        calc (∑ y ∈ s₂, (K * f₁ x * f₂ y) * ∑ z ∈ s₃, f₃ z)
            = ∑ y ∈ s₂, (K * f₁ x) * f₂ y * ∑ z ∈ s₃, f₃ z := by
              refine Finset.sum_congr rfl fun y _ => by ring
          _ = (K * f₁ x) * (∑ y ∈ s₂, f₂ y) * (∑ z ∈ s₃, f₃ z) := h
    _ = K * (∑ x ∈ s₁, f₁ x) * (∑ y ∈ s₂, f₂ y) * (∑ z ∈ s₃, f₃ z) := by
        have h := sum_mul_distrib s₁ f₁ K ((∑ y ∈ s₂, f₂ y) * (∑ z ∈ s₃, f₃ z))
        calc (∑ x ∈ s₁, (K * f₁ x) * (∑ y ∈ s₂, f₂ y) * (∑ z ∈ s₃, f₃ z))
            = ∑ x ∈ s₁, K * f₁ x * ((∑ y ∈ s₂, f₂ y) * (∑ z ∈ s₃, f₃ z)) := by
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = K * (∑ x ∈ s₁, f₁ x) * ((∑ y ∈ s₂, f₂ y) * (∑ z ∈ s₃, f₃ z)) := h
          _ = K * (∑ x ∈ s₁, f₁ x) * (∑ y ∈ s₂, f₂ y) * (∑ z ∈ s₃, f₃ z) := by ring

/-- `unitAverage` factors into the Poisson/totient normalization times the
three one-dimensional frequency sums. -/
theorem unitAverage_eq (q : ℕ) [NeZero q] (χ : AddChar (ZMod q) ℂ)
    (ψ₁ ψ₂ ψ₃ : ℝ → ℂ) (N₁ N₂ N₃ L₁ L₂ L₃ N : ℝ) :
    unitAverage q χ ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ L₁ L₂ L₃ N =
      (N / (q : ℝ) ^ 3 / (Nat.totient q : ℝ)) *
        (∑ h ∈ PrimeGap37.ExtV.freqBox L₁,
          ‖axisWeight ψ₁ N₁ q h‖ * ‖ram χ (h : ZMod q)‖) *
        (∑ h ∈ PrimeGap37.ExtV.freqBox L₂,
          ‖axisWeight ψ₂ N₂ q h‖ * ‖ram χ (h : ZMod q)‖) *
        (∑ h ∈ PrimeGap37.ExtV.freqBox L₃,
          ‖axisWeight ψ₃ N₃ q h‖ * ‖ram χ (h : ZMod q)‖) := by
  unfold unitAverage
  have h := sum_triple (PrimeGap37.ExtV.freqBox L₁) (PrimeGap37.ExtV.freqBox L₂)
    (PrimeGap37.ExtV.freqBox L₃)
    (fun h => ‖axisWeight ψ₁ N₁ q h‖ * ‖ram χ (h : ZMod q)‖)
    (fun h => ‖axisWeight ψ₂ N₂ q h‖ * ‖ram χ (h : ZMod q)‖)
    (fun h => ‖axisWeight ψ₃ N₃ q h‖ * ‖ram χ (h : ZMod q)‖)
    (N / (q : ℝ) ^ 3 / (Nat.totient q : ℝ))
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
    Finset.sum_congr rfl fun h₃ _ => ?_
  ring

/-- `target168_rough_initial.md` §2, first `≪`: for one modulus `q` and one
short factor, the unit average over the three nonzero frequency boxes is at most
`8·τ(q)³·Bw³·N·L₁L₂L₃/(Q³φ(q))`.  The three Fourier multipliers are bounded by
`Bw` in absolute value, the three `ram` sums are bounded by
`ExtH.sum_norm_ram_le`, and `q ≍ Q` enters through `Q ≤ q`. -/
theorem unitAverage_le {q : ℕ} [NeZero q] (hq : Squarefree q) (χ : AddChar (ZMod q) ℂ)
    (hc : Function.Injective χ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ)
    (Q N₁ N₂ N₃ L₁ L₂ L₃ N : ℝ) {Bw : ℝ}
    (hQ : 0 < Q) (hQq : Q ≤ (q : ℝ)) (hN : 0 ≤ N)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (hw₁ : ∀ t, ‖ψ₁ t‖ ≤ Bw) (hw₂ : ∀ t, ‖ψ₂ t‖ ≤ Bw) (hw₃ : ∀ t, ‖ψ₃ t‖ ≤ Bw) :
    unitAverage q χ ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ L₁ L₂ L₃ N ≤
      8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * N * L₁ * L₂ * L₃ /
        (Q ^ 3 * (Nat.totient q : ℝ)) := by
  have hBw : 0 ≤ Bw := le_trans (norm_nonneg (ψ₁ 0)) (hw₁ 0)
  have hφ : 0 < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hτ : 0 ≤ (q.divisors.card : ℝ) := by positivity
  rw [unitAverage_eq]
  have hb₁ : ∑ h ∈ PrimeGap37.ExtV.freqBox L₁,
        ‖axisWeight ψ₁ N₁ q h‖ * ‖ram χ (h : ZMod q)‖ ≤
      Bw * (2 * L₁ * (q.divisors.card : ℝ)) := by
    calc ∑ h ∈ PrimeGap37.ExtV.freqBox L₁,
            ‖axisWeight ψ₁ N₁ q h‖ * ‖ram χ (h : ZMod q)‖
        ≤ ∑ h ∈ PrimeGap37.ExtV.freqBox L₁, Bw * ‖ram χ (h : ZMod q)‖ := by
          refine Finset.sum_le_sum fun h _ => ?_
          exact mul_le_mul_of_nonneg_right (hw₁ _) (norm_nonneg _)
      _ = Bw * ∑ h ∈ PrimeGap37.ExtV.freqBox L₁, ‖ram χ (h : ZMod q)‖ := by
          rw [← Finset.mul_sum]
      _ ≤ Bw * (2 * L₁ * (q.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_norm_ram_le hq χ hc hL₁) hBw
  have hb₂ : ∑ h ∈ PrimeGap37.ExtV.freqBox L₂,
        ‖axisWeight ψ₂ N₂ q h‖ * ‖ram χ (h : ZMod q)‖ ≤
      Bw * (2 * L₂ * (q.divisors.card : ℝ)) := by
    calc ∑ h ∈ PrimeGap37.ExtV.freqBox L₂,
            ‖axisWeight ψ₂ N₂ q h‖ * ‖ram χ (h : ZMod q)‖
        ≤ ∑ h ∈ PrimeGap37.ExtV.freqBox L₂, Bw * ‖ram χ (h : ZMod q)‖ := by
          refine Finset.sum_le_sum fun h _ => ?_
          exact mul_le_mul_of_nonneg_right (hw₂ _) (norm_nonneg _)
      _ = Bw * ∑ h ∈ PrimeGap37.ExtV.freqBox L₂, ‖ram χ (h : ZMod q)‖ := by
          rw [← Finset.mul_sum]
      _ ≤ Bw * (2 * L₂ * (q.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_norm_ram_le hq χ hc hL₂) hBw
  have hb₃ : ∑ h ∈ PrimeGap37.ExtV.freqBox L₃,
        ‖axisWeight ψ₃ N₃ q h‖ * ‖ram χ (h : ZMod q)‖ ≤
      Bw * (2 * L₃ * (q.divisors.card : ℝ)) := by
    calc ∑ h ∈ PrimeGap37.ExtV.freqBox L₃,
            ‖axisWeight ψ₃ N₃ q h‖ * ‖ram χ (h : ZMod q)‖
        ≤ ∑ h ∈ PrimeGap37.ExtV.freqBox L₃, Bw * ‖ram χ (h : ZMod q)‖ := by
          refine Finset.sum_le_sum fun h _ => ?_
          exact mul_le_mul_of_nonneg_right (hw₃ _) (norm_nonneg _)
      _ = Bw * ∑ h ∈ PrimeGap37.ExtV.freqBox L₃, ‖ram χ (h : ZMod q)‖ := by
          rw [← Finset.mul_sum]
      _ ≤ Bw * (2 * L₃ * (q.divisors.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_norm_ram_le hq χ hc hL₃) hBw
  have hS₂n : 0 ≤ ∑ h ∈ PrimeGap37.ExtV.freqBox L₂,
      ‖axisWeight ψ₂ N₂ q h‖ * ‖ram χ (h : ZMod q)‖ :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hS₃n : 0 ≤ ∑ h ∈ PrimeGap37.ExtV.freqBox L₃,
      ‖axisWeight ψ₃ N₃ q h‖ * ‖ram χ (h : ZMod q)‖ :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hT₁n : 0 ≤ Bw * (2 * L₁ * (q.divisors.card : ℝ)) := by positivity
  have hT₂n : 0 ≤ Bw * (2 * L₂ * (q.divisors.card : ℝ)) := by positivity
  have hKn : 0 ≤ N / (q : ℝ) ^ 3 / (Nat.totient q : ℝ) := by positivity
  have hKT₁n : 0 ≤ (N / (q : ℝ) ^ 3 / (Nat.totient q : ℝ)) *
      (Bw * (2 * L₁ * (q.divisors.card : ℝ))) := mul_nonneg hKn hT₁n
  have hKT₁T₂n : 0 ≤ (N / (q : ℝ) ^ 3 / (Nat.totient q : ℝ)) *
      (Bw * (2 * L₁ * (q.divisors.card : ℝ))) * (Bw * (2 * L₂ * (q.divisors.card : ℝ))) :=
    mul_nonneg hKT₁n hT₂n
  have hmul :
      (N / (q : ℝ) ^ 3 / (Nat.totient q : ℝ)) *
        (∑ h ∈ PrimeGap37.ExtV.freqBox L₁,
          ‖axisWeight ψ₁ N₁ q h‖ * ‖ram χ (h : ZMod q)‖) *
        (∑ h ∈ PrimeGap37.ExtV.freqBox L₂,
          ‖axisWeight ψ₂ N₂ q h‖ * ‖ram χ (h : ZMod q)‖) *
        (∑ h ∈ PrimeGap37.ExtV.freqBox L₃,
          ‖axisWeight ψ₃ N₃ q h‖ * ‖ram χ (h : ZMod q)‖) ≤
      (N / (q : ℝ) ^ 3 / (Nat.totient q : ℝ)) *
        (Bw * (2 * L₁ * (q.divisors.card : ℝ))) *
        (Bw * (2 * L₂ * (q.divisors.card : ℝ))) *
        (Bw * (2 * L₃ * (q.divisors.card : ℝ))) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb₁ hKn) hb₂ hS₂n hKT₁n) hb₃ hS₃n hKT₁T₂n
  have hval :
      (N / (q : ℝ) ^ 3 / (Nat.totient q : ℝ)) *
        (Bw * (2 * L₁ * (q.divisors.card : ℝ))) *
        (Bw * (2 * L₂ * (q.divisors.card : ℝ))) *
        (Bw * (2 * L₃ * (q.divisors.card : ℝ))) =
      8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * N * L₁ * L₂ * L₃ /
        ((q : ℝ) ^ 3 * (Nat.totient q : ℝ)) := by ring
  have hden : Q ^ 3 * (Nat.totient q : ℝ) ≤ (q : ℝ) ^ 3 * (Nat.totient q : ℝ) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt hQ) hQq 3) (le_of_lt hφ)
  have hinv : (1 : ℝ) / ((q : ℝ) ^ 3 * (Nat.totient q : ℝ)) ≤
      (1 : ℝ) / (Q ^ 3 * (Nat.totient q : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hnum : 0 ≤ 8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * N * L₁ * L₂ * L₃ := by positivity
  calc (N / (q : ℝ) ^ 3 / (Nat.totient q : ℝ)) *
        (∑ h ∈ PrimeGap37.ExtV.freqBox L₁,
          ‖axisWeight ψ₁ N₁ q h‖ * ‖ram χ (h : ZMod q)‖) *
        (∑ h ∈ PrimeGap37.ExtV.freqBox L₂,
          ‖axisWeight ψ₂ N₂ q h‖ * ‖ram χ (h : ZMod q)‖) *
        (∑ h ∈ PrimeGap37.ExtV.freqBox L₃,
          ‖axisWeight ψ₃ N₃ q h‖ * ‖ram χ (h : ZMod q)‖)
      ≤ (N / (q : ℝ) ^ 3 / (Nat.totient q : ℝ)) *
        (Bw * (2 * L₁ * (q.divisors.card : ℝ))) *
        (Bw * (2 * L₂ * (q.divisors.card : ℝ))) *
        (Bw * (2 * L₃ * (q.divisors.card : ℝ))) := hmul
    _ = 8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * N * L₁ * L₂ * L₃ /
        ((q : ℝ) ^ 3 * (Nat.totient q : ℝ)) := hval
    _ = 8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * N * L₁ * L₂ * L₃ *
        (1 / ((q : ℝ) ^ 3 * (Nat.totient q : ℝ))) := by ring
    _ ≤ 8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * N * L₁ * L₂ * L₃ *
        (1 / (Q ^ 3 * (Nat.totient q : ℝ))) := mul_le_mul_of_nonneg_left hinv hnum
    _ = 8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * N * L₁ * L₂ * L₃ /
        (Q ^ 3 * (Nat.totient q : ℝ)) := by ring

/-- `target168_rough_initial.md` §2, second `≪`: with the actual truncations
`L_i = x^{ε/2}Q/N_i` and `N = N₁N₂N₃`, the per-modulus bound is
`8·τ(q)³·Bw³·x^{3ε/2}/φ(q)`. -/
theorem unit_mean_at_q {x ε Bw : ℝ} (hx : 0 < x)
    (q : ℕ) [NeZero q] (hq : Squarefree q) (χ : AddChar (ZMod q) ℂ)
    (hc : Function.Injective χ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ) {Q N₁ N₂ N₃ : ℝ}
    (hQ : 0 < Q) (hQq : Q ≤ (q : ℝ)) (h1 : 0 < N₁) (h2 : 0 < N₂) (h3 : 0 < N₃)
    (hw₁ : ∀ t, ‖ψ₁ t‖ ≤ Bw) (hw₂ : ∀ t, ‖ψ₂ t‖ ≤ Bw) (hw₃ : ∀ t, ‖ψ₃ t‖ ≤ Bw) :
    unitAverage q χ ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁) (x ^ (ε / 2) * Q / N₂)
        (x ^ (ε / 2) * Q / N₃) (N₁ * N₂ * N₃) ≤
      8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * x ^ (3 * ε / 2) / (Nat.totient q : ℝ) := by
  have hle := unitAverage_le hq χ hc ψ₁ ψ₂ ψ₃ Q N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁)
    (x ^ (ε / 2) * Q / N₂) (x ^ (ε / 2) * Q / N₃) (N₁ * N₂ * N₃) hQ hQq (by positivity)
    (by positivity) (by positivity) (by positivity) hw₁ hw₂ hw₃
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

/-- The faithful interface delivered by package H for the actual object
`ExtV.unitAverage`: the constant is `8`, the divisor power `τ(q)³` is
explicit, `q ≍ Q` enters as `Q ≤ q`, `q` is squarefree and `χ` injective. -/
structure UnitMeanAtQ (x ε C Bw : ℝ) : Prop where
  bound : ∀ (q : ℕ) [NeZero q] (χ : AddChar (ZMod q) ℂ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ)
    (Q N₁ N₂ N₃ : ℝ),
    0 < Q → Q ≤ (q : ℝ) → Squarefree q → Function.Injective χ →
    0 < N₁ → 0 < N₂ → 0 < N₃ →
    (∀ t, ‖ψ₁ t‖ ≤ Bw) → (∀ t, ‖ψ₂ t‖ ≤ Bw) → (∀ t, ‖ψ₃ t‖ ≤ Bw) →
    unitAverage q χ ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁) (x ^ (ε / 2) * Q / N₂)
        (x ^ (ε / 2) * Q / N₃) (N₁ * N₂ * N₃) ≤
      C * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * (N₁ * N₂ * N₃) * (x ^ (ε / 2) * Q / N₁) *
        (x ^ (ε / 2) * Q / N₂) * (x ^ (ε / 2) * Q / N₃) / (Q ^ 3 * (Nat.totient q : ℝ))

/-- Package H delivers `UnitMeanAtQ x ε 8 Bw` for every `x > 0`. -/
theorem unitMeanAtQ_bound {x ε Bw : ℝ} (hx : 0 < x) :
    ∀ (q : ℕ) [NeZero q] (χ : AddChar (ZMod q) ℂ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ)
      (Q N₁ N₂ N₃ : ℝ),
      0 < Q → Q ≤ (q : ℝ) → Squarefree q → Function.Injective χ →
      0 < N₁ → 0 < N₂ → 0 < N₃ →
      (∀ t, ‖ψ₁ t‖ ≤ Bw) → (∀ t, ‖ψ₂ t‖ ≤ Bw) → (∀ t, ‖ψ₃ t‖ ≤ Bw) →
      unitAverage q χ ψ₁ ψ₂ ψ₃ N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁) (x ^ (ε / 2) * Q / N₂)
          (x ^ (ε / 2) * Q / N₃) (N₁ * N₂ * N₃) ≤
        8 * (q.divisors.card : ℝ) ^ 3 * Bw ^ 3 * (N₁ * N₂ * N₃) * (x ^ (ε / 2) * Q / N₁) *
          (x ^ (ε / 2) * Q / N₂) * (x ^ (ε / 2) * Q / N₃) / (Q ^ 3 * (Nat.totient q : ℝ)) :=
  fun (q : ℕ) [NeZero q] (χ : AddChar (ZMod q) ℂ) (ψ₁ ψ₂ ψ₃ : ℝ → ℂ)
      (Q N₁ N₂ N₃ : ℝ) (hQ : 0 < Q) (hQq : Q ≤ (q : ℝ)) (hq : Squarefree q)
      (hc : Function.Injective χ) (h1 : 0 < N₁) (h2 : 0 < N₂) (h3 : 0 < N₃)
      (hw₁ : ∀ t, ‖ψ₁ t‖ ≤ Bw) (hw₂ : ∀ t, ‖ψ₂ t‖ ≤ Bw) (hw₃ : ∀ t, ‖ψ₃ t‖ ≤ Bw) =>
    unitAverage_le hq χ hc ψ₁ ψ₂ ψ₃ Q N₁ N₂ N₃ (x ^ (ε / 2) * Q / N₁)
      (x ^ (ε / 2) * Q / N₂) (x ^ (ε / 2) * Q / N₃) (N₁ * N₂ * N₃) hQ hQq
      (mul_nonneg (mul_nonneg (le_of_lt h1) (le_of_lt h2)) (le_of_lt h3))
      (div_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) (ε / 2)) (le_of_lt hQ))
        (le_of_lt h1))
      (div_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) (ε / 2)) (le_of_lt hQ))
        (le_of_lt h2))
      (div_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hx) (ε / 2)) (le_of_lt hQ))
        (le_of_lt h3))
      hw₁ hw₂ hw₃

/-- Package H delivers `UnitMeanAtQ x ε 8 Bw` for every `x > 0`. -/
theorem unitMeanAtQ_holds {x ε Bw : ℝ} (hx : 0 < x) : UnitMeanAtQ x ε 8 Bw :=
  ⟨unitMeanAtQ_bound hx⟩

/-! ### The refutation of the interface `ExtV.UnitMean` as literally stated -/

/-- `ExtV.UnitMean x ε C Bw` is false for `x = 1` and every `Bw > 0`: the
object `unitAverage` carries `N/q³` while the claimed bound carries `N/Q³`
with no relation between `q` and `Q`, so taking `q = 1` and `Q` large
already contradicts it.  This is the diagnostic that fixes the interface; the
faithful statement is `UnitMeanAtQ` above. -/
theorem not_unitMean {ε C Bw : ℝ} (hBw : 0 < Bw) : ¬ UnitMean 1 ε C Bw := by
  intro h
  obtain ⟨Q, hQ⟩ := exists_nat_gt (max C 1)
  have hQ1 : (1 : ℝ) < Q := lt_of_le_of_lt (le_max_right C 1) hQ
  have hQC : C < Q := lt_of_le_of_lt (le_max_left C 1) hQ
  let ψ : ℝ → ℂ := fun _ => ((Bw / 2 : ℝ) : ℂ)
  have hψ : ∀ t, ‖ψ t‖ ≤ Bw := by
    intro t
    simp only [ψ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hBw)]
    linarith
  have hb := h.bound 1 1 ψ ψ ψ (Q : ℝ) 1 1 1 (by linarith) (by norm_num) (by norm_num)
    (by norm_num) hψ hψ hψ
  simp only [Real.one_rpow, one_mul, div_one, mul_one] at hb
  have hfl : (Int.floor (Q : ℝ)).toNat = Q := by
    rw [Int.floor_natCast, Int.toNat_natCast]
  have hcard : (PrimeGap37.ExtV.freqBox (Q : ℝ)).card = 2 * Q := by
    have hc := card_freqBox (Q : ℝ) (by positivity)
    rw [hfl] at hc
    exact hc
  have hw : ∀ h : ℤ, ‖axisWeight ψ 1 1 h‖ = Bw / 2 := by
    intro h
    simp only [axisWeight, ψ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hBw)]
  have hr : ∀ h : ℤ, ‖ram (1 : AddChar (ZMod 1) ℂ) (h : ZMod 1)‖ = 1 := norm_ram_mod_one 1
  have hL : unitAverage 1 1 ψ ψ ψ 1 1 1 (Q : ℝ) (Q : ℝ) (Q : ℝ) 1 = (Q : ℝ) ^ 3 * Bw ^ 3 := by
    rw [unitAverage_eq]
    simp only [Nat.cast_one, one_pow, div_one, Nat.totient_one, hw, hr, mul_one,
      Finset.sum_const, nsmul_eq_mul]
    rw [hcard]
    push_cast
    ring
  rw [hL] at hb
  have hrhs : C * Bw ^ 3 * (Q : ℝ) * (Q : ℝ) * (Q : ℝ) /
      ((Q : ℝ) ^ 3 * (Nat.totient 1 : ℝ)) = C * Bw ^ 3 := by
    rw [Nat.totient_one, Nat.cast_one]
    have hQ0 : (Q : ℝ) ≠ 0 := by linarith
    field_simp
  rw [hrhs] at hb
  have hBw3 : 0 < Bw ^ 3 := by positivity
  have hle : (Q : ℝ) ^ 3 ≤ C := le_of_mul_le_mul_right hb hBw3
  have hQ3 : (Q : ℝ) ≤ (Q : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ Q := by linarith
    calc (Q : ℝ) = (Q : ℝ) * 1 * 1 := by ring
      _ ≤ (Q : ℝ) * (Q : ℝ) * (Q : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) h1 (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 3 := by ring
  linarith

#print axioms freqBox_eq_v
#print axioms card_freqBox
#print axioms unitAverage_eq
#print axioms unitAverage_le
#print axioms unit_mean_at_q
#print axioms unitMeanAtQ_bound
#print axioms unitMeanAtQ_holds
#print axioms not_unitMean
end PrimeGap37.ExtH
end
