import Target168ExtW6MovingRows

 

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtSixthMean

open PrimeGap37.RoughInitial
open PrimeGap37.ExtW6

section Prime
variable {p : ℕ} [Fact p.Prime] (χ : AddChar (ZMod p) ℂ)

 

 
theorem ram_indicator (hi : Function.Injective χ) (k : ZMod p) :
    ram χ k = (p : ℂ) * (if k = 0 then 1 else 0) - 1 := by
  by_cases hk : k = 0
  · subst k
    rw [ram_zero, ite_eq_left rfl, Nat.totient_prime Fact.out]
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
    rw [Nat.cast_sub hp]
    ring
  · rw [prime_ram χ hi hk, ite_eq_right hk]
    ring

 
private theorem trace2_eq (A : Root p) :
    trace2 χ A = (∑ u : Root p, χ ((u : ZMod p) + ((A / u : Root p) : ZMod p))) /
      (Real.sqrt p : ℂ) := by
  unfold trace2 phase
  refine congrArg (· / (Real.sqrt p : ℂ)) (Finset.sum_congr rfl fun u _ => ?_)
  rw [one_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [div_eq_mul_inv, Units.val_mul, one_mul]

 
private theorem star_addChar (w : ZMod p) : star (χ w) = χ (-w) := by
  have h1 : ‖χ w‖ = 1 := AddChar.norm_apply χ w
  have h2 : χ w * star (χ w) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  rw [AddChar.map_neg_eq_inv]
  exact (inv_eq_of_mul_eq_one_right h2).symm

 
private theorem star_div_real (S : ℂ) (r : ℝ) :
    star (S / (r : ℂ)) = star S / (r : ℂ) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, star_mul', star_inv₀]
  have h : star (r : ℂ) = (r : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [h]

omit [Fact p.Prime] in
 
private theorem star_threeHalfInv : star (threeHalfInv p) = threeHalfInv p := by
  unfold threeHalfInv
  rw [star_inv₀, star_mul']
  have h1 : star (p : ℂ) = (p : ℂ) := by rw [Complex.star_def, Complex.conj_natCast]
  have h2 : star (Real.sqrt p : ℂ) = (Real.sqrt p : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [h1, h2]

 

/-- `Σ_{u,v∈units} χ(u + c·v) = 1`（`c ≠ 0`）。 -/
theorem sum_sum_units (hi : Function.Injective χ) (c : ZMod p) (hc : c ≠ 0) :
    (∑ u : Root p, ∑ v : Root p, χ ((u : ZMod p) + c * (v : ZMod p))) = 1 := by
  have h1 : (∑ u : Root p, ∑ v : Root p, χ ((u : ZMod p) + c * (v : ZMod p))) =
      (∑ u : Root p, ∑ w : Root p, χ ((u : ZMod p) * (1 + c * (w : ZMod p)))) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft u)
      (fun v : Root p => χ ((u : ZMod p) + c * (v : ZMod p)))]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Equiv.coe_mulLeft, Units.val_mul]
    congr 1
    ring
  rw [h1, Finset.sum_comm]
  have h2 : (∑ w : Root p, ∑ u : Root p, χ ((u : ZMod p) * (1 + c * (w : ZMod p)))) =
      ∑ w : Root p, ram χ (1 + c * (w : ZMod p)) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold ram phase
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_comm]
  rw [h2]
  simp_rw [ram_indicator χ hi]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h5 : (∑ w : Root p, (if 1 + c * (w : ZMod p) = 0 then (1 : ℂ) else 0)) = 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (univ.filter (fun w : Root p => 1 + c * (w : ZMod p) = 0)).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨Units.mk0 (-c⁻¹) (neg_ne_zero.mpr (inv_ne_zero hc)), ?_⟩
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        apply Units.ext
        have h2' : c * (w : ZMod p) = -1 := by linear_combination h
        calc (w : ZMod p) = c⁻¹ * (c * (w : ZMod p)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
          _ = -c⁻¹ := by rw [h2']; ring
      · intro h
        rw [h]
        simp only [Units.val_mk0]
        rw [mul_neg, mul_inv_cancel₀ hc]
        ring
    rw [hcard]
    simp
  rw [h5, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
    Nat.totient_prime Fact.out, nsmul_eq_mul]
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [Nat.cast_sub hp]
  ring

 

 
theorem sum_trace2 (hi : Function.Injective χ) (m : Root p) :
    (∑ z : Root p, trace2 χ (z / m)) = (Real.sqrt p : ℂ)⁻¹ := by
  have h1 : (∑ z : Root p, trace2 χ (z / m)) =
      (∑ u : Root p, ∑ z : Root p,
        χ ((u : ZMod p) + ((z / m / u : Root p) : ZMod p))) / (Real.sqrt p : ℂ) := by
    simp_rw [trace2_eq χ]
    rw [Finset.sum_comm, ← Finset.sum_div]
  have h2 : (∑ u : Root p, ∑ z : Root p,
      χ ((u : ZMod p) + ((z / m / u : Root p) : ZMod p))) = 1 := by
    have hinner : ∀ u : Root p,
        (∑ z : Root p, χ ((u : ZMod p) + ((z / m / u : Root p) : ZMod p))) =
          -χ (u : ZMod p) := by
      intro u
      have t : (∑ z : Root p, χ ((u : ZMod p) + ((z / m / u : Root p) : ZMod p))) =
          χ (u : ZMod p) * ram χ ((↑((m * u)⁻¹) : ZMod p)) := by
        unfold ram phase
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1
        simp only [div_eq_mul_inv, Units.val_mul, mul_inv]
        ring
      rw [t, ram_indicator χ hi, ite_eq_right (Units.ne_zero ((m * u)⁻¹))]
      ring
    simp_rw [hinner]
    rw [Finset.sum_neg_distrib]
    have h3 : (∑ u : Root p, χ (u : ZMod p)) = ram χ 1 := by
      unfold ram phase
      simp only [one_mul]
    rw [h3, ram_indicator χ hi, ite_eq_right one_ne_zero]
    ring
  rw [h1, h2, one_div]

 
private theorem sum_z_gram (hi : Function.Injective χ) (m n u v : Root p) :
    (∑ z : Root p,
      χ ((u : ZMod p) + ((z / m / u : Root p) : ZMod p)) *
        star (χ ((v : ZMod p) + ((z / n / v : Root p) : ZMod p)))) =
      χ ((u : ZMod p) - (v : ZMod p)) *
        ((p : ℂ) * (if m * u = n * v then 1 else 0) - 1) := by
  have hpt : ∀ z : Root p,
      χ ((u : ZMod p) + ((z / m / u : Root p) : ZMod p)) *
        star (χ ((v : ZMod p) + ((z / n / v : Root p) : ZMod p))) =
      χ ((u : ZMod p) - (v : ZMod p)) *
        χ ((z : ZMod p) * ((↑((m * u)⁻¹) : ZMod p) - (↑((n * v)⁻¹) : ZMod p))) := by
    intro z
    rw [star_addChar χ, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [div_eq_mul_inv, Units.val_mul, mul_inv]
    ring
  simp_rw [hpt]
  rw [← Finset.mul_sum]
  have h3 : (∑ z : Root p,
      χ ((z : ZMod p) * ((↑((m * u)⁻¹) : ZMod p) - (↑((n * v)⁻¹) : ZMod p)))) =
      ram χ ((↑((m * u)⁻¹) : ZMod p) - (↑((n * v)⁻¹) : ZMod p)) := by
    unfold ram phase
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_comm]
  rw [h3, ram_indicator χ hi]
  have hcond : ((↑((m * u)⁻¹) : ZMod p) - (↑((n * v)⁻¹) : ZMod p) = 0) ↔
      (m * u = n * v) := by
    rw [sub_eq_zero, Units.val_inj, inv_inj]
  rw [if_congr hcond rfl rfl]

 
private theorem sum_uv_gram (hi : Function.Injective χ) (m n : Root p) :
    (∑ u : Root p, ∑ v : Root p, χ ((u : ZMod p) - (v : ZMod p)) *
      ((p : ℂ) * (if m * u = n * v then 1 else 0) - 1)) =
      (p : ℂ) * ((p : ℂ) * (if m = n then 1 else 0) - 1) - 1 := by
  have hsplit : ∀ u v : Root p, χ ((u : ZMod p) - (v : ZMod p)) *
      ((p : ℂ) * (if m * u = n * v then 1 else 0) - 1) =
      (p : ℂ) * (if m * u = n * v then χ ((u : ZMod p) - (v : ZMod p)) else 0) -
        χ ((u : ZMod p) - (v : ZMod p)) := by
    intro u v
    split_ifs <;> ring
  simp_rw [hsplit]
  simp_rw [Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  have hA : (∑ u : Root p, ∑ v : Root p,
      (if m * u = n * v then χ ((u : ZMod p) - (v : ZMod p)) else 0)) =
      (p : ℂ) * (if m = n then 1 else 0) - 1 := by
    have hinner : ∀ u : Root p, (∑ v : Root p,
        (if m * u = n * v then χ ((u : ZMod p) - (v : ZMod p)) else 0)) =
        χ ((u : ZMod p) * (1 - ((m / n : Root p) : ZMod p))) := by
      intro u
      rw [Finset.sum_eq_single (m * u / n)]
      · have hpos : m * u = n * (m * u / n) := by rw [mul_comm n, div_mul_cancel]
        rw [ite_eq_left hpos]
        have hmu : (m * u / n : Root p) = (m / n) * u := by
          simp only [div_eq_mul_inv]
          ac_rfl
        rw [hmu]
        simp only [Units.val_mul]
        congr 1
        ring
      · intro v _ hv
        rw [ite_eq_right]
        intro h
        apply hv
        calc v = v * n * n⁻¹ := (mul_inv_cancel_right v n).symm
          _ = n * v * n⁻¹ := by rw [mul_comm v n]
          _ = n * v / n := by rw [div_eq_mul_inv]
          _ = m * u / n := by rw [h]
      · intro h
        exact absurd (mem_univ _) h
    simp_rw [hinner]
    have hB' : (∑ u : Root p, χ ((u : ZMod p) * (1 - ((m / n : Root p) : ZMod p)))) =
        ram χ (1 - ((m / n : Root p) : ZMod p)) := by
      unfold ram phase
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_comm]
    rw [hB', ram_indicator χ hi]
    have hcond : (1 - ((m / n : Root p) : ZMod p) = 0) ↔ (m = n) := by
      rw [sub_eq_zero, ← Units.val_one, Units.val_inj]
      constructor
      · intro h
        calc m = m / n * n := (div_mul_cancel m n).symm
          _ = n := by rw [← h, one_mul]
      · intro h
        rw [h, div_self']
    rw [if_congr hcond rfl rfl]
  have hB : (∑ u : Root p, ∑ v : Root p, χ ((u : ZMod p) - (v : ZMod p))) = 1 := by
    have t := sum_sum_units χ hi (-1) (neg_ne_zero.mpr one_ne_zero)
    rw [← t]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [neg_one_mul, sub_eq_add_neg]
  rw [hA, hB]

 
theorem sum_trace2_star_trace2 (hi : Function.Injective χ) (m n : Root p) :
    (∑ z : Root p, trace2 χ (z / m) * star (trace2 χ (z / n))) =
      (p : ℂ) * (if m = n then 1 else 0) - 1 - (p : ℂ)⁻¹ := by
  have hz : ∀ z : Root p, trace2 χ (z / m) * star (trace2 χ (z / n)) =
      (∑ u : Root p, ∑ v : Root p,
        χ ((u : ZMod p) + ((z / m / u : Root p) : ZMod p)) *
          star (χ ((v : ZMod p) + ((z / n / v : Root p) : ZMod p)))) / (p : ℂ) := by
    intro z
    have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      have hpos : (0 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Fact.out : p.Prime).pos.le
      have h1 : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hpos
      exact_mod_cast h1
    rw [trace2_eq χ (z / m), trace2_eq χ (z / n), star_div_real]
    rw [div_mul_div_comm, hsq]
    congr 1
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hz]
  rw [← Finset.sum_div]
  have h2 : (∑ z : Root p, ∑ u : Root p, ∑ v : Root p,
      χ ((u : ZMod p) + ((z / m / u : Root p) : ZMod p)) *
        star (χ ((v : ZMod p) + ((z / n / v : Root p) : ZMod p)))) =
      (∑ u : Root p, ∑ v : Root p, χ ((u : ZMod p) - (v : ZMod p)) *
        ((p : ℂ) * (if m * u = n * v then 1 else 0) - 1)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact sum_z_gram χ hi m n u v
  rw [h2, sum_uv_gram χ hi m n]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [div_eq_iff hp]
  have hinv : (p : ℂ)⁻¹ * (p : ℂ) = 1 := inv_mul_cancel₀ hp
  calc (p : ℂ) * ((p : ℂ) * (if m = n then 1 else 0) - 1) - 1
      = ((p : ℂ) * (if m = n then 1 else 0) - 1) * (p : ℂ) - 1 := by ring
    _ = ((p : ℂ) * (if m = n then 1 else 0) - 1) * (p : ℂ) - (p : ℂ)⁻¹ * (p : ℂ) := by
        rw [hinv]
    _ = ((p : ℂ) * (if m = n then 1 else 0) - 1 - (p : ℂ)⁻¹) * (p : ℂ) := by ring

 

 
def kappa (p : ℕ) : ℂ := 1 + (p : ℂ)⁻¹ + ((p : ℂ)⁻¹) ^ 2 + ((p : ℂ)⁻¹) ^ 3

 
def unitGram (χ : AddChar (ZMod p) ℂ) (m n : Root p) : ℂ :=
  ∑ z : Root p, correctedColumn χ z (m : ZMod p) * star (correctedColumn χ z (n : ZMod p))

private theorem gram_arith (X : ℂ) :
    ((p : ℂ) * X - 1 - (p : ℂ)⁻¹) - ((p : ℂ)⁻¹) ^ 2 - ((p : ℂ)⁻¹) ^ 2 +
      ((p : ℂ) - 1) * ((p : ℂ)⁻¹) ^ 3 =
      (p : ℂ) * X - kappa p := by
  unfold kappa
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpq : (p : ℂ) * (p : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hp
  linear_combination ((p : ℂ)⁻¹) ^ 2 * hpq

 
theorem unitGram_eq (hi : Function.Injective χ) (m n : Root p) :
    unitGram χ m n = (p : ℂ) * (if m = n then 1 else 0) - kappa p := by
  unfold unitGram
  have h1 : ∀ z : Root p,
      correctedColumn χ z (m : ZMod p) * star (correctedColumn χ z (n : ZMod p)) =
      (trace2 χ (z / m) * star (trace2 χ (z / n))) -
        threeHalfInv p * star (trace2 χ (z / n)) -
        trace2 χ (z / m) * threeHalfInv p +
        threeHalfInv p * threeHalfInv p := by
    intro z
    rw [correctedColumn_of_unit χ z (Units.isUnit m),
      correctedColumn_of_unit χ z (Units.isUnit n)]
    have hm : (Units.isUnit m).unit = m := Units.ext (Units.isUnit m).unit_spec
    have hn : (Units.isUnit n).unit = n := Units.ext (Units.isUnit n).unit_spec
    rw [hm, hn, star_sub, star_threeHalfInv]
    ring
  simp_rw [h1]
  have hA : (∑ z : Root p, ((trace2 χ (z / m) * star (trace2 χ (z / n))) -
      threeHalfInv p * star (trace2 χ (z / n)) -
      trace2 χ (z / m) * threeHalfInv p +
      threeHalfInv p * threeHalfInv p)) =
      ((p : ℂ) * (if m = n then 1 else 0) - 1 - (p : ℂ)⁻¹) -
        threeHalfInv p * (Real.sqrt p : ℂ)⁻¹ -
        (Real.sqrt p : ℂ)⁻¹ * threeHalfInv p +
        ((p - 1 : ℕ) : ℂ) * (threeHalfInv p * threeHalfInv p) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [sum_trace2_star_trace2 χ hi m n]
    have hs1 : (∑ z : Root p, star (trace2 χ (z / n))) = (Real.sqrt p : ℂ)⁻¹ := by
      rw [← star_sum, sum_trace2 χ hi n, star_inv₀]
      have h2 : star (Real.sqrt p : ℂ) = (Real.sqrt p : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [h2]
    have hs2 : (∑ z : Root p, threeHalfInv p * star (trace2 χ (z / n))) =
        threeHalfInv p * (Real.sqrt p : ℂ)⁻¹ := by
      rw [← Finset.mul_sum, hs1]
    have hs3 : (∑ z : Root p, trace2 χ (z / m) * threeHalfInv p) =
        (Real.sqrt p : ℂ)⁻¹ * threeHalfInv p := by
      rw [← Finset.sum_mul, sum_trace2 χ hi m]
    have hs4 : (∑ z : Root p, threeHalfInv p * threeHalfInv p) =
        ((p - 1 : ℕ) : ℂ) * (threeHalfInv p * threeHalfInv p) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
        Nat.totient_prime Fact.out, nsmul_eq_mul]
    rw [hs2, hs3, hs4]
  rw [hA]
  have hsq : (Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    have hpos : (0 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Fact.out : p.Prime).pos.le
    have h1 : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      have h2 : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hpos
      exact_mod_cast h2
    rw [← mul_inv, h1]
  have hthree : threeHalfInv p = (p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ := by
    unfold threeHalfInv
    rw [mul_inv]
  have t1 : threeHalfInv p * (Real.sqrt p : ℂ)⁻¹ = ((p : ℂ)⁻¹) ^ 2 := by
    rw [hthree]
    calc ((p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹) * (Real.sqrt p : ℂ)⁻¹
        = ((p : ℂ)⁻¹) * ((Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹) := by ring
      _ = ((p : ℂ)⁻¹) * (p : ℂ)⁻¹ := by rw [hsq]
      _ = ((p : ℂ)⁻¹) ^ 2 := by ring
  have t2 : (Real.sqrt p : ℂ)⁻¹ * threeHalfInv p = ((p : ℂ)⁻¹) ^ 2 := by
    rw [hthree]
    calc (Real.sqrt p : ℂ)⁻¹ * ((p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹)
        = ((p : ℂ)⁻¹) * ((Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹) := by ring
      _ = ((p : ℂ)⁻¹) * (p : ℂ)⁻¹ := by rw [hsq]
      _ = ((p : ℂ)⁻¹) ^ 2 := by ring
  have t3 : threeHalfInv p * threeHalfInv p = ((p : ℂ)⁻¹) ^ 3 := by
    rw [hthree]
    calc ((p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹) * ((p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹)
        = ((p : ℂ)⁻¹ * (p : ℂ)⁻¹) * ((Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹) := by ring
      _ = ((p : ℂ)⁻¹ * (p : ℂ)⁻¹) * (p : ℂ)⁻¹ := by rw [hsq]
      _ = ((p : ℂ)⁻¹) ^ 3 := by ring
  rw [t1, t2, t3]
  have hcast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  rw [hcast]
  exact gram_arith (if m = n then 1 else 0)

 

 
theorem correctedColumn_scale (z m lam : Root p) :
    correctedColumn χ (z * lam⁻¹) (m : ZMod p) =
      correctedColumn χ z ((m * lam : Root p) : ZMod p) := by
  rw [correctedColumn_of_unit χ (z * lam⁻¹) (Units.isUnit m),
    correctedColumn_of_unit χ z (Units.isUnit (m * lam))]
  have h1 : (Units.isUnit m).unit = m := Units.ext (Units.isUnit m).unit_spec
  have h2 : (Units.isUnit (m * lam)).unit = m * lam :=
    Units.ext (Units.isUnit (m * lam)).unit_spec
  rw [h1, h2]
  congr 1
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

 
theorem unitGram_twisted (hi : Function.Injective χ) (m n lam : Root p) :
    (∑ z : Root p, correctedColumn χ z (m : ZMod p) *
      star (correctedColumn χ (z * lam) (n : ZMod p))) =
      (p : ℂ) * (if n = lam * m then 1 else 0) - kappa p := by
  have hsub : (∑ z : Root p, correctedColumn χ z (m : ZMod p) *
      star (correctedColumn χ (z * lam) (n : ZMod p))) =
      (∑ z : Root p, correctedColumn χ (z * lam⁻¹) (m : ZMod p) *
        star (correctedColumn χ z (n : ZMod p))) := by
    rw [← Equiv.sum_comp (Equiv.mulRight lam⁻¹)
      (fun z : Root p => correctedColumn χ z (m : ZMod p) *
        star (correctedColumn χ (z * lam) (n : ZMod p)))]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.coe_mulRight]
    have hz : z * lam⁻¹ * lam = z := by
      rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [hz]
  simp_rw [correctedColumn_scale χ _ m lam] at hsub
  rw [hsub]
  have h2 : (∑ z : Root p, correctedColumn χ z ((m * lam : Root p) : ZMod p) *
      star (correctedColumn χ z (n : ZMod p))) = unitGram χ (m * lam) n := rfl
  rw [h2, unitGram_eq χ hi (m * lam) n]
  have hcond : (m * lam = n) ↔ (n = lam * m) := by
    constructor
    · intro h
      exact h.symm.trans (mul_comm m lam)
    · intro h
      exact (mul_comm m lam).trans h.symm
  rw [if_congr hcond rfl rfl]

#print axioms ram_indicator
#print axioms trace2_eq
#print axioms star_addChar
#print axioms star_div_real
#print axioms star_threeHalfInv
#print axioms sum_sum_units
#print axioms sum_trace2
#print axioms sum_z_gram
#print axioms sum_uv_gram
#print axioms sum_trace2_star_trace2
#print axioms gram_arith
#print axioms unitGram_eq
#print axioms correctedColumn_scale
#print axioms unitGram_twisted

end Prime
end PrimeGap37.ExtSixthMean
end
