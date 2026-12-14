import Target168ExtSixthMeanGram

 

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtSixthMean

open PrimeGap37.RoughInitial
open PrimeGap37.ExtW6

 

 
private theorem sum_cube {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    (∑ m, g m) ^ 3 = ∑ m1, ∑ m2, ∑ m3, g m1 * g m2 * g m3 := by
  have h1 : (∑ m, g m) ^ 3 = (∑ m, g m) * ((∑ m, g m) * (∑ m, g m)) := by ring
  rw [h1]
  have h2 : (∑ m, g m) * (∑ m, g m) = ∑ m1, ∑ m2, g m1 * g m2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Finset.mul_sum]
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m1 _ => ?_
  rw [mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m2 _ => ?_
  rw [Finset.mul_sum]

 
theorem norm_sum_pow_six {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ((‖∑ m, f m‖ ^ 6 : ℝ) : ℂ) =
      ∑ m1, ∑ m2, ∑ m3, ∑ m4, ∑ m5, ∑ m6,
        f m1 * f m2 * f m3 * star (f m4) * star (f m5) * star (f m6) := by
  have h2 : ((‖∑ m, f m‖ ^ 2 : ℝ) : ℂ) = (∑ m, f m) * star (∑ m, f m) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  have h6 : ((‖∑ m, f m‖ ^ 6 : ℝ) : ℂ) = (∑ m, f m) ^ 3 * star (∑ m, f m) ^ 3 := by
    calc ((‖∑ m, f m‖ ^ 6 : ℝ) : ℂ)
        = ((‖∑ m, f m‖ ^ 2 : ℝ) : ℂ) ^ 3 := by push_cast; ring
      _ = ((∑ m, f m) * star (∑ m, f m)) ^ 3 := by rw [h2]
      _ = (∑ m, f m) ^ 3 * star (∑ m, f m) ^ 3 := by ring
  rw [h6, sum_cube f]
  have h3b : star (∑ m, f m) ^ 3 =
      ∑ m4, ∑ m5, ∑ m6, star (f m4) * star (f m5) * star (f m6) := by
    rw [star_sum]
    exact sum_cube (fun m => star (f m))
  rw [h3b]
  have hprod : (∑ m1, ∑ m2, ∑ m3, f m1 * f m2 * f m3) *
      (∑ m4, ∑ m5, ∑ m6, star (f m4) * star (f m5) * star (f m6)) =
      ∑ m1, ∑ m2, ∑ m3, ∑ m4, ∑ m5, ∑ m6,
        (f m1 * f m2 * f m3) * (star (f m4) * star (f m5) * star (f m6)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m2 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m3 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m4 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m5 _ => ?_
    rw [Finset.mul_sum]
  rw [hprod]
  refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ =>
    Finset.sum_congr rfl fun m3 _ => Finset.sum_congr rfl fun m4 _ =>
      Finset.sum_congr rfl fun m5 _ => Finset.sum_congr rfl fun m6 _ => ?_
  ring

 
private theorem sum_z_inside {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : κ → ι → ι → ι → ι → ι → ι → ℂ) :
    (∑ z : κ, ∑ m1 : ι, ∑ m2 : ι, ∑ m3 : ι, ∑ m4 : ι, ∑ m5 : ι, ∑ m6 : ι,
      F z m1 m2 m3 m4 m5 m6) =
    ∑ m1, ∑ m2, ∑ m3, ∑ m4, ∑ m5, ∑ m6, ∑ z : κ, F z m1 m2 m3 m4 m5 m6 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m2 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m3 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m4 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m5 _ => ?_
  rw [Finset.sum_comm]

 
theorem sixth_moment_six_label {q : ℕ} [NeZero q] (t : (ZMod q)ˣ → ZMod q → ℂ) :
    ((∑ z : (ZMod q)ˣ, ‖∑ m : ZMod q, t z m‖ ^ 6 : ℝ) : ℂ) =
      ∑ m1, ∑ m2, ∑ m3, ∑ m4, ∑ m5, ∑ m6, ∑ z : (ZMod q)ˣ,
        t z m1 * t z m2 * t z m3 * star (t z m4) * star (t z m5) * star (t z m6) := by
  rw [Complex.ofReal_sum]
  have h1 : (∑ z : (ZMod q)ˣ, ((‖∑ m : ZMod q, t z m‖ ^ 6 : ℝ) : ℂ)) =
      ∑ z : (ZMod q)ˣ, ∑ m1, ∑ m2, ∑ m3, ∑ m4, ∑ m5, ∑ m6,
        t z m1 * t z m2 * t z m3 * star (t z m4) * star (t z m5) * star (t z m6) :=
    Finset.sum_congr rfl fun z _ => norm_sum_pow_six (fun m => t z m)
  rw [h1]
  exact sum_z_inside (fun z m1 m2 m3 m4 m5 m6 =>
    t z m1 * t z m2 * t z m3 * star (t z m4) * star (t z m5) * star (t z m6))

 

section Prime
variable {p : ℕ} [Fact p.Prime] (χ : AddChar (ZMod p) ℂ)

 
def shortFourier (z : Root p) (h : ZMod p) : ℂ :=
  ∑ m : ZMod p, correctedColumn χ z m * χ (-(h * m))

 
private theorem sum_zmod_eq_sum_units (g : ZMod p → ℂ) (hg : g 0 = 0) :
    (∑ m : ZMod p, g m) = ∑ m : Root p, g (m : ZMod p) := by
  have e1 : (∑ m : ZMod p, g m) = ∑ m ∈ univ.erase (0 : ZMod p), g m := by
    rw [← Finset.sum_erase_add _ _ (mem_univ 0), hg, add_zero]
  have e2 : (∑ m : Root p, g (m : ZMod p)) = ∑ m ∈ univ.erase (0 : ZMod p), g m := by
    refine Finset.sum_bij (fun m _ => (m : ZMod p)) ?_ ?_ ?_ ?_
    · intro m _
      exact mem_erase.mpr ⟨Units.ne_zero m, mem_univ _⟩
    · intro m₁ _ m₂ _ hh
      exact Units.ext hh
    · intro t ht
      obtain ⟨ht0, _⟩ := mem_erase.mp ht
      exact ⟨Units.mk0 t ht0, mem_univ _, by simp⟩
    · intro m _
      rfl
  rw [e1, e2]

 
private theorem shortFourier_eq (hi : Function.Injective χ) (z : Root p) (h : ZMod p) :
    shortFourier χ z h =
      (∑ h' : Root p, trace3 χ (-z * h') * ram χ ((h' : ZMod p) - h)) /
        (Real.sqrt p : ℂ) := by
  unfold shortFourier
  have hconv : (∑ m : ZMod p, correctedColumn χ z m * χ (-(h * m))) =
      ∑ m : Root p, correctedColumn χ z (m : ZMod p) * χ (-(h * (m : ZMod p))) := by
    refine sum_zmod_eq_sum_units (fun m => correctedColumn χ z m * χ (-(h * m))) ?_
    rw [correctedColumn_zero χ z, zero_mul]
  rw [hconv]
  have hcc : ∀ m : Root p, correctedColumn χ z (m : ZMod p) =
      normalizedTransform3 χ (-z) (m : ZMod p) := by
    intro m
    simpa only [neg_neg] using (normalizedTransform3_eq_correctedColumn χ hi (-z) m).symm
  simp_rw [hcc]
  have hm : ∀ h' : Root p,
      (∑ m : Root p, (trace3 χ (-z * h') * χ ((m : ZMod p) * (h' : ZMod p))) *
        χ (-(h * (m : ZMod p)))) =
      trace3 χ (-z * h') * ram χ ((h' : ZMod p) - h) := by
    intro h'
    have t : (∑ m : Root p, χ ((m : ZMod p) * (h' : ZMod p)) * χ (-(h * (m : ZMod p)))) =
        ram χ ((h' : ZMod p) - h) := by
      unfold ram phase
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    have s : (∑ m : Root p, (trace3 χ (-z * h') * χ ((m : ZMod p) * (h' : ZMod p))) *
        χ (-(h * (m : ZMod p)))) =
        trace3 χ (-z * h') * ∑ m : Root p, χ ((m : ZMod p) * (h' : ZMod p)) *
          χ (-(h * (m : ZMod p))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [s, t]
  have s0 : (∑ m : Root p, normalizedTransform3 χ (-z) (m : ZMod p) * χ (-(h * (m : ZMod p)))) =
      (∑ m : Root p, ∑ h' : Root p, (trace3 χ (-z * h') * χ ((m : ZMod p) * (h' : ZMod p))) *
        χ (-(h * (m : ZMod p)))) / (Real.sqrt p : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold normalizedTransform3 transform3
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    refine congrArg (· / (Real.sqrt p : ℂ)) (Finset.sum_congr rfl fun h' _ => ?_)
    simp only [phase]
  have s1 : (∑ m : Root p, ∑ h' : Root p,
      (trace3 χ (-z * h') * χ ((m : ZMod p) * (h' : ZMod p))) * χ (-(h * (m : ZMod p)))) =
      ∑ h' : Root p, trace3 χ (-z * h') * ram χ ((h' : ZMod p) - h) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ => hm h'
  rw [s0, s1]

 
theorem sum_trace3 (hi : Function.Injective χ) (B : Root p) :
    (∑ h' : Root p, trace3 χ (B * h')) = -(p : ℂ)⁻¹ := by
  have hbij : (∑ h' : Root p, trace3 χ (B * h')) = ∑ A : Root p, trace3 χ A := by
    rw [← Equiv.sum_comp (Equiv.mulLeft B) (fun A : Root p => trace3 χ A)]
    rfl
  rw [hbij]
  have h2 : ∀ A : Root p, trace3 χ A =
      (∑ u : Root p, ∑ v : Root p,
        χ ((u : ZMod p) + (v : ZMod p) + ((A / (u * v) : Root p) : ZMod p))) / (p : ℂ) := by
    intro A
    unfold trace3 complete phase
    refine congrArg (· / (p : ℂ)) (Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => ?_)
    rw [one_mul, one_mul, one_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  have h1 : (∑ A : Root p, trace3 χ A) =
      (∑ A : Root p, ∑ u : Root p, ∑ v : Root p,
        χ ((u : ZMod p) + (v : ZMod p) + ((A / (u * v) : Root p) : ZMod p))) / (p : ℂ) := by
    simp_rw [h2]
    rw [← Finset.sum_div]
  rw [h1]
  have h3 : (∑ A : Root p, ∑ u : Root p, ∑ v : Root p,
      χ ((u : ZMod p) + (v : ZMod p) + ((A / (u * v) : Root p) : ZMod p))) =
      ∑ u : Root p, ∑ v : Root p, χ ((u : ZMod p) + (v : ZMod p)) *
        ram χ ((↑((u * v)⁻¹) : ZMod p)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have t : (∑ A : Root p,
        χ ((u : ZMod p) + (v : ZMod p) + ((A / (u * v) : Root p) : ZMod p))) =
        χ ((u : ZMod p) + (v : ZMod p)) * ram χ ((↑((u * v)⁻¹) : ZMod p)) := by
      unfold ram phase
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [div_eq_mul_inv, Units.val_mul]
      ring
    rw [t]
  rw [h3]
  have h4 : (∑ u : Root p, ∑ v : Root p, χ ((u : ZMod p) + (v : ZMod p)) *
      ram χ ((↑((u * v)⁻¹) : ZMod p))) =
      -(∑ u : Root p, ∑ v : Root p, χ ((u : ZMod p) + (v : ZMod p))) := by
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [ram_indicator χ hi, ite_eq_right (Units.ne_zero ((u * v)⁻¹))]
    ring
  rw [h4]
  have h5 : (∑ u : Root p, ∑ v : Root p, χ ((u : ZMod p) + (v : ZMod p))) = 1 := by
    have t := sum_sum_units χ hi 1 one_ne_zero
    rw [← t]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [one_mul]
  rw [h5]
  ring

 
theorem shortFourier_unit (hi : Function.Injective χ) (z h : Root p) :
    shortFourier χ z (h : ZMod p) =
      (Real.sqrt p : ℂ) * trace3 χ (-z * h) + threeHalfInv p := by
  rw [shortFourier_eq χ hi z (h : ZMod p)]
  simp_rw [ram_indicator χ hi]
  have h2 : (∑ h' : Root p, trace3 χ (-z * h') *
      ((p : ℂ) * (if (h' : ZMod p) - (h : ZMod p) = 0 then 1 else 0) - 1)) =
      (p : ℂ) * trace3 χ (-z * h) - ∑ h' : Root p, trace3 χ (-z * h') := by
    have s : (∑ h' : Root p, trace3 χ (-z * h') *
        ((p : ℂ) * (if (h' : ZMod p) - (h : ZMod p) = 0 then 1 else 0) - 1)) =
        (p : ℂ) * (∑ h' : Root p,
          if (h' : ZMod p) - (h : ZMod p) = 0 then trace3 χ (-z * h') else 0) -
          ∑ h' : Root p, trace3 χ (-z * h') := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h' _ => ?_
        split_ifs <;> ring
      · refine Finset.sum_congr rfl fun h' _ => by ring
    rw [s]
    have s2 : (∑ h' : Root p,
        if (h' : ZMod p) - (h : ZMod p) = 0 then trace3 χ (-z * h') else 0) =
        trace3 χ (-z * h) := by
      rw [Finset.sum_eq_single h]
      · rw [ite_eq_left (sub_self _)]
      · intro h' _ hh'
        rw [ite_eq_right]
        intro h0
        apply hh'
        apply Units.ext
        exact sub_eq_zero.mp h0
      · intro h0
        exact absurd (mem_univ _) h0
    rw [s2]
  rw [h2, sum_trace3 χ hi (-z)]
  have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    have hpos : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos.le
    have h1 : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hpos
    exact_mod_cast h1
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hsp : (Real.sqrt p : ℂ) ≠ 0 := by
    intro h0
    have : (p : ℂ) = 0 := by rw [← hsq, h0, mul_zero]
    exact hp this
  have hthree : threeHalfInv p = (p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ := by
    unfold threeHalfInv
    rw [mul_inv]
  rw [hthree]
  calc ((p : ℂ) * trace3 χ (-z * h) - -((p : ℂ)⁻¹)) / (Real.sqrt p : ℂ)
      = (p : ℂ) * trace3 χ (-z * h) / (Real.sqrt p : ℂ) +
          (p : ℂ)⁻¹ / (Real.sqrt p : ℂ) := by ring
    _ = (Real.sqrt p : ℂ) * trace3 χ (-z * h) + (p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          congr 1
          calc (p : ℂ) * trace3 χ (-z * h) * (Real.sqrt p : ℂ)⁻¹
              = ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * trace3 χ (-z * h) *
                  (Real.sqrt p : ℂ)⁻¹ := by rw [hsq]
            _ = (Real.sqrt p : ℂ) * trace3 χ (-z * h) *
                  ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)⁻¹) := by ring
            _ = (Real.sqrt p : ℂ) * trace3 χ (-z * h) := by
                  rw [mul_inv_cancel₀ hsp, mul_one]

 
theorem shortFourier_zero (hi : Function.Injective χ) (z : Root p) :
    shortFourier χ z 0 = threeHalfInv p := by
  rw [shortFourier_eq χ hi z 0]
  simp_rw [sub_zero, ram_indicator χ hi, ite_eq_right (Units.ne_zero _)]
  have h2 : (∑ h' : Root p, trace3 χ (-z * h') * ((p : ℂ) * 0 - 1)) =
      -∑ h' : Root p, trace3 χ (-z * h') := by
    have : (∑ h' : Root p, trace3 χ (-z * h') * ((p : ℂ) * 0 - 1)) =
        ((p : ℂ) * 0 - 1) * ∑ h' : Root p, trace3 χ (-z * h') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => by ring
    rw [this]
    ring
  have hthree : threeHalfInv p = (p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ := by
    unfold threeHalfInv
    rw [mul_inv]
  rw [h2, sum_trace3 χ hi (-z), hthree, neg_neg, div_eq_mul_inv]

 
theorem shortFourier_unit_normalized (hi : Function.Injective χ) (z h : Root p) :
    shortFourier χ z (h : ZMod p) / (p : ℂ) =
      (Real.sqrt p : ℂ)⁻¹ * (trace3 χ (-z * h) + ((p : ℂ)⁻¹) ^ 2) := by
  rw [shortFourier_unit χ hi z h]
  have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    have hpos : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos.le
    have h1 : Real.sqrt p * Real.sqrt p = (p : ℝ) := Real.mul_self_sqrt hpos
    exact_mod_cast h1
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hsp : (Real.sqrt p : ℂ) ≠ 0 := by
    intro h0
    have : (p : ℂ) = 0 := by rw [← hsq, h0, mul_zero]
    exact hp this
  have hthree : threeHalfInv p = (p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ := by
    unfold threeHalfInv
    rw [mul_inv]
  rw [hthree]
  calc ((Real.sqrt p : ℂ) * trace3 χ (-z * h) + (p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹) / (p : ℂ)
      = (Real.sqrt p : ℂ) * trace3 χ (-z * h) / (p : ℂ) +
          (p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ / (p : ℂ) := by ring
    _ = (Real.sqrt p : ℂ)⁻¹ * trace3 χ (-z * h) +
          (Real.sqrt p : ℂ)⁻¹ * ((p : ℂ)⁻¹) ^ 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          congr 1
          · calc (Real.sqrt p : ℂ) * trace3 χ (-z * h) * (p : ℂ)⁻¹
                = (Real.sqrt p : ℂ) * trace3 χ (-z * h) *
                    ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ))⁻¹ := by rw [hsq]
              _ = trace3 χ (-z * h) * ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)⁻¹) *
                    (Real.sqrt p : ℂ)⁻¹ := by ring
              _ = trace3 χ (-z * h) * (Real.sqrt p : ℂ)⁻¹ := by
                    rw [mul_inv_cancel₀ hsp, mul_one]
              _ = (Real.sqrt p : ℂ)⁻¹ * trace3 χ (-z * h) := by ring
          · calc (p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ * (p : ℂ)⁻¹
                = (Real.sqrt p : ℂ)⁻¹ * ((p : ℂ)⁻¹ * (p : ℂ)⁻¹) := by ring
              _ = (Real.sqrt p : ℂ)⁻¹ * ((p : ℂ)⁻¹) ^ 2 := by ring
    _ = (Real.sqrt p : ℂ)⁻¹ * (trace3 χ (-z * h) + ((p : ℂ)⁻¹) ^ 2) := by ring

 
theorem shortFourier_zero_normalized (hi : Function.Injective χ) (z : Root p) :
    shortFourier χ z 0 / (p : ℂ) =
      ((p : ℂ) ^ 2 * (Real.sqrt p : ℂ))⁻¹ := by
  rw [shortFourier_zero χ hi z]
  have hthree : threeHalfInv p = (p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ := by
    unfold threeHalfInv
    rw [mul_inv]
  rw [hthree, div_eq_mul_inv, mul_inv, sq, mul_inv]
  ring

end Prime

#print axioms sum_trace3
#print axioms sum_cube
#print axioms norm_sum_pow_six
#print axioms sum_z_inside
#print axioms sixth_moment_six_label
#print axioms sum_zmod_eq_sum_units
#print axioms shortFourier_eq
#print axioms shortFourier_unit
#print axioms shortFourier_zero
#print axioms shortFourier_unit_normalized
#print axioms shortFourier_zero_normalized

end PrimeGap37.ExtSixthMean
end
