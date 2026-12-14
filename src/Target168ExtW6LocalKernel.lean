import Target168RoughCRT

/-!
The finite kernels in Song--Yue 10:1005--1020 and 80:1551--1569.
The character and rank-three sum are exactly `RoughInitial.phase` and
`RoughInitial.trace3`; no geometric bound is assumed here.
-/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtW6

open RoughInitial

/-- Weight-zero normalized rank-two Kloosterman sum. -/
def trace2 {q : ℕ} [NeZero q] (χ : AddChar (ZMod q) ℂ) (A : Root q) : ℂ :=
  (∑ u, phase χ 1 u * phase χ A (1/u)) / (Real.sqrt q : ℂ)

/-- The complete additive transform `T_q(A,d)` of the original rank-three sum. -/
def transform3 {q : ℕ} [NeZero q] (χ : AddChar (ZMod q) ℂ)
    (A : Root q) (d : ZMod q) : ℂ :=
  ∑ h, trace3 χ (A*h) * phase χ d h

/-- The scalar `q^{-1/2}T_q(A,d)` used for the moving rows. -/
def normalizedTransform3 {q : ℕ} [NeZero q] (χ : AddChar (ZMod q) ℂ)
    (A : Root q) (d : ZMod q) : ℂ :=
  transform3 χ A d / (Real.sqrt q : ℂ)

/-- Exact complex value of `q^{-3/2}` for a positive integer modulus. -/
def threeHalfInv (q : ℕ) : ℂ := ((q : ℂ) * (Real.sqrt q : ℂ))⁻¹

@[simp] theorem norm_phase {q : ℕ} [NeZero q] (χ : AddChar (ZMod q) ℂ)
    (h : ZMod q) (u : Root q) : ‖phase χ h u‖ = 1 := by
  exact AddChar.norm_apply χ (h * (u : ZMod q))

theorem trace2_norm_le {q : ℕ} [NeZero q] (χ : AddChar (ZMod q) ℂ) (A : Root q) :
    ‖trace2 χ A‖ ≤ (Nat.totient q : ℝ) / Real.sqrt q := by
  unfold trace2
  rw [norm_div]
  have hn : ‖(Real.sqrt q : ℂ)‖ = Real.sqrt q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hn]
  apply (div_le_div_of_nonneg_right (norm_sum_le univ _)
    (Real.sqrt_nonneg _)).trans_eq
  simp only [norm_mul, norm_phase, mul_one, sum_const, card_univ, nsmul_eq_mul,
    ZMod.card_units_eq_totient]

theorem transform3_expand {q : ℕ} [NeZero q] (χ : AddChar (ZMod q) ℂ)
    (A : Root q) (d : ZMod q) :
    transform3 χ A d =
      (∑ r : Root q, ∑ u : Root q, ∑ v : Root q,
        χ ((u : ZMod q) + (v : ZMod q) + ((A*r : Root q) : ZMod q) +
          d * ((r : ZMod q) * (u : ZMod q) * (v : ZMod q)))) / (q : ℂ) := by
  let e : (Root q × Root q × Root q) ≃ (Root q × Root q × Root q) :=
    { toFun := fun x => (x.1*x.2.1*x.2.2, x.2)
      invFun := fun x => (x.1/(x.2.1*x.2.2), x.2)
      left_inv := by rintro ⟨r,u,v⟩; simp [mul_assoc]
      right_inv := by rintro ⟨h,u,v⟩; simp [div_eq_mul_inv, mul_assoc] }
  let F : Root q × Root q × Root q → ℂ := fun x =>
    phase χ 1 x.2.1 * phase χ 1 x.2.2 *
      phase χ 1 (A*x.1/(x.2.1*x.2.2)) * phase χ d x.1
  let G : Root q × Root q × Root q → ℂ := fun x =>
    χ ((x.2.1 : ZMod q) + (x.2.2 : ZMod q) + ((A*x.1 : Root q) : ZMod q) +
      d * ((x.1 : ZMod q) * (x.2.1 : ZMod q) * (x.2.2 : ZMod q)))
  have hFG (x : Root q × Root q × Root q) : F (e x) = G x := by
    rcases x with ⟨r,u,v⟩
    simp only [e, F, G, Equiv.coe_fn_mk, phase, one_mul]
    have hA : A*(r*u*v)/(u*v) = A*r := by
      rw [show A*(r*u*v) = (A*r)*(u*v) by ac_rfl, mul_div_cancel_right]
    rw [hA]
    simp only [Units.val_mul]
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  unfold transform3 trace3 complete
  simp only [div_mul_eq_mul_div, sum_mul]
  rw [← sum_div]
  apply congrArg (fun z : ℂ => z / (q : ℂ))
  change (∑ h, ∑ u, ∑ v, F (h,u,v)) = ∑ r, ∑ u, ∑ v, G (r,u,v)
  have hF : (∑ x, F x) = ∑ h, ∑ u, ∑ v, F (h,u,v) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun h _ => ?_
    exact Fintype.sum_prod_type' (fun u v => F (h,u,v))
  have hG : (∑ x, G x) = ∑ r, ∑ u, ∑ v, G (r,u,v) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    exact Fintype.sum_prod_type' (fun u v => G (r,u,v))
  calc
    _ = ∑ x, F x := hF.symm
    _ = ∑ x, F (e x) := (Equiv.sum_comp e F).symm
    _ = ∑ x, G x := sum_congr rfl fun x _ => hFG x
    _ = _ := hG

section Prime
variable {p : ℕ} [Fact p.Prime] (χ : AddChar (ZMod p) ℂ)

private theorem sqrt_prime_ne_zero : (Real.sqrt p : ℂ) ≠ 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : Real.sqrt p ≠ 0 := Real.sqrt_ne_zero'.mpr hp
  exact_mod_cast hs

private theorem prime_cast_ne_zero : (p : ℂ) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).pos.ne'

private theorem ram_indicator (hi : Function.Injective χ) (k : ZMod p) :
    ram χ k = (p : ℂ) * (if k = 0 then 1 else 0) - 1 := by
  by_cases hk : k = 0
  · subst k
    rw [ram_zero, ite_eq_left rfl]
    rw [Nat.totient_prime Fact.out]
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
    push_cast [Nat.cast_sub hp]
    ring
  · rw [prime_ram χ hi hk, ite_eq_right hk]
    ring

private theorem expanded_ram (χ : AddChar (ZMod p) ℂ) (A d : Root p) :
    (∑ r : Root p, ∑ u : Root p, ∑ v : Root p,
      χ ((u : ZMod p) + (v : ZMod p) + ((A*r : Root p) : ZMod p) +
        (d : ZMod p) * ((r : ZMod p) * (u : ZMod p) * (v : ZMod p)))) =
    ∑ r : Root p, ∑ u : Root p,
      χ ((u : ZMod p) + ((A*r : Root p) : ZMod p)) *
        ram χ (1 + ((d*r : Root p) : ZMod p) * (u : ZMod p)) := by
  refine sum_congr rfl fun r _ => ?_
  refine sum_congr rfl fun u _ => ?_
  unfold ram
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [phase, Units.val_mul]
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem sum_root_add (hi : Function.Injective χ) (A : Root p) :
    (∑ r : Root p, ∑ u : Root p,
      χ ((u : ZMod p) + ((A*r : Root p) : ZMod p))) = 1 := by
  have inner (r : Root p) :
      (∑ u : Root p, χ ((u : ZMod p) + ((A*r : Root p) : ZMod p))) =
        ram χ 1 * phase χ (A : ZMod p) r := by
    unfold ram phase
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    simp only [AddChar.map_add_eq_mul, Units.val_mul, one_mul]
  simp_rw [inner]
  rw [← mul_sum]
  change ram χ 1 * ram χ (A : ZMod p) = 1
  rw [prime_ram χ hi (one_ne_zero : (1 : ZMod p) ≠ 0),
    prime_ram χ hi (Units.ne_zero A)]
  ring

private theorem frequency_support (d r u : Root p) :
    (1 : ZMod p) + ((d*r : Root p) : ZMod p) * (u : ZMod p) = 0 ↔
      u = -(1/(d*r)) := by
  have hdr : ((d*r : Root p) : ZMod p) ≠ 0 := Units.ne_zero _
  constructor
  · intro h
    apply Units.ext
    simp only [Units.val_neg, one_div]
    have hm : ((d*r : Root p) : ZMod p) * (u : ZMod p) = -1 := by
      linear_combination h
    calc
      (u : ZMod p) = ((d*r : Root p) : ZMod p)⁻¹ *
          (((d*r : Root p) : ZMod p) * (u : ZMod p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hdr, one_mul]
      _ = -((d*r : Root p) : ZMod p)⁻¹ := by rw [hm]; ring
    rw [ZMod.inv_coe_unit]
  · intro hu
    subst u
    simp only [Units.val_neg, one_div, ← ZMod.inv_coe_unit]
    rw [mul_neg, mul_inv_cancel₀ hdr]
    ring

private theorem frequency_sum (χ : AddChar (ZMod p) ℂ) (A d r : Root p) :
    (∑ u : Root p, χ ((u : ZMod p) + ((A*r : Root p) : ZMod p)) *
      (if (1 : ZMod p) + ((d*r : Root p) : ZMod p) * (u : ZMod p) = 0
        then 1 else 0)) =
      χ ((-(1/(d*r)) : Root p) + ((A*r : Root p) : ZMod p)) := by
  have point (u : Root p) :
      χ ((u : ZMod p) + ((A*r : Root p) : ZMod p)) *
        (if (1 : ZMod p) + ((d*r : Root p) : ZMod p) * (u : ZMod p) = 0
          then 1 else 0) =
      if u = -(1/(d*r)) then χ ((u : ZMod p) + ((A*r : Root p) : ZMod p)) else 0 := by
    by_cases hu : u = -(1/(d*r))
    · subst u
      have hz := (frequency_support d r (-(1/(d*r)))).mpr rfl
      rw [ite_eq_left hz, mul_one, ite_eq_left rfl]
    · have hz : ¬(1 : ZMod p) + ((d*r : Root p) : ZMod p) * (u : ZMod p) = 0 := by
        intro h
        exact hu ((frequency_support d r u).mp h)
      rw [ite_eq_right hz, mul_zero, ite_eq_right hu]
  simp_rw [point]
  exact Fintype.sum_ite_eq' (-(1/(d*r)))
    (fun u : Root p => χ ((u : ZMod p) + ((A*r : Root p) : ZMod p)))

private theorem dual_sum (χ : AddChar (ZMod p) ℂ) (A d : Root p) :
    (∑ r : Root p, χ ((-(1/(d*r)) : Root p) + ((A*r : Root p) : ZMod p))) =
      ∑ s : Root p, phase χ 1 s * phase χ ((-A/d : Root p) : ZMod p) (1/s) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft A)
    (fun s => phase χ 1 s * phase χ ((-A/d : Root p) : ZMod p) (1/s))]
  refine sum_congr rfl fun r _ => ?_
  simp only [phase, one_mul, Equiv.coe_mulLeft]
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_neg, one_div,
    ← ZMod.inv_coe_unit]
  field_simp [Units.ne_zero A, Units.ne_zero d, Units.ne_zero r]
  ring

theorem transform3_nonzero (hi : Function.Injective χ) (A d : Root p) :
    transform3 χ A (d : ZMod p) =
      (Real.sqrt p : ℂ) * trace2 χ (-A/d) - (p : ℂ)⁻¹ := by
  rw [transform3_expand, expanded_ram]
  have hexpand :
      (∑ r : Root p, ∑ u : Root p,
        χ ((u : ZMod p) + ((A*r : Root p) : ZMod p)) *
          ram χ (1 + ((d*r : Root p) : ZMod p) * (u : ZMod p))) =
      (p : ℂ) * (∑ r : Root p, ∑ u : Root p,
        χ ((u : ZMod p) + ((A*r : Root p) : ZMod p)) *
          (if (1 : ZMod p) + ((d*r : Root p) : ZMod p) * (u : ZMod p) = 0
            then 1 else 0)) -
      ∑ r : Root p, ∑ u : Root p,
        χ ((u : ZMod p) + ((A*r : Root p) : ZMod p)) := by
    calc
      _ = ∑ r : Root p, ∑ u : Root p,
          ((p : ℂ) * (χ ((u : ZMod p) + ((A*r : Root p) : ZMod p)) *
            (if (1 : ZMod p) + ((d*r : Root p) : ZMod p) * (u : ZMod p) = 0
              then 1 else 0)) - χ ((u : ZMod p) + ((A*r : Root p) : ZMod p))) := by
        refine sum_congr rfl fun r _ => ?_
        refine sum_congr rfl fun u _ => ?_
        rw [ram_indicator χ hi]
        ring
      _ = _ := by simp only [sum_sub_distrib, ← mul_sum]
  rw [hexpand]
  have hsupp :
      (∑ r : Root p, ∑ u : Root p,
        χ ((u : ZMod p) + ((A*r : Root p) : ZMod p)) *
          (if (1 : ZMod p) + ((d*r : Root p) : ZMod p) * (u : ZMod p) = 0
            then 1 else 0)) =
      ∑ r : Root p, χ ((-(1/(d*r)) : Root p) + ((A*r : Root p) : ZMod p)) := by
    refine sum_congr rfl fun r _ => ?_
    exact frequency_sum χ A d r
  rw [hsupp, sum_root_add χ hi A, dual_sum]
  unfold trace2
  field_simp [prime_cast_ne_zero (p := p), sqrt_prime_ne_zero (p := p)]

theorem normalizedTransform3_nonzero (hi : Function.Injective χ) (A d : Root p) :
    normalizedTransform3 χ A (d : ZMod p) = trace2 χ (-A/d) - threeHalfInv p := by
  unfold normalizedTransform3 threeHalfInv
  rw [transform3_nonzero χ hi]
  field_simp [prime_cast_ne_zero (p := p), sqrt_prime_ne_zero (p := p)]

theorem transform3_zero (hi : Function.Injective χ) (A : Root p) :
    transform3 χ A 0 = -(p : ℂ)⁻¹ := by
  unfold transform3 trace3
  simp only [phase_zero, mul_one]
  rw [← sum_div]
  change (∑ h, complete χ ((Equiv.mulLeft A) h) 1 1 1) / (p : ℂ) = _
  rw [Equiv.sum_comp (Equiv.mulLeft A)
    (fun B => complete χ B 1 1 1), complete_all]
  rw [prime_ram χ hi (one_ne_zero : (1 : ZMod p) ≠ 0)]
  ring

theorem normalizedTransform3_zero (hi : Function.Injective χ) (A : Root p) :
    normalizedTransform3 χ A 0 = -threeHalfInv p := by
  unfold normalizedTransform3 threeHalfInv
  rw [transform3_zero χ hi]
  field_simp [prime_cast_ne_zero (p := p), sqrt_prime_ne_zero (p := p)]

end Prime

section CRT
variable {f q : ℕ} [NeZero f] [NeZero q]
variable (h : Nat.Coprime f q) (χ : AddChar (ZMod (f*q)) ℂ)

private theorem f_cast_ne_zero : (f : ℂ) ≠ 0 := by
  exact_mod_cast (NeZero.pos f).ne'

private theorem q_cast_ne_zero : (q : ℂ) ≠ 0 := by
  exact_mod_cast (NeZero.pos q).ne'

theorem trace3_crt (A : Root (f*q)) :
    trace3 χ A = trace3 (PeriodFront.Gram.fstPart h χ) (split h A).1 *
      trace3 (PeriodFront.Gram.sndPart h χ) (split h A).2 := by
  unfold trace3
  rw [complete_crt h χ]
  simp only [map_one, Prod.fst_one, Prod.snd_one]
  push_cast
  field_simp [f_cast_ne_zero (f := f), q_cast_ne_zero (q := q)]

theorem transform3_crt (A : Root (f*q)) (d : ZMod (f*q)) :
    transform3 χ A d =
      transform3 (PeriodFront.Gram.fstPart h χ) (split h A).1
        ((ZMod.chineseRemainder h d).1) *
      transform3 (PeriodFront.Gram.sndPart h χ) (split h A).2
        ((ZMod.chineseRemainder h d).2) := by
  let L := fun u : Root f =>
    trace3 (PeriodFront.Gram.fstPart h χ) ((split h A).1*u) *
      phase (PeriodFront.Gram.fstPart h χ) ((ZMod.chineseRemainder h d).1) u
  let R := fun v : Root q =>
    trace3 (PeriodFront.Gram.sndPart h χ) ((split h A).2*v) *
      phase (PeriodFront.Gram.sndPart h χ) ((ZMod.chineseRemainder h d).2) v
  have hm (w : Root (f*q)) :
      trace3 χ (A*w) * phase χ d w = L (split h w).1 * R (split h w).2 := by
    unfold L R
    rw [trace3_crt h χ, phase_crt h χ, map_mul]
    simp only [Prod.fst_mul, Prod.snd_mul]
    ac_rfl
  unfold transform3
  simp_rw [hm]
  have e := (split h).toEquiv.sum_comp (fun z => L z.1 * R z.2)
  rw [Fintype.sum_prod_type] at e
  refine e.trans ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]

theorem normalizedTransform3_crt (A : Root (f*q)) (d : ZMod (f*q)) :
    normalizedTransform3 χ A d =
      normalizedTransform3 (PeriodFront.Gram.fstPart h χ) (split h A).1
        ((ZMod.chineseRemainder h d).1) *
      normalizedTransform3 (PeriodFront.Gram.sndPart h χ) (split h A).2
        ((ZMod.chineseRemainder h d).2) := by
  have hfR : (0 : ℝ) < f := by exact_mod_cast NeZero.pos f
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hf : (Real.sqrt f : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr hfR
  have hq : (Real.sqrt q : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr hqR
  have hsR : Real.sqrt ((f*q : ℕ) : ℝ) = Real.sqrt f * Real.sqrt q := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg f)]
  have hs : (Real.sqrt ((f*q : ℕ) : ℝ) : ℂ) =
      (Real.sqrt f : ℂ) * (Real.sqrt q : ℂ) := by
    exact_mod_cast hsR
  unfold normalizedTransform3
  rw [transform3_crt h χ, hs]
  field_simp [hf, hq]

end CRT

#print axioms trace2_norm_le
#print axioms transform3_expand
#print axioms transform3_nonzero
#print axioms normalizedTransform3_nonzero
#print axioms transform3_zero
#print axioms normalizedTransform3_zero
#print axioms trace3_crt
#print axioms transform3_crt
#print axioms normalizedTransform3_crt
end PrimeGap37.ExtW6
end
