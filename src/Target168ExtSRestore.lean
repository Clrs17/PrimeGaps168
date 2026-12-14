import Target168ExtSBand
import Target168PeriodFrontMargins
import PrimeGaps186

/-! research/dhl37/target168_periodfront_bilinear.md §6 (12) and §7,
research/dhl37/target168_rough_inverse.md §7.

The exponent accounting of (12) with μ = 10⁻⁶ and ξ = 10⁻¹⁰, the margin
−μ + 32ξ, and the normalization of §7: κ = (c,ℓ), J = Q/c, the two positive
quantities R κ J² N/(V' c) and R κ J² N V' c, the restoration of M_* N κ/c,
the cost of the ℓ-sum and of ∑_{c≤2Q} τ(c)³/c. -/

noncomputable section
open Finset PrimeGap182Audit
namespace PrimeGap37.ExtS
open PrimeGap37.PeriodFront.Bilinear

/-! ### The exponent accounting (12) -/

/-- Bilinear (12): with μ = 10⁻⁶ and ξ = drift = 10⁻¹⁰ the three powers of the
dyadic box, after the loss x^(4ξ), are at most 3 x^(−μ+32ξ).  The three
hypotheses are exactly the conclusion of `Margins.shifted_three`. -/
theorem twelve {x C u b P : ℝ} (hx : 1 ≤ x)
    (h1 : C + (b-P)/2 ≤ -0.000001 + 26*drift)
    (h2 : C + (u-3*b)/4 ≤ -0.000285 + 19*drift)
    (h3 : C + (u-b)/4 - P/2 ≤ -0.0075 + 28*drift) :
    x^(4*drift) * (x^(C+(b-P)/2) + x^(C+(u-3*b)/4) + x^(C+(u-b)/4-P/2)) ≤
      3 * x^(-0.000001 + 32*drift) := by
  have hx0 : 0 < x := by linarith
  have e1 : x^(4*drift) * x^(C+(b-P)/2) ≤ x^(-0.000001 + 32*drift) := by
    rw [← Real.rpow_add hx0]
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    unfold drift at *
    linarith
  have e2 : x^(4*drift) * x^(C+(u-3*b)/4) ≤ x^(-0.000001 + 32*drift) := by
    rw [← Real.rpow_add hx0]
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    unfold drift at *
    linarith
  have e3 : x^(4*drift) * x^(C+(u-b)/4-P/2) ≤ x^(-0.000001 + 32*drift) := by
    rw [← Real.rpow_add hx0]
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    unfold drift at *
    linarith
  rw [mul_add, mul_add]
  linarith

/-- The same statement for the actual dyadic box of `Margins`. -/
theorem twelve_of_box {γ t σ v b t' σ' v' b' x : ℝ} (hx : 1 ≤ x)
    (z : Input t γ σ v b) (w : Box t σ v b t' σ' v' b') :
    let h' := 2*t'-1+σ'
    let u' := period t' γ σ' v'
    let P' := u'+h'+v'-γ
    let C' := u'/2+h'+v'-γ
    x^(4*drift) * (x^(C'+(b'-P')/2) + x^(C'+(u'-3*b')/4) + x^(C'+(u'-b')/4-P'/2)) ≤
      3 * x^(-0.000001 + 32*drift) := by
  intro h' u' P' C'
  exact twelve hx (shifted_three z w).1 (shifted_three z w).2.1 (shifted_three z w).2.2

/-- The margin of §6: for x large enough the fixed constant of the outer sum is
absorbed by 0.1μ − 32ξ > 0, so that C x^(−μ+32ξ) ≤ x^(−0.9μ). -/
theorem margin_absorb {C x : ℝ} (hx : 1 ≤ x)
    (hb : C ≤ x^((0.1*0.000001 - 32*0.0000000001 : ℝ))) :
    C * x^((-0.000001 + 32*0.0000000001 : ℝ)) ≤ x^((-0.9*0.000001 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hexp : (-0.000001 + 32*0.0000000001 : ℝ) =
      (-0.9*0.000001 : ℝ) + (-(0.1*0.000001 - 32*0.0000000001 : ℝ)) := by norm_num
  rw [hexp, Real.rpow_add hx0, Real.rpow_neg hx0.le]
  have hpos : 0 < x^((0.1*0.000001 - 32*0.0000000001 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hle : C * (x^((0.1*0.000001 - 32*0.0000000001 : ℝ)))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hpos).mpr hb
  calc C * (x^((-0.9*0.000001 : ℝ)) * (x^((0.1*0.000001 - 32*0.0000000001 : ℝ)))⁻¹)
      = x^((-0.9*0.000001 : ℝ)) * (C * (x^((0.1*0.000001 - 32*0.0000000001 : ℝ)))⁻¹) := by ring
    _ ≤ x^((-0.9*0.000001 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hx0.le _)
    _ = x^((-0.9*0.000001 : ℝ)) := mul_one _

/-! ### The normalization of §7 -/

/-- The two normalized positive quantities of §4 and §7, with the saving z² on
the second one, have the product (z R κ J² N)²; after the square root and the
factor M_* c/(R Q²) this is exactly M_* N κ/c. -/
theorem kappa_restore {M R Q κ N V' c z : ℝ} (hV : 0 < V') (hc : 0 < c) (hr : 0 < R)
    (hq : 0 < Q) (hκ : 0 ≤ κ) (hN : 0 ≤ N) (hz : 0 ≤ z) :
    Real.sqrt ((R*κ*((Q/c)^2/V')*N/c) * (z^2*R*κ*((Q/c)^2/V')*V'^2*c*N)) * (M*c/(R*Q^2)) =
      z*M*N*κ/c := by
  have hsq : (R*κ*((Q/c)^2/V')*N/c) * (z^2*R*κ*((Q/c)^2/V')*V'^2*c*N) =
      (z*R*κ*(Q/c)^2*N)^2 :=
    second_square (c:=c) (R:=R) (κ:=κ) (J:=Q/c) (V:=V') (N:=N) (z:=z) hV hc
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity), mul_comm]
  exact restore (c:=c) (M:=M) (R:=R) (Q:=Q) (κ:=κ) (N:=N) (z:=z) hr hq hc

/-- The cost of the c-sum of §7: ∑_{c≤2Q} τ(c)³/c ≤ (1+log 2Q)⁸, from the
already verified `PrimeGap186.sum_card_divisors_pow_div_le_log_pow`. -/
theorem c_sum (Q : ℕ) :
    (∑ c ∈ Finset.Icc 1 (2*Q), ((c.divisors.card : ℝ)^3)/(c:ℝ)) ≤
      (1 + Real.log ((2*Q:ℕ):ℝ))^(2^3) :=
  PrimeGap186.sum_card_divisors_pow_div_le_log_pow 3 (2*Q)

/-- The positive half of the ℓ-sum of §7:
∑_{ℓ∈S} (c,ℓ) ≤ L τ(c) for S ⊆ (0,L]. -/
theorem ell_sum_pos {c L : ℕ} (hc : 0 < c) {S : Finset ℕ}
    (hS : ∀ ℓ ∈ S, 0 < ℓ ∧ ℓ ≤ L) :
    (∑ ℓ ∈ S, ((Nat.gcd c ℓ : ℕ) : ℝ)) ≤ (L:ℝ) * (c.divisors.card : ℝ) := by
  have h1 : ∀ ℓ ∈ S, ((Nat.gcd c ℓ : ℕ) : ℝ) ≤
      ∑ j ∈ c.divisors, if j ∣ ℓ then (j:ℝ) else 0 := by
    intro ℓ _
    have hg_mem : Nat.gcd c ℓ ∈ c.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left c ℓ, hc.ne'⟩
    have hg_dvd : Nat.gcd c ℓ ∣ ℓ := Nat.gcd_dvd_right c ℓ
    calc ((Nat.gcd c ℓ : ℕ) : ℝ)
        = ∑ j ∈ ({Nat.gcd c ℓ} : Finset ℕ), (if j ∣ ℓ then (j:ℝ) else 0) := by
            simp [hg_dvd]
      _ ≤ ∑ j ∈ c.divisors, (if j ∣ ℓ then (j:ℝ) else 0) := by
            have hnn : ∀ j ∈ c.divisors, 0 ≤ (if j ∣ ℓ then (j:ℝ) else 0) := by
              intro j _
              split_ifs <;> positivity
            have hsingle := Finset.single_le_sum hnn hg_mem
            simpa [hg_dvd] using hsingle
  have h2 : (∑ ℓ ∈ S, ∑ j ∈ c.divisors, if j ∣ ℓ then (j:ℝ) else 0) =
      ∑ j ∈ c.divisors, (j:ℝ) * ((S.filter (fun ℓ => j ∣ ℓ)).card : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    calc (∑ ℓ ∈ S, if j ∣ ℓ then (j:ℝ) else 0)
        = ∑ ℓ ∈ S.filter (fun ℓ => j ∣ ℓ), (j:ℝ) := by rw [Finset.sum_filter]
      _ = (S.filter (fun ℓ => j ∣ ℓ)).card • (j:ℝ) := by simp only [Finset.sum_const]
      _ = (j:ℝ) * ((S.filter (fun ℓ => j ∣ ℓ)).card : ℝ) := by rw [nsmul_eq_mul, mul_comm]
  have h3 : ∀ j ∈ c.divisors, ((S.filter (fun ℓ => j ∣ ℓ)).card : ℝ) ≤ ((L/j : ℕ) : ℝ) := by
    intro j hj
    obtain ⟨hjdvd, _⟩ := Nat.mem_divisors.mp hj
    have hjpos : 0 < j := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      obtain ⟨k,hk⟩ := hjdvd
      rw [h0, zero_mul] at hk
      exact hc.ne' hk
    have hcard : (S.filter (fun ℓ => j ∣ ℓ)).card ≤ (Finset.Icc 1 (L/j)).card := by
      refine Finset.card_le_card_of_injOn (fun ℓ => ℓ / j) ?_ ?_
      · intro ℓ hℓ
        obtain ⟨hℓS, hjℓ⟩ := Finset.mem_filter.mp hℓ
        obtain ⟨hℓpos, hℓL⟩ := hS ℓ hℓS
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact Nat.div_pos (Nat.le_of_dvd hℓpos hjℓ) hjpos
        · exact Nat.div_le_div_right hℓL
      · intro ℓ₁ h₁ ℓ₂ h₂ heq
        obtain ⟨_, h₁d⟩ := Finset.mem_filter.mp h₁
        obtain ⟨_, h₂d⟩ := Finset.mem_filter.mp h₂
        have hmul : ℓ₁ / j * j = ℓ₂ / j * j := congrArg (fun t => t * j) heq
        rw [Nat.div_mul_cancel h₁d, Nat.div_mul_cancel h₂d] at hmul
        exact hmul
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact_mod_cast hcard
  calc (∑ ℓ ∈ S, ((Nat.gcd c ℓ : ℕ) : ℝ))
      ≤ ∑ ℓ ∈ S, ∑ j ∈ c.divisors, if j ∣ ℓ then (j:ℝ) else 0 := sum_le_sum h1
    _ = ∑ j ∈ c.divisors, (j:ℝ) * ((S.filter (fun ℓ => j ∣ ℓ)).card : ℝ) := h2
    _ ≤ ∑ j ∈ c.divisors, (j:ℝ) * ((L/j : ℕ) : ℝ) :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h3 j hj) (Nat.cast_nonneg j)
    _ ≤ ∑ j ∈ c.divisors, (L:ℝ) := by
        refine sum_le_sum fun j _ => ?_
        have hnat : j * (L/j) ≤ L := Nat.mul_div_le L j
        exact_mod_cast hnat
    _ = (L:ℝ) * (c.divisors.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The full ℓ-sum of §7 over the signed displacements:
∑_{0<|ℓ|≤L} (c,ℓ) ≤ 2 L τ(c). -/
theorem ell_sum {c L : ℕ} (hc : 0 < c) {S : Finset ℤ}
    (hS : ∀ ℓ ∈ S, ℓ ≠ 0 ∧ |ℓ| ≤ (L:ℤ)) :
    (∑ ℓ ∈ S, ((Nat.gcd c ℓ.natAbs : ℕ) : ℝ)) ≤ 2 * (L:ℝ) * (c.divisors.card : ℝ) := by
  have hpos : ∀ ℓ ∈ S, 0 < ℓ.natAbs ∧ ℓ.natAbs ≤ L := by
    intro ℓ hℓ
    obtain ⟨hne,habs⟩ := hS ℓ hℓ
    refine ⟨Int.natAbs_pos.mpr hne, ?_⟩
    have hcast : (ℓ.natAbs : ℤ) = |ℓ| := Int.natCast_natAbs ℓ
    have hle : (ℓ.natAbs : ℤ) ≤ (L:ℤ) := hcast.trans_le habs
    exact Int.ofNat_le.mp hle
  have hinj_pos : Set.InjOn (fun ℓ : ℤ => ℓ.natAbs) ↑(S.filter (fun ℓ => 0 < ℓ)) := by
    intro ℓ₁ h₁ ℓ₂ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    have hc₁ : (ℓ₁.natAbs : ℤ) = ℓ₁ := by rw [Int.natCast_natAbs, abs_of_pos h₁.2]
    have hc₂ : (ℓ₂.natAbs : ℤ) = ℓ₂ := by rw [Int.natCast_natAbs, abs_of_pos h₂.2]
    have hcast : (ℓ₁.natAbs : ℤ) = (ℓ₂.natAbs : ℤ) := by exact_mod_cast heq
    omega
  have hinj_neg : Set.InjOn (fun ℓ : ℤ => ℓ.natAbs) ↑(S.filter (fun ℓ => ¬ 0 < ℓ)) := by
    intro ℓ₁ h₁ ℓ₂ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    have hne₁ : ℓ₁ ≠ 0 := (hS ℓ₁ h₁.1).1
    have hlt₁ : ℓ₁ < 0 := by omega
    have hlt₂ : ℓ₂ < 0 := by have hne₂ : ℓ₂ ≠ 0 := (hS ℓ₂ h₂.1).1; omega
    have hc₁ : (ℓ₁.natAbs : ℤ) = -ℓ₁ := by rw [Int.natCast_natAbs, abs_of_neg hlt₁]
    have hc₂ : (ℓ₂.natAbs : ℤ) = -ℓ₂ := by rw [Int.natCast_natAbs, abs_of_neg hlt₂]
    have hcast : (ℓ₁.natAbs : ℤ) = (ℓ₂.natAbs : ℤ) := by exact_mod_cast heq
    omega
  have hpart_pos : (∑ ℓ ∈ S.filter (fun ℓ => 0 < ℓ), ((Nat.gcd c ℓ.natAbs : ℕ) : ℝ)) ≤
      (L:ℝ) * (c.divisors.card : ℝ) := by
    have himg : (∑ n ∈ (S.filter (fun ℓ => 0 < ℓ)).image (fun ℓ : ℤ => ℓ.natAbs),
          ((Nat.gcd c n : ℕ) : ℝ)) =
        ∑ ℓ ∈ S.filter (fun ℓ => 0 < ℓ), ((Nat.gcd c ℓ.natAbs : ℕ) : ℝ) :=
      Finset.sum_image hinj_pos
    rw [← himg]
    refine ell_sum_pos hc ?_
    intro n hn
    obtain ⟨ℓ,hℓ,hnℓ⟩ := Finset.mem_image.mp hn
    obtain ⟨hℓS,_⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨h1,h2⟩ := hpos ℓ hℓS
    exact ⟨hnℓ ▸ h1, hnℓ ▸ h2⟩
  have hpart_neg : (∑ ℓ ∈ S.filter (fun ℓ => ¬ 0 < ℓ), ((Nat.gcd c ℓ.natAbs : ℕ) : ℝ)) ≤
      (L:ℝ) * (c.divisors.card : ℝ) := by
    have himg : (∑ n ∈ (S.filter (fun ℓ => ¬ 0 < ℓ)).image (fun ℓ : ℤ => ℓ.natAbs),
          ((Nat.gcd c n : ℕ) : ℝ)) =
        ∑ ℓ ∈ S.filter (fun ℓ => ¬ 0 < ℓ), ((Nat.gcd c ℓ.natAbs : ℕ) : ℝ) :=
      Finset.sum_image hinj_neg
    rw [← himg]
    refine ell_sum_pos hc ?_
    intro n hn
    obtain ⟨ℓ,hℓ,hnℓ⟩ := Finset.mem_image.mp hn
    obtain ⟨hℓS,_⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨h1,h2⟩ := hpos ℓ hℓS
    exact ⟨hnℓ ▸ h1, hnℓ ▸ h2⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun ℓ : ℤ => 0 < ℓ)
    (fun ℓ : ℤ => ((Nat.gcd c ℓ.natAbs : ℕ) : ℝ))).symm
  rw [hsplit]
  linarith

#print axioms twelve
#print axioms twelve_of_box
#print axioms margin_absorb
#print axioms kappa_restore
#print axioms c_sum
#print axioms ell_sum_pos
#print axioms ell_sum
end PrimeGap37.ExtS
