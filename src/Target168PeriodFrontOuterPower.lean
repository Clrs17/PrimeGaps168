import Target168PeriodFrontOuterTail

/-! target168_periodfront_outer.md §7. The per-square error is uniformly
O(x^(-103)), with the Schwartz seminorm and exact label dependence. -/
noncomputable section
open Finset PrimeGap186
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Outer
open Opening

theorem short_norm_cap {x c C W N : ℝ} {k : ℕ} {β : ℕ →₀ ℂ}
    (hx : 1≤x) (hc : 0<c) (hn : 1≤N) (hw : 0≤W)
    (hu : (top C N:ℝ) ≤ x^(2:ℝ)) (hd : supported x N c C W k β) :
    shortNorm β ≤ W*x^(2+3*k) := by
  have h0 := zero_lt_one.trans_le hx
  have hlog := Real.log_nonneg hx
  have hℓ : Real.log x ≤ x := (Real.log_le_sub_one_of_pos h0).trans (sub_le_self _ zero_le_one)
  rw [Real.rpow_two] at hu
  have hs := top_support hc (zero_lt_one.trans_le hn) hd
  have hcard := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hcard
  have h : (β.support.card:ℝ) ≤ x^2 := (Nat.cast_le.mpr hcard).trans hu
  have hf (n : ℕ) (hn' : n ∈ β.support) : ‖β n‖ ≤ W*(x^2)^k*x^k := by
    have he : (n.divisors.card:ℝ) ≤ x^2 := (Nat.cast_le.mpr
      ((Nat.card_divisors_le_self n).trans (mem_Icc.mp (hs hn')).2)).trans hu
    exact (hd n hn').2.2.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) he _) hw)
      (pow_le_pow_left₀ hlog hℓ _) (by positivity) (by positivity))
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [pow_add,pow_mul _ 3 k]
  ring

theorem tail_power {x ξ W Y Z D : ℝ} {k J : ℕ}
    (hx : 1≤x) (_hw : 0≤W) (hy : 0≤Y) (hz : 0≤Z) (hd : 0≤D)
    (hs : Y ≤ x) (hb : Z ≤ W*x^(2+3*k))
    (hj : (111:ℝ)+6*k ≤ ξ*J) :
    4*(Y^3 * Z^2 * (D*x/(x^ξ/8)^J)) ≤ 4*D*8^J*W^2/x^103 := by
  have h0 := zero_lt_one.trans_le hx
  have hv : x^(111+6*k) ≤ (x^ξ)^J := by
    rw [← Real.rpow_mul_natCast h0.le,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    exact hj
  have ha := mul_le_mul (pow_le_pow_left₀ hy hs 3)
    (pow_le_pow_left₀ hz hb 2) (sq_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ha (by positivity)) (by norm_num : (0:ℝ)≤4)).trans ?_
  rw [div_pow,div_div_eq_mul_div,←mul_div_assoc,←mul_div_assoc]
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [pow_add,pow_add,pow_mul _ 3 k,pow_mul _ 6 k]
  ring

set_option maxHeartbeats 800000 in
theorem band_price {S : Finset (ℕ × ℕ)} {x G a b : ℕ} {sm : Finset ℕ} {w : ℕ → ℝ}
    {M N ξ R Q c C W : ℝ} {ψ : 𝓢(ℝ,ℂ)} {z : ℕ × ℕ → ℂ} {β : ℕ →₀ ℂ} {k J : ℕ}
    (hx : 1<x) (hm : 1≤M) (hn : 1≤N) (hr : 0<R)
    (hc : 0<c) (hw : 0≤W) (hu : (top C N:ℝ) ≤ (x:ℝ)^(2:ℝ))
    (hβ : supported x N c C W k β)
    (hψ : HasCompactSupport ψ) (hs : sampled sm w M ψ)
    (hd : ∀ p ∈ S, Bounds x N p)
    (hbox : ∀ p ∈ S, (p.1:ℝ) ≤ 2*Q ∧ (p.2:ℝ) ≤ 2*R)
    (hG : 0<G) (ha : a.Coprime G) (hb : b.Coprime G)
    (hg : ∀ p ∈ S, p.1*p.2 ∣ G) (hz : ∀ p ∈ S, ‖z p‖ = 1)
    (hj : (111:ℝ)+6*k ≤ ξ*J) :
    ‖high S β z M ψ a b - bandHigh S β z ((x:ℝ)^ξ*R*Q^2/M) M ψ a b‖ ≤
      4*tailConstant ψ J*8^J*W^2/(x:ℝ)^103 := by
  have h1 : (1:ℝ)<x := by exact_mod_cast hx
  have h0 := zero_lt_one.trans h1
  have ht : 0<(x:ℝ)^ξ/8 := by positivity
  have he := high_tail hx hm ht hr hψ hs hd hbox hG ha hb hg hz β J
  rw [show 8*((x:ℝ)^ξ/8)=(x:ℝ)^ξ by ring] at he
  exact he.trans (tail_power h1.le hw (Nat.cast_nonneg _)
    (by unfold shortNorm; positivity) (tail_nn ψ J)
    (card_coarse hx hd) (short_norm_cap h1.le hc hn hw hu hβ) hj)

#print axioms short_norm_cap
#print axioms tail_power
#print axioms band_price
end PrimeGap37.PeriodFront.Outer

