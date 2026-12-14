import Target168PeriodFrontOuterMain

/-! target168_periodfront_outer.md §18. Uniform subpower control
of the actual shorter coefficients, after the fixed support restriction. -/
noncomputable section
open Filter PrimeGap186
namespace PrimeGap37.PeriodFront.Outer

theorem short_cap {W ε : ℝ} (k : ℕ) (hw : 0≤W) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 0<n → (n:ℝ)≤x^(2:ℝ) →
      W*(n.divisors.card:ℝ)^k*(Real.log x)^k ≤ x^ε := by
  let δ := ε/(4*((k:ℝ)+1))
  have hδ : 0<δ := by unfold δ; positivity
  have hρ : 2*δ*(k:ℝ) < ε := by
    unfold δ
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨L,hL,h⟩ := exists_card_divisors_bound hδ
  have ha := log_power _ _ 1 (W*L^k) 0 k hρ zero_lt_one
  filter_upwards [eventually_gt_atTop (1:ℝ),ha] with x hx hx'
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  intro n hn hn'
  have hd : (n.divisors.card:ℝ) ≤ L*x^((2:ℝ)*δ) := by
    rw [Real.rpow_mul hx₀.le]
    exact (h n hn.ne').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hn' hδ.le) hL.le)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hd k) hw)
    (pow_nonneg hl.le k)).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast hx₀.le]
  rw [div_one,neg_zero,Real.rpow_zero,mul_one] at hx'
  apply le_of_mul_le_mul_left _ hx₀
  refine le_trans (le_of_eq ?_) hx'
  ring

theorem short_subpower {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W ε : ℝ} {k s : ℕ}
    (u : EitherSide active M N α β c C W k s) (hε : 0<ε) :
    ∀ᶠ x : ℕ in atTop, ∀ i, active x i → ∀ n ∈ (β x i).support, ‖β x i n‖≤(x:ℝ)^ε := by
  filter_upwards [asymptotic_scales C,u.data,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (short_cap k u.bound hε)] with x hx hd ht
  intro i hi n hn
  have hv := hd i hi
  have hb := hv.2.2.2.2.2
  obtain ⟨_,hN,_,hu,_⟩ := top_pair (show 1≤(x:ℝ) by exact_mod_cast hx.1.le)
    u.upper hx.2.1 hv
  have hz := Finset.mem_Icc.mp (top_support u.lower (zero_lt_one.trans_le hN) hb hn)
  exact (hb n hn).2.2.trans (ht n hz.1 ((Nat.cast_le.mpr hz.2).trans hu))

#print axioms short_cap
#print axioms short_subpower
#print axioms PrimeGap186.exists_card_divisors_bound
end PrimeGap37.PeriodFront.Outer
