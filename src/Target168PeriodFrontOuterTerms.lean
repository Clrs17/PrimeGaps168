import Target168PeriodFrontOuterPrice
import Target168PeriodFrontDiagonal
import Target168PeriodFrontZeroSaving
import Target168PeriodFrontLongProfile

/-! target168_periodfront_outer.md §§4–6. The diagonal and the signed
off-diagonal continuous zero frequency on the same transferred family. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Outer
open Opening

theorem asymptotic_scales (C : ℝ) :
    ∀ᶠ x : ℕ in atTop, 1<x ∧ C*(C+1) ≤ (x:ℝ) ∧ 1 ≤ Real.log x := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (C*(C+1))),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Real.exp 1))]
    with x hx hx' hx''
  exact ⟨hx,hx',by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx''⟩

theorem diagonal_saving {c C W B : ℝ} (k : ℕ) (hc : 0<c) (hC : 1≤C) (hW : 0≤W)
    (hB : 0≤B) (A : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      ∀ (M N : ℝ) (α β : ℕ →₀ ℂ) (φ : ℝ → ℝ) (R : ℕ) (S : Finset (ℕ × ℕ)),
      valid x M N c C W k α β → (∀ t, |φ t| ≤ B) → 0<R →
      (R:ℝ) ≤ (x:ℝ)^(-0.000001:ℝ)*N →
      (∀ p ∈ S, Bounds x N p) →
      ∀ z : ℕ × ℕ → ℂ, (∀ p ∈ S, ‖z p‖ = 1) →
      ∀ a i j : ℕ,
        ‖diagonal (longSupport M (C+1)) (longWeight M φ) S β z a i j‖ ≤
          M * N^2 / R * (Real.log x)^(-A) := by
  obtain ⟨K,hK,h⟩ := diagonal_price k 0.0000001 (by norm_num)
  let F := (C+1)^2*C
  have hF : 0<F := by unfold F; positivity
  let D := K*W^2*B*F^(0.0000001:ℝ)*(24*F+1)
  have ht := log_power 0.0000001 0.000001 C D A (2*k+4)
    (by norm_num) (zero_lt_one.trans_le hC)
  filter_upwards [asymptotic_scales C,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ht] with x hx hs
  intro M N α β φ R S hd hφ hR hr hb z hz a i j
  obtain ⟨hx',hcx,hlog⟩ := hx
  have h1 : (1:ℝ)<x := by exact_mod_cast hx'
  have h0 := zero_lt_one.trans h1
  obtain ⟨hm,hn,_,_,hmn⟩ := top_pair h1.le hC hcx hd
  have hl := zero_le_one.trans hlog
  have hu := cap_level hx' (show (0:ℝ)≤0.2 by norm_num) (by norm_num)
  have hv := cap_level hx' (show (0:ℝ)≤0.5 by norm_num) (by norm_num)
  have hβ := hd.2.2.2.2.2
  have hsupp := top_support hc (zero_lt_one.trans_le hn) hβ
  have hsize : ∀ n ∈ β.support,
      ‖β n‖ ≤ W*(Real.log x)^k*(n.divisors.card:ℝ)^k := fun n hn' => by
    rw [mul_right_comm]
    exact (hβ n hn').2.2
  have hfin := h S (longSupport M (C+1)) (longWeight M φ) β z
    (top C M) (top C N) (shortTop x) (longTop x) (W*(Real.log x)^k) B
    (by positivity) hB (by exact Subset.rfl) hsupp hsize
    (fun m _ => hφ _) (fun p hp => (hz p hp).le)
    (fun p hp => ⟨(hb p hp).centre.1,(hb p hp).first,
      (hb p hp).centre.2.2.1,(hb p hp).second⟩)
    (fun p hp => (hb p hp).centre.2.2.2.2) a i j
  have hen := diagonal_envelope (k:=k) h0 (show (0:ℝ)≤0.0000001 by norm_num) hK hW hB
    hlog hu.1 hv.1 hu.2 hv.2 (Nat.cast_nonneg _) hF hmn (coarse_product hx')
  refine hfin.trans (hen.trans (hs.trans ?_))
  exact mul_le_mul_of_nonneg_right (diagonal_scale h0 (zero_lt_one.trans_le hm)
    (zero_lt_one.trans_le hn) (Nat.cast_pos.mpr hR) hd.1 hr) (by positivity)

theorem zero_saving {c C W : ℝ} (k : ℕ) (hc : 0<c) (hC : 1≤C) (hW : 0≤W) (A : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      ∀ (M N : ℝ) (α β : ℕ →₀ ℂ) (φ : ℝ → ℝ) (ψ : 𝓢(ℝ,ℂ)) (R : ℕ) (S : Finset (ℕ × ℕ)),
      valid x M N c C W k α β →
      0 < ∑ m ∈ longSupport M (C+1), longWeight M φ m →
      0<R → (R:ℝ) ≤ (x:ℝ)^(-0.000001:ℝ)*N →
      (∀ p ∈ S, Bounds x N p) → (∀ p ∈ S, R ≤ p.2 ∧ p.2 ≤ 2*R) →
      ∀ z : ℕ × ℕ → ℂ, (∀ p ∈ S, ‖z p‖ = 1) →
      ∀ a b : ℕ, (∀ p ∈ S, (a*a*b).Coprime (p.1*p.2)) →
        ‖contrast (away S β z M ψ a 0) a b‖ ≤
          ‖(𝓕 ψ) 0‖*(C+1)^2 * (M*N^2/R) * (Real.log x)^(-A) := by
  have h := continuous_zero_saving A (k:ℝ) 2 0.0000005 1 W 1 k
    (by norm_num) (by norm_num) (by norm_num) hW (by norm_num)
  filter_upwards [asymptotic_scales C,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h] with x hx hs
  intro M N α β φ ψ R S hd hw hR hr hb hbox z hz a b ha
  obtain ⟨hx',hcx,hlog⟩ := hx
  have h1 : (1:ℝ)<x := by exact_mod_cast hx'
  have h0 := zero_lt_one.trans h1
  have hl := zero_le_one.trans hlog
  obtain ⟨hm,hn,_,hnt,_⟩ := top_pair h1.le hC hcx hd
  have hN := top_bounds hC hn
  have hβ := hd.2.2.2.2.2
  have hq : (x:ℝ) ≤ (x:ℝ)^(2:ℝ) := by
    rw [Real.rpow_two,pow_two]
    exact le_mul_of_one_le_left h0.le h1.le
  have hr' : (R:ℝ) ≤ 1*(x:ℝ)^(-2*(0.0000005:ℝ))*(top C N:ℝ) := by
    rw [one_mul,show (-2:ℝ)*0.0000005=-0.000001 by norm_num]
    exact hr.trans (mul_le_mul_of_nonneg_left hN.1 (by positivity))
  have hS : ∀ p ∈ S, 1≤p.1 ∧ p.1≤x ∧ R≤p.2 ∧ p.2≤2*R ∧ p.1.Coprime p.2 := by
    intro p hp
    obtain ⟨hp₁,hp₂,_,_,hcp⟩ := (hb p hp).centre
    rw [Real.rpow_one,Nat.floor_natCast] at hp₂
    exact ⟨hp₁,hp₂,(hbox p hp).1,(hbox p hp).2,hcp⟩
  have h' := hs (longSupport M (C+1)) (longWeight M φ) S β z (top C N) R x a a b M ψ
    hN.2.2 hR (zero_lt_one.trans hx') (zero_lt_one.trans_le hm) hw
    (top_support hc (zero_lt_one.trans_le hn) hβ)
    (fun n hn' => by rw [Real.rpow_natCast]; exact (hβ n hn').2.2)
    (fun p hp => (hz p hp).le) hS ha (fun p hp => (hb p hp).rough) hnt hq hr'
  rw [one_mul] at h'
  refine h'.trans ?_
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hN.2.1 2
  calc
    _ ≤ M*‖(𝓕 ψ) 0‖*((C+1)*N)^2/(R:ℝ)*(Real.log x)^(-A) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by ring

#print axioms asymptotic_scales
#print axioms diagonal_saving
#print axioms zero_saving
end PrimeGap37.PeriodFront.Outer
