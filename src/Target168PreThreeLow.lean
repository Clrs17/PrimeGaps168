import Target168PreThreeClip
/-! Original tricolour smooth window. Peel the last smooth axis only
for the low-modulus BV bound, before taking any absolute values. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PreUX ExtU PreDirect PreU
open PeriodFront.Outer (shortSW supported)
set_option maxHeartbeats 2100000
variable {X R u v w n i j k : ℕ}

theorem clipped_sw (e : ℕ) (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ R w : ℕ, 1 ≤ R → (R:ℝ) ≤ Real.log X ^ e →
    (X:ℝ)^(0.125:ℝ) ≤ center R w →
    shortSW X (center R w) A 1 1 (clipped X (sample R w)) := by
  filter_upwards [real_window e,sw_absorb A,eventually_gt_atTop 1] with X hi ha hx
  intro R w hR hr hN q r a hq hr' hu
  rw [clip_axis hR]
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have ht := zero_lt_one.trans (theta_range hR).1
  have hw : 0 < center R w := pow_pos ht _
  have hl := (Real.rpow_le_rpow_of_exponent_le hx'.le
    (by norm_num : (0.05:ℝ) ≤ 0.125)).trans hN
  have hlow : (1:ℝ) ≤ 8*center R w/center R w :=
    (one_le_div hw).mpr (by linarith)
  have hlarge := Real.one_le_rpow hx'.le (by norm_num : (0:ℝ) ≤ 0.01)
  refine (hi R hR hr w _ _ le_rfl ?_ q r a hq hr' hu).trans ?_
  · exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  refine le_trans ?_ (ha _ _ _ hw.le hl (Nat.cast_nonneg _))
  have hz : 0 ≤ 12*(X:ℝ)^(0.01:ℝ)*((q*r).divisors.card:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (tau_mono (Nat.mul_pos hq hr')
    (dvd_mul_left r q)) (by positivity : 0 ≤ 12*(X:ℝ)^(0.01:ℝ))).trans ?_
  exact (le_mul_of_one_le_left hz hlarge).trans (le_mul_of_one_le_left (by positivity) hlow)

structure LowKey where
  R : ℕ
  w : ℕ
  left : ℕ → ℝ

def LowKey.N (_ : ℕ) (s : LowKey) := center s.R s.w
def LowKey.M (X : ℕ) (s : LowKey) := (X:ℝ)/s.N X
def LowKey.α (X : ℕ) (s : LowKey) := clipped X s.left
def LowKey.β (X : ℕ) (s : LowKey) := clipped X (sample s.R s.w)

structure LowKey.Live (e k X : ℕ) (s : LowKey) : Prop where
  res : 32 ≤ s.R
  cap : (s.R:ℝ) ≤ Real.log X^e
  lower : (X:ℝ)^(0.125:ℝ) ≤ s.N X
  upper : s.N X ≤ (X:ℝ)^(0.5:ℝ)
  weight : bounded X k s.left
  sides : ∀ n, 0 < n → s.left n ≠ 0 → (X:ℝ) ≤ 16*n*s.N X ∧ (n:ℝ)*s.N X ≤ 8*X

theorem low_uniform (e k : ℕ) :
    UniformEighth (LowKey.Live e k) LowKey.M LowKey.N LowKey.α LowKey.β
      (1/16) 8 1 k 1 := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_⟩
  · filter_upwards [eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)] with X hx hL
    intro s h
    have hr : 1 ≤ s.R := le_trans (by decide) h.res
    have hx' : (1:ℝ) < X := by exact_mod_cast hx
    have hp := zero_lt_one.trans hx'
    have hn : 0 < s.N X := lt_of_lt_of_le (by positivity : 0 < (X:ℝ)^(0.125:ℝ)) h.lower
    have hmn : s.M X * s.N X = X := div_mul_cancel₀ _ hn.ne'
    have hN := h.lower
    have hM : (X:ℝ)^((1:ℝ)/8) ≤ s.M X := by
      refine (le_div_iff₀ hn).mpr ((mul_le_mul_of_nonneg_left h.upper (by positivity)).trans ?_)
      rw [← Real.rpow_add hp]
      exact (Real.rpow_le_rpow_of_exponent_le hx'.le (by norm_num : (1:ℝ)/8+0.5 ≤ 1)).trans_eq
        (Real.rpow_one _)
    refine ⟨by rw [hmn];linarith,by rw [hmn];linarith,hM,?_,?_,?_⟩
    · norm_num at hN ⊢
      exact hN
    · intro n hmem
      obtain ⟨h₁,h₂⟩ := clip_mem hmem
      obtain ⟨hs,hs'⟩ := h.sides n (mem_Icc.mp h₁).1 h₂
      refine ⟨?_,?_,?_⟩
      · exact le_of_mul_le_mul_right (by rw [mul_assoc,hmn];linarith) hn
      · exact le_of_mul_le_mul_right (by rw [mul_assoc,hmn];linarith) hn
      simp only [LowKey.α,clipped,Finsupp.onFinset_apply,h₁,ite_true,
        Complex.norm_real,Real.norm_eq_abs,one_mul]
      exact h.weight n (mem_Icc.mp h₁).1
    intro n hmem
    obtain ⟨h₁,h₂⟩ := clip_mem hmem
    obtain ⟨hs,hs'⟩ := sample_size hr h₂
    change s.N X ≤ 2*n at hs
    change (n:ℝ) ≤ 2*s.N X at hs'
    refine ⟨by linarith,by linarith,?_⟩
    simp only [LowKey.β,clipped,Finsupp.onFinset_apply,h₁,ite_true,
      Complex.norm_real,Real.norm_eq_abs,one_mul]
    have hb := bump_bound hr ((n:ℝ)/center s.R s.w)
    rw [abs_of_nonneg (show 0 ≤ sample s.R s.w n from hb.1)]
    exact hb.2.trans (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (PreX.tau_one (mem_Icc.mp h₁).1)) (one_le_pow₀ hL))
  intro A _
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [clipped_sw e A] with X h
  exact fun s hs => h _ _ (le_trans (by decide) hs.res) hs.cap hs.lower

#print axioms clipped_sw
#print axioms low_uniform
end PrimeGap37.PreThree
end
