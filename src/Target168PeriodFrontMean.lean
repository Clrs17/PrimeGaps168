import Target168PreUObjects
import PrimeGaps186
import Target168PeriodFrontDyadic

/-! target168_periodfront_outer.md §§1–2. Natural-x labels with the
original uniform support, bound and coprime Siegel–Walfisz hypotheses.
Reuse 186:115179 with T = 1 and θ = .499999. -/
noncomputable section
open Finset Filter PrimeGap186 Classical
namespace PrimeGap37.PeriodFront.Outer
open Bilinear

-- Reused from Target168PreUObjects



def valid (x M N c C W : ℝ) (k : ℕ) (α β : ℕ →₀ ℂ) : Prop :=
  x/C ≤ M*N ∧ M*N ≤ C*x ∧ x^(0.3:ℝ) ≤ M ∧ x^(0.3:ℝ) ≤ N ∧
  supported x M c C W k α ∧ supported x N c C W k β

-- Reused from Target168PreUObjects




variable {ι : Type*}

structure Uniform (active : ℕ → ι → Prop) (M N : ℕ → ι → ℝ)
    (α β : ℕ → ι → ℕ →₀ ℂ) (c C W : ℝ) (k s : ℕ) : Prop where
  lower : 0<c
  upper : 1≤C
  bound : 0≤W
  data : ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
    valid x (M x i) (N x i) c C W k (α x i) (β x i)
  sw : ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ x : ℕ in atTop, ∀ i, active x i → shortSW x (N x i) A K s (β x i)

-- Reused from Target168PreUObjects









variable {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ} {α β : ℕ → ι → ℕ →₀ ℂ}
  {k s : ℕ} {c C W : ℝ}

-- Reused from Target168PreUObjects















theorem valid_real (u : Uniform active M N α β c C W k s) :
    ∀ᶠ x : ℝ in atTop, ∀ i,
      valid x (scaleReal active M x i) (scaleReal active N x i) c C W k
        (coeffReal active α x i) (coeffReal active β x i) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_nat_floor_atTop (α:=ℝ)).eventually u.data] with x hx hd
  intro i
  by_cases hi : atLabel active x i
  · rw [scaleReal,scaleReal,coeffReal,coeffReal,ite_eq_left hi,ite_eq_left hi,
      ite_eq_left hi,ite_eq_left hi]
    have h := hd i hi.2
    exact Eq.mp (congrArg (fun t => valid t (M ⌊x⌋₊ i) (N ⌊x⌋₊ i)
      c C W k (α ⌊x⌋₊ i) (β ⌊x⌋₊ i)) hi.1.symm) h
  rw [scaleReal,scaleReal,coeffReal,coeffReal,ite_eq_right hi,ite_eq_right hi,
    ite_eq_right hi,ite_eq_right hi]
  have hs : x^(0.3:ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h0 := zero_le_one.trans hx
  unfold valid
  rw [Real.mul_self_sqrt h0]
  exact ⟨div_le_self h0 u.upper,le_mul_of_one_le_left h0 u.upper,
    hs,hs,by simp [supported],by simp [supported]⟩

theorem sw_real (u : Uniform active M N α β c C W k s) (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℝ in atTop, ∀ i,
      shortSW x (scaleReal active N x i) A K s (coeffReal active β x i) := by
  obtain ⟨K,hK,h⟩ := u.sw A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_nat_floor_atTop (α:=ℝ)).eventually h] with x hx hd
  intro i
  by_cases hi : atLabel active x i
  · rw [scaleReal,coeffReal,ite_eq_left hi,ite_eq_left hi]
    have ht := hd i hi.2
    exact Eq.mp (congrArg (fun t => shortSW t (N ⌊x⌋₊ i)
      A K s (β ⌊x⌋₊ i)) hi.1.symm) ht
  rw [scaleReal,coeffReal,ite_eq_right hi,ite_eq_right hi]
  intro q r a _ _ _
  simp only [Finsupp.filter_zero,fullDiscrepancy,progressionMass,reducedMass,
    Finsupp.support_zero,sum_empty,zero_div,sub_zero,norm_zero]
  have hl := Real.log_nonneg hx
  positivity

-- Reused from Target168PreUObjects



theorem mean_saving (u : Uniform active M N α β c C W k s) (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, permitted x p) →
      ∀ a : ℕ, (∀ p ∈ S, a.Coprime (p.1*p.2)) →
        (∑ p ∈ S, ‖meanTerm (finiteConvolution (α x i) (β x i)) p.1 p.2 a‖) ≤
          K*x/(Real.log x)^A := by
  obtain ⟨X₀,hX⟩ := eventually_atTop.mp ((eventually_ge_atTop (Real.exp 1)).and (valid_real u))
  have hX₀ := (hX X₀ le_rfl).1
  have h := balanced_bv_meanTerm_uniform_log_saving
    (scaleReal active M) (scaleReal active N) (coeffReal active α) (coeffReal active β)
    c C W 0.3 X₀ k s u.lower u.upper u.bound (by norm_num) hX₀
    (fun x hx i => by
      obtain ⟨hl,hr,hm,hn,_⟩ := (hX x hx).2 i
      exact ⟨hl,hr,hm,hn⟩)
    (fun x hx i => by
      obtain ⟨_,_,_,_,h₁,h₂⟩ := (hX x hx).2 i
      exact ⟨fun n hn => ⟨(h₁ n hn).1,(h₁ n hn).2.1⟩,
        fun n hn => ⟨(h₂ n hn).1,(h₂ n hn).2.1⟩⟩)
    (fun x hx i n => by
      obtain ⟨_,_,_,_,h₁,h₂⟩ := (hX x hx).2 i
      have hx' := Real.one_le_exp_iff.mpr zero_le_one |>.trans (hX x hx).1
      exact ⟨global_bound u.bound hx' h₁ n,global_bound u.bound hx' h₂ n⟩)
    (fun B hB => by
      obtain ⟨L,hL,hb⟩ := sw_real u B hB
      obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop X₀).and hb)
      exact ⟨L,T,hL,(hT T le_rfl).1,fun x hx => (hT x hx).2⟩)
    1 0.499999 (by norm_num) (by norm_num) A hA
  obtain ⟨K,X,hK,_,hh⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop X)] with x hx
  intro i hi S hs a ha
  have ht := hh x hx i S hs a ha
  rw [coeff_nat hi,coeff_nat hi] at ht
  exact ht

theorem level {x m : ℕ} (hx : 1<x) (hm : 0 < m) {t : ℝ} (ht : logAt x m ≤ t) :
    m ≤ ⌊(x:ℝ)^t⌋₊ := by
  have h1 : (1:ℝ)<x := by exact_mod_cast hx
  have hp := zero_lt_one.trans h1
  refine Nat.le_floor ((Real.log_le_log_iff (Nat.cast_pos.mpr hm) (Real.rpow_pos_of_pos hp t)).mp ?_)
  rw [Real.log_rpow hp]
  exact (div_le_iff₀ (Real.log_pos h1)).mp ht

theorem transferred {x r q z : ℕ} {γ v b : ℝ} (hx : 1<x) (hm : Squarefree (r*q))
    (hz : z∣q) (hsmall : logAt x z ≤ drift)
    (hi : Input (logAt x (r*q)) γ (γ-logAt x r) v b) :
    permitted x (q/z,r*z) := by
  have hr := Nat.pos_of_ne_zero hm.of_mul_left.ne_zero
  have hq := Nat.pos_of_ne_zero hm.of_mul_right.ne_zero
  have hz' := Nat.pos_of_dvd_of_pos hz hq
  have he : r*q=q/z*(r*z) := by rw [mul_left_comm (q/z),Nat.div_mul_cancel hz]
  have hp := Nat.div_pos (Nat.le_of_dvd hq hz) hz'
  have hcop := Nat.coprime_of_squarefree_mul (show Squarefree (q/z*(r*z)) from he ▸ hm)
  refine ⟨hp,?_,mul_pos hr hz',?_,hcop⟩
  · refine (Nat.le_of_dvd (mul_pos hr hq) (dvd_mul_of_dvd_right
      (Nat.div_dvd_of_dvd hz) r)).trans (level hx (mul_pos hr hq) ?_)
    exact hi.tu.trans (by norm_num)
  · apply level hx (mul_pos hr hz')
    rw [logAt_mul x hr hz']
    unfold drift at hsmall
    linarith only [hi.gu,hi.sl,hsmall]

#print axioms coeff_nat
#print axioms global_bound
#print axioms valid_real
#print axioms sw_real
#print axioms mean_saving
#print axioms level
#print axioms transferred
#print axioms PrimeGap186.balanced_bv_meanTerm_uniform_log_saving
#print axioms PrimeGap186.balanced_bv_masked_uniform_log_saving
#print axioms PrimeGap186.sum_norm_meanTerm_le_harmonic_of_masked_bv
end PrimeGap37.PeriodFront.Outer

