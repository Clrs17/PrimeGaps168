import Target168PeriodFrontEither

/-! target168_periodfront_outer.md §9. The same plateau as the
ContDiffBump of PrimeGaps186.lean lines 93369–93383. -/
noncomputable section
open Filter
open scoped SchwartzMap ContDiff
namespace PrimeGap37.PeriodFront.Outer

theorem profile {c C : ℝ} (hc : 0<c) (hC : 1≤C) :
    ∃ (φ : ℝ → ℝ) (ψ : 𝓢(ℝ,ℂ)),
      (∀ t, 0≤φ t ∧ |φ t|≤1) ∧
      Function.support φ ⊆ Set.Icc (min c 1/2) (C+1) ∧
      HasCompactSupport ψ ∧ (∀ t, ψ t=(φ t:ℂ)) ∧
      (∀ t ∈ Set.Icc c C, φ t = 1) := by
  let d := min c 1
  have hd : 0<d := lt_min hc zero_lt_one
  have he : d≤1 := min_le_right _ _
  have hd' : d≤c := min_le_left _ _
  let f : ContDiffBump ((d+C)/2 : ℝ) :=
    ⟨(2*C-d)/4,C/2,by linarith,by linarith⟩
  have hf : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  have hg : HasCompactSupport (Complex.ofRealCLM ∘ (f : ℝ → ℝ)) :=
    f.hasCompactSupport.comp_left (map_zero _)
  let ψ := hg.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  refine ⟨f,ψ,fun t => ⟨f.nonneg,by rw [abs_of_nonneg f.nonneg]; exact f.le_one⟩,
    ?_,hg,fun _ => rfl,?_⟩
  · intro t ht
    rw [f.support_eq,Real.ball_eq_Ioo] at ht
    change (d+C)/2-C/2<t ∧ t<(d+C)/2+C/2 at ht
    change d/2≤t ∧ t≤C+1
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · intro t ht
    apply f.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    change (d+C)/2-(2*C-d)/4 ≤ t ∧ t ≤ (d+C)/2+(2*C-d)/4
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem Uniform.widen {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W : ℝ} {k s : ℕ}
    (u : Uniform active M N α β c C W k s) :
    Uniform active M N α β (min c 1/2) C W k s := by
  refine ⟨div_pos (lt_min u.lower zero_lt_one) (by norm_num),u.upper,u.bound,?_,u.sw⟩
  filter_upwards [u.data] with x hx
  intro i hi
  obtain ⟨h₁,h₂,hm,hn,hα,hβ⟩ := hx i hi
  have hh : min c 1/2 ≤ c :=
    (div_le_self (le_min u.lower.le zero_le_one) (by norm_num)).trans (min_le_left _ _)
  have h0 := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) x) (0.3:ℝ)
  refine ⟨h₁,h₂,hm,hn,fun n h => ⟨?_,(hα n h).2⟩,fun n h => ⟨?_,(hβ n h).2⟩⟩
  · exact (mul_le_mul_of_nonneg_right hh (h0.trans hm)).trans (hα n h).1
  · exact (mul_le_mul_of_nonneg_right hh (h0.trans hn)).trans (hβ n h).1

theorem EitherSide.widen {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W : ℝ} {k s : ℕ}
    (u : EitherSide active M N α β c C W k s) :
    EitherSide active M N α β (min c 1/2) C W k s := by
  rcases u with h|h
  · exact Or.inl h.widen
  · exact Or.inr h.widen

theorem profile_active {c C W x M : ℝ} {k : ℕ} {φ : ℝ → ℝ} {α : ℕ →₀ ℂ}
    (hM : 0<M) (hα : supported x M c C W k α) (ho : ∀ t ∈ Set.Icc c C, φ t=1) :
    ∀ n ∈ α.support, φ (n/M)=1 := by
  intro n hn
  exact ho _ ⟨(le_div_iff₀ hM).mpr (hα n hn).1,(div_le_iff₀ hM).mpr (hα n hn).2.1⟩

#print axioms profile
#print axioms Uniform.widen
#print axioms EitherSide.widen
#print axioms profile_active
end PrimeGap37.PeriodFront.Outer

