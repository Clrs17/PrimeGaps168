import Target168PeriodFrontProgression

/-! target168_periodfront_opening.md §§1–2.
The coherent comparison and all four signed continuous Fourier series. -/
noncomputable section
open Finset PrimeGap186 PrimeGap37.PeriodFront.Window
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Opening

def firstWave (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a b₁ b₂ : ℕ) (h : ℤ)
    (q₁ q₂ r n₁ n₂ : ℕ) : ℂ := by
  classical
  let P := r * Nat.lcm q₁ q₂
  exact if hP : P ≠ 0 then
    let : NeZero P := ⟨hP⟩
    if good q₁ q₂ r b₁ b₂ n₁ n₂ then
      sample P M ψ h * ZMod.stdAddChar
        ((root q₁ q₂ r a b₁ b₂ n₁ n₂:ZMod P) * (h:ZMod P))
    else 0
  else 0

def combine (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ)
    (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ r ∈ S.image Prod.snd,
    ∑ p₁ ∈ S.filter (fun p => p.2 = r), ∑ p₂ ∈ S.filter (fun p => p.2 = r),
      z p₁ * star (z p₂) *
        ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
          β n₁ * star (β n₂) * T p₁.1 p₂.1 r n₁ n₂

def spectrum (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ)
    (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a : ℕ) (h : ℤ) (b₁ b₂ : ℕ) : ℂ :=
  combine S β z (firstWave M ψ a b₁ b₂ h)

def regular (S : Finset (ℕ × ℕ)) (a b₁ b₂ : ℕ) : Prop :=
  ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      a.Coprime p.2 ∧ b₁.Coprime p.1 ∧ b₂.Coprime p.1

variable {q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ} {M : ℝ} {ψ : 𝓢(ℝ,ℂ)}
  {sm : Finset ℕ} {w : ℕ → ℝ} {S : Finset (ℕ × ℕ)}

theorem firstWave_sum [NeZero q₁] [NeZero q₂] [NeZero r]
    (hM : 0 < M) (hc : HasCompactSupport ψ) (hs : sampled sm w M ψ)
    (h₁ : q₁.Coprime r) (h₂ : q₂.Coprime r) (ha : a.Coprime r)
    (hb : b₁.Coprime q₁) (hb' : b₂.Coprime q₂) (n₁ n₂ : ℕ) :
    HasSum (fun h => firstWave M ψ a b₁ b₂ h q₁ q₂ r n₁ n₂)
      (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂:ℂ) := by
  classical
  let P := r * Nat.lcm q₁ q₂
  let : NeZero P := ⟨Nat.mul_ne_zero (NeZero.ne _)
    (Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _))⟩
  by_cases hg : good q₁ q₂ r b₁ b₂ n₁ n₂
  · rw [← mixed_progression (P:=P) rfl hs h₁ h₂ ha hb hb' hg]
    refine (progression_hasSum P hM ψ hc _).congr_fun fun h => ?_
    rw [firstWave,dite_eq_left (NeZero.ne P),ite_eq_left hg]
  · rw [(mixedFiber_badGuard_zero sm w q₁ q₂ r a b₁ b₂ n₁ n₂ hg).2,Complex.ofReal_zero]
    exact (hasSum_zero (α:=ℂ) (β:=ℤ)).congr_fun fun h => by
      rw [firstWave,dite_eq_left (NeZero.ne P),ite_eq_right hg]

open Classical in
theorem firstWave_zero [NeZero q₁] [NeZero q₂] [NeZero r]
    (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a b₁ b₂ n₁ n₂ : ℕ) :
    firstWave M ψ a b₁ b₂ 0 q₁ q₂ r n₁ n₂ =
      (if good q₁ q₂ r b₁ b₂ n₁ n₂ then
        ((M / (r * Nat.lcm q₁ q₂:ℕ):ℝ):ℂ) * (𝓕 ψ) 0 else 0) := by
  classical
  have hp := Nat.mul_ne_zero (NeZero.ne r) (Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂))
  rw [firstWave,dite_eq_left hp]
  simp only [sample,Int.cast_zero,mul_zero,zero_mul,zero_div,AddChar.map_zero_eq_one,mul_one]

theorem zero_coprime [NeZero q₁] [NeZero q₂] [NeZero r] (hh : q₁.Coprime q₂)
    (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a b c n₁ n₂ : ℕ) :
    firstWave M ψ a b₁ b₂ 0 q₁ q₂ r n₁ n₂ = firstWave M ψ a b c 0 q₁ q₂ r n₁ n₂ := by
  simp only [firstWave_zero,good,hh.gcd_eq_one,Nat.modEq_one,and_true]

theorem spectrum_sum (hM : 0<M) (hc : HasCompactSupport ψ) (hs : sampled sm w M ψ)
    (hr : regular S a b₁ b₂) (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ) :
    HasSum (fun h => spectrum S β z M ψ a h b₁ b₂)
      (mixedCorrelation sm w S β z a b₁ b₂) := by
  unfold spectrum combine mixedCorrelation
  refine hasSum_sum fun r _ => hasSum_sum fun p₁ hp₁ => hasSum_sum fun p₂ hp₂ => ?_
  have ht (p : ℕ × ℕ) (hp : p ∈ S.filter (fun p => p.2 = r)) :
      0 < p.1 ∧ 0 < r ∧ p.1.Coprime r ∧ a.Coprime r ∧ b₁.Coprime p.1 ∧ b₂.Coprime p.1 := by
    rw [← (mem_filter.mp hp).2]
    exact hr p (mem_filter.mp hp).1
  obtain ⟨hq,hr',h₁,ha,hb,_⟩ := ht p₁ hp₁
  obtain ⟨hq',_,h₂,_,_,hb'⟩ := ht p₂ hp₂
  let : NeZero p₁.1 := ⟨hq.ne'⟩
  let : NeZero p₂.1 := ⟨hq'.ne'⟩
  let : NeZero r := ⟨hr'.ne'⟩
  exact HasSum.mul_left _ (hasSum_sum fun n₁ _ => hasSum_sum fun n₂ _ =>
    (firstWave_sum hM hc hs h₁ h₂ ha hb hb' n₁ n₂).mul_left _)

theorem regular_of_unit {G : ℕ} (hG : 0<G) (ha : a.Coprime G) (hb : b₁.Coprime G)
    (hb' : b₂.Coprime G) (hS : ∀ p ∈ S, p.1.Coprime p.2 ∧ p.1*p.2 ∣ G) :
    regular S a b₁ b₂ := by
  intro p hp
  have hd₁ := dvd_trans (dvd_mul_right p.1 p.2) (hS p hp).2
  have hd₂ := dvd_trans (dvd_mul_left p.2 p.1) (hS p hp).2
  exact ⟨Nat.pos_of_dvd_of_pos hd₁ hG,Nat.pos_of_dvd_of_pos hd₂ hG,(hS p hp).1,
    ha.of_dvd_right hd₂,hb.of_dvd_right hd₁,hb'.of_dvd_right hd₁⟩

theorem signed_sum {G b : ℕ} (hG : 0<G) (ha : a.Coprime G) (hb : b.Coprime G)
    (hS : ∀ p ∈ S, p.1.Coprime p.2 ∧ p.1*p.2 ∣ G)
    (hM : 0<M) (hc : HasCompactSupport ψ) (hs : sampled sm w M ψ)
    (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ) :
    HasSum (fun h => contrast (spectrum S β z M ψ a h) a b)
      (contrast (mixedCorrelation sm w S β z a) a b) := by
  have ht {i j : ℕ} (hi : i.Coprime G) (hj : j.Coprime G) :=
    spectrum_sum hM hc hs (regular_of_unit hG ha hi hj hS) β z
  exact (((ht ha ha).sub (ht ha hb)).sub (ht hb ha)).add (ht hb hb)

theorem opening_series {G : ℕ} (hG : 0<G) (ha : a.Coprime G)
    (hS : ∀ p ∈ S, p.1.Coprime p.2 ∧ p.1*p.2 ∣ G)
    (hM : 0<M) (hc : HasCompactSupport ψ) (hs : sampled sm w M ψ)
    (α β : ℕ →₀ ℂ) (hm : α.support ⊆ sm) (hw : ∀ m ∈ sm, 0 ≤ w m)
    (hw' : ∀ m ∈ α.support, 1 ≤ w m) :
    ∃ b ∈ primitiveResidues G, ∃ z : ℕ × ℕ → ℂ,
      (∀ p ∈ S, ‖z p‖ = 1) ∧
      Summable (fun h => contrast (spectrum S β z M ψ a h) a b) ∧
      (∑ p ∈ S, ‖fullDiscrepancy (finiteConvolution α β) (p.1*p.2) a‖) ≤
        centre α β S a +
        Real.sqrt (((S.image Prod.snd).card:ℝ) * (∑ m ∈ α.support, ‖α m‖ ^ 2) *
          (∑' h, contrast (spectrum S β z M ψ a h) a b).re) := by
  obtain ⟨b,hb,z,hz,h⟩ := coherent α β sm w hm hw hw' S hG ha hS
  have ht := signed_sum hG ha (mem_filter.mp hb).2 hS hM hc hs β z
  exact ⟨b,hb,z,hz,ht.summable,by rw [ht.tsum_eq]; exact h⟩

#print axioms firstWave_sum
#print axioms firstWave_zero
#print axioms zero_coprime
#print axioms spectrum_sum
#print axioms regular_of_unit
#print axioms signed_sum
#print axioms opening_series
end PrimeGap37.PeriodFront.Opening


