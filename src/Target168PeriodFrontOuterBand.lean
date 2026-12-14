import Target168PeriodFrontOuterCut

/-! target168_periodfront_outer.md §7. Exact off-diagonal sum before the
common first frequency window is introduced. -/
noncomputable section
open Finset PrimeGap186
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Outer
open Opening

def packet (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ r ∈ S.image Prod.snd,
    ∑ p₁ ∈ S.filter (fun p => p.2 = r), ∑ p₂ ∈ S.filter (fun p => p.2 = r),
      z p₁ * star (z p₂) *
        ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support.filter (fun n₂ => n₁ ≠ n₂),
          β n₁ * star (β n₂) * f p₁.1 p₂.1 r n₁ n₂

def bandHigh (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a b : ℕ) : ℂ :=
  contrast (fun i j => packet S β z (band A M ψ a i j)) a b

variable (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (z : ℕ × ℕ → ℂ)

theorem packet_sub (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    packet S β z (fun u v r n m => f u v r n m - g u v r n m) =
      packet S β z f - packet S β z g := by
  simp only [packet,mul_sub,sum_sub_distrib]

theorem packet_mass (sm : Finset ℕ) (w : ℕ → ℝ) (a i j : ℕ) :
    packet S β z (fun u v r n m => (mixedFiberMass sm w u v r a i j n m:ℂ)) =
      mixedCorrelation sm w S β z a i j - diagonal sm w S β z a i j := by
  unfold packet mixedCorrelation diagonal
  simp only [← sum_sub_distrib,← mul_sub]
  refine sum_congr rfl fun r _ => sum_congr rfl fun p₁ _ => sum_congr rfl fun p₂ _ => ?_
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hfilter : β.support.filter (fun m => n ≠ m) = β.support.erase n := by
    ext k
    simp only [mem_filter,mem_erase,ne_comm,and_comm]
  rw [hfilter,sum_erase_eq_sub hn]

theorem packet_wave (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) (h : ℤ) :
    packet S β z (firstWave M ψ a i j h) = away S β z M ψ a h i j := rfl

def gap (sm : Finset ℕ) (w : ℕ → ℝ) (A M : ℝ) (ψ : 𝓢(ℝ,ℂ))
    (a i j u v r n m : ℕ) :=
  (mixedFiberMass sm w u v r a i j n m:ℂ) -
    firstWave M ψ a i j 0 u v r n m - band A M ψ a i j u v r n m

theorem packet_gap (sm : Finset ℕ) (w : ℕ → ℝ) (A M : ℝ)
    (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) :
    packet S β z (gap sm w A M ψ a i j) =
      mixedCorrelation sm w S β z a i j - diagonal sm w S β z a i j -
        away S β z M ψ a 0 i j - packet S β z (band A M ψ a i j) := by
  unfold gap
  rw [packet_sub,packet_sub,packet_mass,packet_wave]

theorem high_gap {sm : Finset ℕ} {w : ℕ → ℝ} {M : ℝ} {ψ : 𝓢(ℝ,ℂ)}
    {G a b : ℕ} (hG : 0<G) (ha : a.Coprime G) (hb : b.Coprime G)
    (hS : ∀ p ∈ S, p.1.Coprime p.2 ∧ p.1*p.2 ∣ G)
    (hM : 0<M) (hc : HasCompactSupport ψ) (hs : sampled sm w M ψ) (A : ℝ) :
    high S β z M ψ a b - bandHigh S β z A M ψ a b =
      contrast (fun i j => packet S β z (gap sm w A M ψ a i j)) a b := by
  have h := signed_split hG ha hb hS hM hc hs β z
  change _ = _ + _ + high S β z M ψ a b at h
  have e : high S β z M ψ a b =
      contrast (mixedCorrelation sm w S β z a) a b -
        (contrast (diagonal sm w S β z a) a b + contrast (away S β z M ψ a 0) a b) := by
    rw [h]
    ring
  rw [e,bandHigh]
  simp only [contrast,packet_gap]
  ring

def shortNorm (β : ℕ →₀ ℂ) : ℝ := ∑ n ∈ β.support, ‖β n‖

theorem packet_norm {E : ℝ} (hE : 0≤E) (hz : ∀ p ∈ S, ‖z p‖ = 1)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ)
    (hf : ∀ r, ∀ p₁ ∈ S.filter (fun p => p.2 = r), ∀ p₂ ∈ S.filter (fun p => p.2 = r),
      ∀ n m, ‖f p₁.1 p₂.1 r n m‖ ≤ E) :
    ‖packet S β z f‖ ≤ (S.card:ℝ)^3 * shortNorm β ^ 2 * E := by
  have hB : 0≤ shortNorm β := by unfold shortNorm; positivity
  have aux {ι : Type} (T : Finset ι) (hT : T.card ≤ S.card) {g : ι → ℂ} {U : ℝ}
      (hU : 0≤U) (hg : ∀ i ∈ T, ‖g i‖ ≤ U) : ‖∑ i ∈ T, g i‖ ≤ S.card * U := by
    calc
      _ ≤ ∑ _i ∈ T, U := norm_sum_le_of_le T hg
      _ = (T.card:ℝ)*U := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) hU
  rw [show (S.card:ℝ)^3 * shortNorm β ^ 2 * E =
      S.card*(S.card*(S.card*(shortNorm β*(shortNorm β*E)))) by ring]
  unfold packet
  refine aux _ card_image_le (by positivity) fun r _ =>
    aux _ (card_filter_le _ _) (by positivity) fun p₁ h₁ =>
    aux _ (card_filter_le _ _) (by positivity) fun p₂ h₂ => ?_
  rw [norm_mul,norm_mul,norm_star,hz p₁ (mem_filter.mp h₁).1,hz p₂ (mem_filter.mp h₂).1,
    one_mul,one_mul]
  unfold shortNorm
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun n _ => ?_
  rw [sum_mul,Finset.mul_sum]
  refine le_trans (b:=∑ m ∈ β.support.filter (fun m => n ≠ m), ‖β n‖*(‖β m‖*E))
    (norm_sum_le_of_le _ (fun m _ => ?_))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  rw [norm_mul,norm_mul,norm_star,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf r p₁ h₁ p₂ h₂ n m) (by positivity)

#print axioms packet_sub
#print axioms packet_mass
#print axioms packet_wave
#print axioms packet_gap
#print axioms high_gap
#print axioms packet_norm
end PrimeGap37.PeriodFront.Outer


