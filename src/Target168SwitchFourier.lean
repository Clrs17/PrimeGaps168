import Target168SwitchOffDiag

/-! target168_switch_divisor.md §6.
Fourier inversion for the fixed smooth cutoff on the *integer difference*.
The arithmetic matrix is independent of the real frequency.
-/
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate FourierTransform
namespace PrimeGap37.SwitchLocal

def phase (s : ℝ) : ℂ := (Real.fourierChar s : ℂ)

theorem phase_continuous : Continuous phase := by
  unfold phase
  simp only [Real.fourierChar_apply]
  fun_prop

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Circle.norm_coe _

theorem phase_sub (x y : ℝ) : phase (x-y) = conj (phase (-x)) * phase (-y) := by
  unfold phase
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,Circle.coe_mul,
    ← Circle.coe_inv_eq_conj,AddChar.map_neg_eq_inv _ x,inv_inv]

def tone (φ : SchwartzMap ℝ ℂ) (t s : ℝ) : ℂ := phase (t*s) * (𝓕 φ) s

theorem tone_integrable (φ : SchwartzMap ℝ ℂ) (t : ℝ) : Integrable (tone φ t) := by
  have h : Continuous (fun s => phase (t*s)) := phase_continuous.comp (continuous_const.mul continuous_id)
  exact (𝓕 φ).integrable.bdd_mul (c:=1) h.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (phase_norm _).le)

theorem tone_integral (φ : SchwartzMap ℝ ℂ) (t : ℝ) : (∫ s, tone φ t s) = φ t := by
  have hf : Integrable (𝓕 (φ : ℝ → ℂ)) := by rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).integrable
  have h := congrFun (φ.continuous.fourierInv_fourier_eq φ.integrable hf) t
  rw [Real.fourierInv_eq,←SchwartzMap.fourier_coe] at h
  simpa only [tone,phase,Circle.smul_def,smul_eq_mul,RCLike.inner_apply,
    RCLike.conj_to_real] using h

def twist (f : ℤ → ℂ) (U s : ℝ) (n : ℤ) : ℂ := phase (-(n/U*s)) * f n

@[simp] theorem twist_norm (f : ℤ → ℂ) (U s : ℝ) (n : ℤ) :
    ‖twist f U s n‖ = ‖f n‖ := by simp [twist]

def residueForm (S : Finset ℤ) (M : ℕ) (η : ∀ p, ZMod p) (z : ℤ) (f : ℤ → ℂ) : ℂ :=
  ∑ n ∈ S, conj (f n) * ∑ m ∈ S, switched M η z n m * f m

def smoothed (S : Finset ℤ) (M : ℕ) (η : ∀ p, ZMod p) (z : ℤ)
    (D : ℝ) (φ : SchwartzMap ℝ ℂ) (f : ℤ → ℂ) : ℂ :=
  ∑ n ∈ S, ∑ m ∈ S, φ (((n:ℝ)-m)/(z*D)) * (conj (f n)*switched M η z n m*f m)

theorem separate_tone (f : ℤ → ℂ) (n m : ℤ) (U s : ℝ) (φ : SchwartzMap ℝ ℂ) (b : ℂ) :
    tone φ (((n:ℝ)-m)/U) s * (conj (f n)*b*f m) =
    (𝓕 φ) s * (conj (twist f U s n)*(b*twist f U s m)) := by
  rw [tone,sub_div,sub_mul,phase_sub,twist,twist,map_mul]
  ring

theorem fourier_restore (S : Finset ℤ) (M : ℕ) (η : ∀ p, ZMod p) (z : ℤ)
    (D : ℝ) (φ : SchwartzMap ℝ ℂ) (f : ℤ → ℂ) :
    smoothed S M η z D φ f = ∫ s, (𝓕 φ) s * residueForm S M η z (twist f (z*D) s) := by
  let G (n m : ℤ) (s : ℝ) :=
    tone φ (((n:ℝ)-m)/(z*D)) s * (conj (f n)*switched M η z n m*f m)
  have hG (n m : ℤ) : Integrable (G n m) := (tone_integrable φ _).mul_const _
  calc
    _ = ∑ n ∈ S, ∑ m ∈ S, ∫ s, G n m s := by
      simp only [G, integral_mul_const,tone_integral,smoothed]
    _ = ∫ s, ∑ n ∈ S, ∑ m ∈ S, G n m s := by
      rw [integral_finsetSum S (fun n _ => integrable_finsetSum S (fun m _ => hG n m))]
      refine sum_congr rfl fun n _ => ?_
      rw [integral_finsetSum S (fun m _ => hG n m)]
    _ = _ := by
      simp only [G,separate_tone,residueForm,mul_sum]

theorem restored_bound (S : Finset ℤ) (M : ℕ) (η : ∀ p, ZMod p) (z : ℤ)
    (D : ℝ) (φ : SchwartzMap ℝ ℂ) (f : ℤ → ℂ) (B : ℝ)
    (hu : ∀ v : ℤ → ℂ, ‖residueForm S M η z v‖ ≤ B * ∑ n ∈ S, ‖v n‖^2) :
    ‖smoothed S M η z D φ f‖ ≤
      (∫ s : ℝ, ‖(𝓕 φ) s‖) * (B * ∑ n ∈ S, ‖f n‖^2) := by
  rw [fourier_restore,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((𝓕 φ).integrable.norm.mul_const _) ?_
  apply Filter.Eventually.of_forall
  intro s
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [twist_norm] using hu (twist f (z*D) s)

theorem restored_uniform {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ (p : ℕ) [Fact p.Prime] (u : ZMod p), ‖kl u‖ ≤ 2)
    (hcol : ∀ j : ℕ, ColumnEstimate (2^j)) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {M : ℕ}, Squarefree M → ∀ (η : ∀ p, ZMod p),
      (∀ p ∈ M.primeFactors, η p ≠ 0) →
      ∀ {z : ℤ}, z ≠ 0 → ∀ {S : Finset ℤ} {X : ℕ},
      (∀ n ∈ S, -(X:ℤ) ≤ n ∧ n ≤ X) → ∀ (D : ℝ) (φ : SchwartzMap ℝ ℂ) (f : ℤ → ℂ),
      ‖smoothed S M η z D φ f‖ ≤
       (∫ s : ℝ, ‖(𝓕 φ) s‖) *
       (L * (M:ℝ)^ε * Real.sqrt ((M:ℝ)*M.gcd z.natAbs) *
       (1+2*(X:ℝ)/↑(z.natAbs*M)) * ∑ n ∈ S, ‖f n‖^2) := by
  obtain ⟨L,hL,h⟩ := off_diagonal hε hw hcol
  refine ⟨L,hL,?_⟩
  intro M hM η hη z hz S X hS D φ f
  refine restored_bound S M η z D φ f _ fun v => ?_
  rw [mul_assoc _ (1+2*(X:ℝ)/↑(z.natAbs*M))]
  exact h hM η hη hz hS v

#print axioms restored_bound
#print axioms restored_uniform
#print axioms phase_continuous
#print axioms phase_norm
#print axioms phase_sub
#print axioms tone_integrable
#print axioms tone_integral
#print axioms twist_norm
#print axioms separate_tone
#print axioms fourier_restore
end PrimeGap37.SwitchLocal
