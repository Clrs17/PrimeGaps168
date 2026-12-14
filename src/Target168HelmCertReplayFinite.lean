import Target168HelmCertReplayPricing

section


/-! target168_helmcert_audit.md §19 and 92_proof_b.tex:508–543.
The marked measure is the original weighted empirical configuration.
A varying integrand is necessary for a mark to test the same configuration. -/
open MeasureTheory Finset PrimeGap186 ProbabilityTheory
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section

abbrev Config := FiniteMeasure ℝ
abbrev Test := Config × ℝ → ℝ≥0∞

/-- Mark integrals against a varying finite configuration. -/
theorem mark_meas {A : Type} [MeasurableSpace A] {X : A → Config} (hX : Measurable X)
    {f : A × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun a => ∫⁻ u, f (a,u) ∂(X a : Measure ℝ) := by
  let K : Kernel A ℝ := ⟨fun a => (X a : Measure ℝ),measurable_subtype_coe.comp hX⟩
  have hm := @measurable_prodMk_left
  refine Measurable.ennreal_induction (motive := fun g =>
    Measurable fun a => ∫⁻ u, g (a,u) ∂(X a : Measure ℝ)) ?_ ?_ ?_ hf
  · intro c s hs
    simp only [← Set.indicator_comp_right]
    suffices Measurable fun a => c * (X a : Measure ℝ) (Prod.mk a ⁻¹' s) by
      simpa [lintegral_indicator (hm hs)]
    exact (Kernel.measurable_kernel_prodMk_left_of_finite (κ:=K) hs
      (fun a => (inferInstance : IsFiniteMeasure (X a : Measure ℝ)))).const_mul _
  · rintro g w - hg - h₁ h₂
    simp only [Pi.add_apply]
    conv => enter [1,a]; erw [lintegral_add_left (hg.comp hm)]
    exact h₁.add h₂
  intro g h₁ h₂ h₃
  have h (a : A) : Monotone fun n u => g n (a,u) := fun _ _ hn u => h₂ hn (a,u)
  conv => enter [1,a]; erw [lintegral_iSup (fun n => (h₁ n).comp hm) (h a)]
  exact .iSup h₃

def point (u : ℝ) := weightedEmpirical 1 (fun _ => u)
def added (c : Config) (u : ℝ) := c + point u
def weighted (f : Test) (c : Config) := ∫⁻ u, f (c,u) ∂(c : Measure ℝ)
def arrive (f : Test) (μ : Measure ℝ) (c : Config) :=
  ∫⁻ u, ENNReal.ofReal u * f (added c u,u) ∂μ

theorem point_coe (u : ℝ) : (point u : Measure ℝ) = ENNReal.ofReal u • Measure.dirac u := by
  simp [point,coe_weightedEmpirical]

theorem added_coe (c : Config) (u : ℝ) :
    (added c u : Measure ℝ) = (c : Measure ℝ) + ENNReal.ofReal u • Measure.dirac u := by
  rw [←point_coe]
  rfl

theorem plus_meas {A : Type} [MeasurableSpace A] {X Y : A → Config}
    (hx : Measurable X) (hy : Measurable Y) : Measurable (fun a => X a + Y a) :=
  ((measurable_subtype_coe.comp hx).add (measurable_subtype_coe.comp hy)).subtype_mk

theorem added_meas {A : Type} [MeasurableSpace A] {X : A → Config} {u : A → ℝ}
    (hX : Measurable X) (hu : Measurable u) : Measurable (fun a => added (X a) (u a)) :=
  plus_meas hX ((measurable_weightedEmpirical 1).comp (Measurable.of_eval fun _ => hu))

theorem weighted_meas {f : Test} (hf : Measurable f) : Measurable (weighted f) :=
  mark_meas measurable_id hf

theorem arrive_meas {f : Test} (hf : Measurable f) (μ : Measure ℝ) [SFinite μ] :
    Measurable (arrive f μ) :=
  Measurable.lintegral_prod_right' (measurable_snd.ennreal_ofReal.mul
    (hf.comp ((added_meas measurable_fst measurable_snd).prodMk measurable_snd)))

theorem split_configuration {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :
    weightedEmpirical (n+1) x = added (weightedEmpirical n (fun j => x (i.succAbove j))) (x i) := by
  apply Subtype.ext
  change (weightedEmpirical (n+1) x : Measure ℝ) = (added _ (x i) : Measure ℝ)
  rw [added_coe,coe_weightedEmpirical,coe_weightedEmpirical,
    Fin.sum_univ_succAbove _ i,add_comm]

#print axioms mark_meas
#print axioms point_coe
#print axioms added_coe
#print axioms plus_meas
#print axioms added_meas
#print axioms weighted_meas
#print axioms arrive_meas
#print axioms split_configuration
end
end PrimeGap37.Helmert.Insertion

end

section


/-! target168_helmcert_audit.md §19. Split a genuine marked coordinate
off the empirical product and use the 186 Poisson singleton ratio. -/
open MeasureTheory Finset PrimeGap186
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
variable {f : Test} {n : ℕ}

theorem designated (μ : Measure ℝ) [IsProbabilityMeasure μ] (hf : Measurable f)
    (i : Fin (n+1)) :
    (∫⁻ x : Fin (n+1) → ℝ, ENNReal.ofReal (x i) * f (weightedEmpirical (n+1) x,x i)
      ∂(Measure.pi (fun _ => μ))) =
    ∫⁻ y : Fin n → ℝ, arrive f μ (weightedEmpirical n y) ∂(Measure.pi (fun _ => μ)) := by
  let g : ℝ × (Fin n → ℝ) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal z.1 * f (added (weightedEmpirical n z.2) z.1,z.1)
  have hg : Measurable g :=
    measurable_fst.ennreal_ofReal.mul (hf.comp
      ((added_meas ((measurable_weightedEmpirical n).comp measurable_snd)
        measurable_fst).prodMk measurable_fst))
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).lintegral_comp hg
  rw [lintegral_prod_symm g hg.aemeasurable] at he
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro x
  rw [split_configuration i x]
  rfl

theorem empirical_succ (μ : Measure ℝ) [IsProbabilityMeasure μ] (hf : Measurable f) (n : ℕ) :
    (∫⁻ x : Fin (n+1) → ℝ, weighted f (weightedEmpirical (n+1) x)
      ∂(Measure.pi (fun _ => μ))) =
    ((n+1:ℕ):ℝ≥0∞) *
      ∫⁻ y : Fin n → ℝ, arrive f μ (weightedEmpirical n y) ∂(Measure.pi (fun _ => μ)) := by
  simp_rw [weighted,coe_weightedEmpirical,lintegral_finsetSum_measure,lintegral_smul_measure,
    lintegral_dirac,smul_eq_mul]
  erw [lintegral_finsetSum univ (fun i _ => (measurable_pi_apply i).ennreal_ofReal.mul
    (hf.comp ((measurable_weightedEmpirical (n+1)).prodMk (measurable_pi_apply i))))]
  simp only [Pi.mul_apply,Function.comp_apply]
  simp_rw [designated μ hf]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem arrive_normalize (μ : Config) (f : Test) (c : Config) :
    arrive f (μ : Measure ℝ) c =
      (μ.mass:ℝ≥0∞) * arrive f (μ.normalize : Measure ℝ) c := by
  unfold arrive
  rw [coe_eq_mass_smul_normalize μ,lintegral_smul_measure,smul_eq_mul]

theorem finite_insert (μ : Config) (hf : Measurable f) :
    (∫⁻ c, weighted f c ∂finitePoissonLaw μ) =
      ∫⁻ c, arrive f (μ : Measure ℝ) c ∂finitePoissonLaw μ := by
  rw [lintegral_finitePoissonLaw_normalized μ _ (weighted_meas hf),
    lintegral_finitePoissonLaw_normalized μ _ (arrive_meas hf _),
    lintegral_countable',lintegral_countable',tsum_eq_zero_add' ENNReal.summable]
  have h₀ (x : Fin 0 → ℝ) : weighted f (weightedEmpirical 0 x) = 0 := by
    simp [weighted,weightedEmpirical_zero]
  simp only [h₀,lintegral_zero,zero_mul,zero_add]
  apply tsum_congr
  intro n
  rw [empirical_succ _ hf n]
  simp_rw [arrive_normalize μ f]
  erw [lintegral_const_mul _ ((arrive_meas hf (μ.normalize : Measure ℝ)).comp (measurable_weightedEmpirical n))]
  rw [
    mul_comm ((n+1:ℕ):ℝ≥0∞),mul_assoc,poisson_singleton_succ]
  ac_rfl

#print axioms PrimeGap186.lintegral_finitePoissonLaw_normalized
#print axioms PrimeGap186.poisson_singleton_succ
#print axioms designated
#print axioms empirical_succ
#print axioms arrive_normalize
#print axioms finite_insert
end
end PrimeGap37.Helmert.Insertion

end
