import Target168PreSLoose

/-! Single-smooth endpoint in rough_inverse §6. Use the smooth transition
of 186:83546 at the two faces of the free quotient. The normalizing scale
is always x divided by an actual representative of the coefficient slab.
Only the endpoint bands are enlarged. -/
open Finset Filter PrimeGap186
open scoped Classical ContDiff Topology
noncomputable section
namespace PrimeGap37.PreSmooth

def step (t : ℝ) : ℂ := Real.smoothTransition t

theorem step_smooth : ContDiff ℝ ∞ step := by
  exact Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff

theorem step_bound (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖iteratedDeriv j step t‖ ≤ C := by
  have hc := step_smooth.continuous_iteratedDeriv j (by simp)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Set.Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨max C 1,lt_max_of_lt_right zero_lt_one,fun t => ?_⟩
  rcases lt_or_ge t 0 with h|h
  · have hz : step =ᶠ[𝓝 t] (fun _ => (0:ℂ)) := by
      filter_upwards [gt_mem_nhds h] with r hr
      simp [step,Real.smoothTransition.zero_of_nonpos (le_of_lt hr)]
    rw [hz.iteratedDeriv_eq j,iteratedDeriv_const]
    simp only [ite_self,norm_zero]
    exact zero_le_one.trans (le_max_right _ _)
  rcases le_or_gt t 1 with h'|h'
  · exact (hC _ ⟨h,h'⟩).trans (le_max_left _ _)
  have hz : step =ᶠ[𝓝 t] (fun _ => (1:ℂ)) := by
    filter_upwards [lt_mem_nhds h'] with r hr
    simp [step,Real.smoothTransition.one_of_one_le (le_of_lt hr)]
  rw [hz.iteratedDeriv_eq j,iteratedDeriv_const]
  split
  · rw [norm_one]; exact le_max_right _ _
  rw [norm_zero]; exact zero_le_one.trans (le_max_right _ _)

def face (R b t : ℝ) : ℂ := step (R*t+b)

theorem face_smooth (R b : ℝ) : ContDiff ℝ ∞ (face R b) :=
  step_smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem face_d (R b t : ℝ) (j : ℕ) :
    iteratedDeriv j (face R b) t = R^j • iteratedDeriv j step (R*t+b) := by
  have hd : ContDiff ℝ j (fun u => step (u+b)) :=
    contDiff_infty.mp (step_smooth.comp (contDiff_id.add contDiff_const)) j
  have h := congrFun (iteratedDeriv_comp_const_smul hd R) t
  rw [iteratedDeriv_comp_add_const] at h
  exact h

def weight (R t : ℝ) :=
  Real.smoothTransition (R*t+(3-R)) - Real.smoothTransition (R*t+(-4-2*R))

def profile (R t : ℝ) : ℂ := weight R t

theorem profile_eq (R : ℝ) :
    profile R = face R (3-R) - face R (-4-2*R) := by
  ext1 t
  simp [profile,weight,face,step]

theorem profile_smooth (R : ℝ) : ContDiff ℝ ∞ (profile R) := by
  rw [profile_eq]
  exact (face_smooth _ _).sub (face_smooth _ _)

theorem profile_bound (R t : ℝ) : |weight R t| ≤ 1 := by
  unfold weight
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ (Real.smoothTransition.nonneg _) |>.trans
    (Real.smoothTransition.le_one _),sub_le_self _ (Real.smoothTransition.nonneg _) |>.trans
    (Real.smoothTransition.le_one _)⟩

theorem profile_plateau {R t : ℝ} (hl : R-2 ≤ R*t) (hu : R*t ≤ 2*R+4) :
    weight R t = 1 := by
  rw [weight,Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]

theorem profile_edges {R t : ℝ} (hR : 12 ≤ R) (h : weight R t ≠ 0) :
    R-3 < R*t ∧ R*t < 2*R+5 := by
  constructor <;> by_contra! hh <;> apply h
  · rw [weight,Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith),sub_self]
  rw [weight,Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),sub_self]

theorem profile_support {R : ℝ} (hR : 12 ≤ R) :
    Function.support (profile R) ⊆ Set.Icc (1/2) 4 := by
  intro t ht
  have h := profile_edges (t:=t) hR (fun h => ht (by simp [profile,h]))
  have hp : 0 < R := by linarith
  exact ⟨(mul_le_mul_iff_right₀ hp).mp (by linarith),(mul_le_mul_iff_right₀ hp).mp (by linarith)⟩

theorem profile_d (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ j ≤ J, ∀ t : ℝ,
      ‖iteratedDeriv j (profile R) t‖ ≤ C * R^J := by
  choose D hd hf using step_bound
  let B := ∑ j ∈ range (J+1), D j
  have h (j : ℕ) (hj : j ≤ J) : D j ≤ B :=
    single_le_sum (f:=D) (fun i _ => (hd i).le) (mem_range.mpr (by omega))
  have hB := (hd J).trans_le (h J le_rfl)
  refine ⟨2*B,by positivity,fun R hR j hj t => ?_⟩
  have hface (b : ℝ) : ‖iteratedDeriv j (face R b) t‖ ≤ R^J * B := by
    rw [face_d,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (pow_nonneg (zero_le_one.trans hR) _)]
    exact mul_le_mul (pow_le_pow_right₀ hR hj) ((hf j _).trans (h j hj)) (norm_nonneg _)
      (pow_nonneg (zero_le_one.trans hR) _)
  rw [profile_eq,iteratedDeriv_sub (contDiff_infty.mp (face_smooth _ _) j).contDiffAt
    (contDiff_infty.mp (face_smooth _ _) j).contDiffAt]
  exact (norm_sub_le _ _).trans ((add_le_add (hface _) (hface _)).trans_eq (by ring))

#print axioms step_smooth
#print axioms step_bound
#print axioms face_smooth
#print axioms face_d
#print axioms profile_eq
#print axioms profile_smooth
#print axioms profile_bound
#print axioms profile_plateau
#print axioms profile_edges
#print axioms profile_support
#print axioms profile_d
end PrimeGap37.PreSmooth
end
