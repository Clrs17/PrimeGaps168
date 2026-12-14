import Target168PeriodFrontCoprime

/-! target168_periodfront_window.md §13. Handle the actual two long-side and
one short-side Poisson transforms with one real change of scale D/d. -/
noncomputable section
open Finset PrimeGap182Audit
open scoped SchwartzMap FourierTransform ComplexConjugate
namespace PrimeGap37.PeriodFront.Window

def length_interval := Set.Icc (1/2:ℝ) 1

theorem scaled_lipschitz (f : 𝓢(ℝ,ℂ)) (r : ℝ) {u v : ℝ}
    (hu : u∈length_interval) (hv : v∈length_interval) :
    ‖f (r*u)-f (r*v)‖ ≤ (2*SchwartzMap.seminorm ℝ 1 1 f)*|u-v| := by
  have hd (x : ℝ) : HasDerivAt (fun y => f (r*y)) (r • deriv f (r*x)) x :=
    (f.differentiableAt (x:=r*x)).hasDerivAt.scomp x (hasDerivAt_const_mul r)
  have hb (x : ℝ) (hx : x∈length_interval) :
      ‖r • deriv f (r*x)‖ ≤ 2*SchwartzMap.seminorm ℝ 1 1 f := by
    have h1 : 1/2≤x := hx.1
    have hl := f.le_seminorm' ℝ 1 1 (r*x)
    rw [pow_one,iteratedDeriv_one,abs_mul,abs_of_pos (by linarith : 0<x)] at hl
    rw [norm_smul,Real.norm_eq_abs]
    have hp := mul_le_mul_of_nonneg_right h1 (show 0≤|r| * ‖deriv f (r*x)‖ by positivity)
    linarith only [hl,hp]
  have hc : Convex ℝ length_interval := convex_Icc _ _
  rw [← Real.norm_eq_abs]
  exact hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) hb hv hu

/-- A joint, fixed seminorm bound on the two physical profiles. -/
def cap (ψ χ : 𝓢(ℝ,ℂ)) :=
  1 + SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ) + 2*SchwartzMap.seminorm ℝ 1 1 (𝓕 ψ) +
    SchwartzMap.seminorm ℝ 0 0 (𝓕 χ) + 2*SchwartzMap.seminorm ℝ 1 1 (𝓕 χ)

theorem cap_bounds (ψ χ : 𝓢(ℝ,ℂ)) :
    1≤cap ψ χ ∧ SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ) ≤ cap ψ χ ∧
    2*SchwartzMap.seminorm ℝ 1 1 (𝓕 ψ) ≤ cap ψ χ ∧
    SchwartzMap.seminorm ℝ 0 0 (𝓕 χ) ≤ cap ψ χ ∧
    2*SchwartzMap.seminorm ℝ 1 1 (𝓕 χ) ≤ cap ψ χ := by
  have h₁ : 0≤SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ) := apply_nonneg _ _
  have h₂ : 0≤SchwartzMap.seminorm ℝ 1 1 (𝓕 ψ) := apply_nonneg _ _
  have h₃ : 0≤SchwartzMap.seminorm ℝ 0 0 (𝓕 χ) := apply_nonneg _ _
  have h₄ : 0≤SchwartzMap.seminorm ℝ 1 1 (𝓕 χ) := apply_nonneg _ _
  unfold cap
  repeat' apply And.intro
  all_goals linarith

def profile (ψ χ : 𝓢(ℝ,ℂ)) (r s k : ℝ) (t : Triple) (u : ℝ) :=
  (𝓕 ψ) (r*t.1.1*u) * conj ((𝓕 ψ) (s*t.1.2*u)) * (𝓕 χ) (k*t.2*u)

theorem profile_bound (ψ χ : 𝓢(ℝ,ℂ)) (r s k : ℝ) (t : Triple) (u : ℝ) :
    ‖profile ψ χ r s k t u‖ ≤ (cap ψ χ)^3 := by
  obtain ⟨hA,hψ,_,hχ,_⟩ := cap_bounds ψ χ
  have hf (x : ℝ) := (SchwartzMap.norm_le_seminorm ℝ (𝓕 ψ) x).trans hψ
  have hg (x : ℝ) := (SchwartzMap.norm_le_seminorm ℝ (𝓕 χ) x).trans hχ
  rw [profile,norm_mul,norm_mul,Complex.norm_conj,pow_succ,pow_two]
  exact mul_le_mul (mul_le_mul (hf _) (hf _) (norm_nonneg _) (by linarith))
    (hg _) (norm_nonneg _) (by positivity)

theorem product_difference {A δ : ℝ} (hA : 0≤A) (hδ : 0≤δ)
    {a b c u v w : ℂ} (hu : ‖u‖≤A) (hv : ‖v‖≤A) (hb : ‖b‖≤A) (hc : ‖c‖≤A)
    (hau : ‖a-u‖≤A*δ) (hbv : ‖b-v‖≤A*δ) (hcw : ‖c-w‖≤A*δ) :
    ‖a*b*c-u*v*w‖ ≤ 3*A^3*δ := by
  rw [show a*b*c-u*v*w=(a-u)*b*c+u*(b-v)*c+u*v*(c-w) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul]
  calc
    _ ≤ A*δ*A*A+A*(A*δ)*A+A*A*(A*δ) := by gcongr
    _ = _ := by ring

theorem profile_difference (ψ χ : 𝓢(ℝ,ℂ)) (r s k : ℝ) (t : Triple)
    {u v : ℝ} (hu : u∈length_interval) (hv : v∈length_interval) :
    ‖profile ψ χ r s k t u - profile ψ χ r s k t v‖ ≤ 3*(cap ψ χ)^3*|u-v| := by
  obtain ⟨hA,hψ,hψ',hχ,hχ'⟩ := cap_bounds ψ χ
  have hf (x : ℝ) := (SchwartzMap.norm_le_seminorm ℝ (𝓕 ψ) x).trans hψ
  have hg (x : ℝ) := (SchwartzMap.norm_le_seminorm ℝ (𝓕 χ) x).trans hχ
  have hf' (x : ℝ) := (scaled_lipschitz (𝓕 ψ) x hu hv).trans
    (mul_le_mul_of_nonneg_right hψ' (abs_nonneg _))
  have hg' (x : ℝ) := (scaled_lipschitz (𝓕 χ) x hu hv).trans
    (mul_le_mul_of_nonneg_right hχ' (abs_nonneg _))
  unfold profile
  refine product_difference (by linarith) (abs_nonneg _) (hf _) ?_ ?_ (hg _) (hf' _) ?_ (hg' _)
  · rw [Complex.norm_conj]; exact hf _
  · rw [Complex.norm_conj]; exact hf _
  rw [← map_sub,Complex.norm_conj]
  exact hf' _

/-- Finite Abel summation for a chain of the actual moduli.
Only the common input estimate on subsets of these moduli is used. -/
theorem abel_rows (U : Finset ℕ) (F : Finset Triple) (y : ℕ → ℝ)
    (hy : ∀ d ∈ U, y d ∈ length_interval)
    (L : ℕ → (Triple → ℂ) →ₗ[ℂ] ℂ) {K : ℝ} (hk : 0≤K)
    (h : ∀ V ⊆ U, ∀ c : Triple → ℂ, ∀ C : ℝ, 0≤C → (∀ t ∈ F, ‖c t‖≤C) →
      ‖∑ d ∈ V, L d c‖ ≤ K*C)
    (f : ℝ → Triple → ℂ) {A B : ℝ} (ha : 0≤A) (hb : 0≤B)
    (hf : ∀ t ∈ F, ‖f (1/2) t‖ ≤ A)
    (hl : ∀ u ∈ length_interval, ∀ v ∈ length_interval, ∀ t ∈ F, ‖f u t-f v t‖ ≤ B*|u-v|) :
    ‖∑ d ∈ U, L d (f (y d))‖ ≤ K*(A+B/2) := by
  have haux : ∀ V ⊆ U, ∀ w ∈ length_interval, (∀ d ∈ V, w≤y d) →
      ‖∑ d ∈ V, L d (f (y d)-f w)‖ ≤ K*(B*(1-w)) := by
    intro V
    induction V using Finset.strongInductionOn with
    | _ V ih =>
      intro hv w hw hmin
      rcases V.eq_empty_or_nonempty with he|hne
      · subst V
        rw [sum_empty,norm_zero]
        exact mul_nonneg hk (mul_nonneg hb (sub_nonneg.mpr hw.2))
      obtain ⟨q,hq,hq'⟩ := exists_min_image V y hne
      have hqU := hy q (hv hq)
      have hd := hmin q hq
      have h₁ := h V hv (f (y q)-f w) (B*(y q-w)) (mul_nonneg hb (sub_nonneg.mpr hd))
        (fun t ht => by simpa only [Pi.sub_apply,abs_of_nonneg (sub_nonneg.mpr hd)] using (hl (y q) hqU w hw t ht))
      have h₂ := ih (V.erase q) (erase_ssubset hq) ((erase_subset _ _).trans hv)
        (y q) hqU (fun d hd => hq' d (mem_erase.mp hd).2)
      have he := sum_erase_add V (fun d => L d (f (y d)-f (y q))) hq
      rw [sub_self,map_zero,add_zero] at he
      rw [he] at h₂
      have hs : (∑ d ∈ V, L d (f (y d)-f w)) =
          (∑ d ∈ V, L d (f (y q)-f w)) + ∑ d ∈ V, L d (f (y d)-f (y q)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun d _ => ?_
        rw [← map_add]
        congr 1
        abel
      rw [hs]
      exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))
  have h₁ := h U (Subset.refl _) (f (1/2)) _ ha hf
  have h₂ := haux U (Subset.refl _) (1/2) (by unfold length_interval;norm_num)
    (fun d hd => (hy d hd).1)
  simp only [map_sub,sum_sub_distrib] at h₂
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₂ h₁).trans (le_of_eq (by ring)))


def row_map (M : ℕ) (η : ∀ p, ZMod p) (θ : ℕ → ∀ p, ZMod p) (a b E : ℕ)
    (F : Finset Triple) (m : ∀ d, ZMod d → ℂ) (d : ℕ) : (Triple → ℂ) →ₗ[ℂ] ℂ where
  toFun c := ∑ t ∈ F, if d.Coprime (det_abs a b E t) then
    m d (value b a E t) * local_sum d (θ d) 1 (value b a E t) *
    (c t * local_sum M η d (value b a E t)) else 0
  map_add' c g := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' z c := by
    rw [RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul]
    split <;> ring

def profile_sum (M : ℕ) (η : ∀ p, ZMod p) (U : Finset ℕ)
    (θ : ℕ → ∀ p, ZMod p) (a b E : ℕ) (F : Finset Triple)
    (c : Triple → ℂ) (m : ∀ d, ZMod d → ℂ)
    (D : ℝ) (ψ χ : 𝓢(ℝ,ℂ)) (r s k : ℝ) :=
  ∑ d ∈ U, row_map M η θ a b E F m d (fun t => c t * profile ψ χ r s k t (D/d))

set_option maxHeartbeats 800000 in
/-- Exact physical two-leg weight, after removing the slowly varying
modulus-only ratios into m. The constant is independent of r,s,k. -/
theorem smooth_window (hK : AllIncidenceRankFourBounds) (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ M : ℕ, ∀ [NeZero M], Squarefree M →
      ∀ η : (∀ p, ZMod p), (∀ p ∈ M.primeFactors, IsUnit (η p)) →
      ∀ D X : ℝ, 0<D → 0<X → 2*X<M →
      ∀ U : Finset ℕ, (∀ d ∈ U, d.Coprime M ∧ Squarefree d ∧ D≤d ∧ (d:ℝ)≤2*D) →
      ∀ θ : (ℕ → ∀ p, ZMod p), (∀ d ∈ U, ∀ p ∈ d.primeFactors, IsUnit (θ d p)) →
      ∀ a b E H : ℕ, a.Coprime b → 0<b → 0<E →
      ∀ F : Finset Triple, (∀ t ∈ F, marked a b E H t) →
      (∀ t ∈ F, value b a E t≠0 ∧ |(value b a E t:ℝ)|≤X) →
      ∀ c : Triple → ℂ, ∀ C : ℝ, 0≤C → (∀ t ∈ F, ‖c t‖≤C) →
      ∀ B : ℝ, ∀ m : (∀ d, ZMod d → ℂ), (∀ d ∈ U, ∀ t, ‖m d t‖≤B) →
      ∀ ψ χ : 𝓢(ℝ,ℂ), ∀ r s k : ℝ,
      ‖profile_sum M η U θ a b E F c m D ψ χ r s k‖^2 ≤
        (5*(cap ψ χ)^3/2)^2 * K * (M:ℝ)^ε * D^2 * B^2 * (D+X*Real.sqrt M/D+Real.sqrt M) *
          ((C*((2*H/b+1:ℕ):ℝ))^2*X) := by
  obtain ⟨K,hk,h⟩ := coprime_window hK ε hε
  refine ⟨K,hk,?_⟩
  intro M _ hM η hη D X hd hx hq U hu θ hθ a b E H hab hb hE F hf hs c C hC hw B m hm ψ χ r s k
  let L := row_map M η θ a b E F m
  let P := K * (M:ℝ)^ε * D^2 * B^2 * (D+X*Real.sqrt M/D+Real.sqrt M) *
    (((2*H/b+1:ℕ):ℝ)^2*X)
  have hp : 0≤P := by unfold P; positivity
  have hel (V : Finset ℕ) (hv : V⊆U) (v : Triple → ℂ) (A : ℝ)
      (ha : 0≤A) (hv' : ∀ t ∈ F, ‖v t‖≤A) :
      ‖∑ d ∈ V, L d v‖ ≤ Real.sqrt P * A := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hp]
    have ht := h M hM η hη D X hd hx hq V (fun d hd => hu d (hv hd))
      θ (fun d hd => hθ d (hv hd)) a b E H hab hb hE F hf hs v A ha hv' B m
      (fun d hd => hm d (hv hd))
    exact ht.trans (le_of_eq (by unfold P;ring))
  have hy (d : ℕ) (hd' : d∈U) : D/d ∈ length_interval := by
    obtain ⟨_,_,hl,hr⟩ := hu d hd'
    have hpos := hd.trans_le hl
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith),(div_le_one hpos).mpr hl⟩
  let f (u : ℝ) (t : Triple) := c t * profile ψ χ r s k t u
  have hA : 0≤cap ψ χ := zero_le_one.trans (cap_bounds ψ χ).1
  have hbase (t : Triple) (ht : t∈F) :
      ‖f (1/2) t‖ ≤ C * (cap ψ χ)^3 := by
    unfold f
    rw [norm_mul]
    exact mul_le_mul (hw t ht) (profile_bound ψ χ _ _ _ _ _) (norm_nonneg _) hC
  have hinc (u : ℝ) (hu : u∈length_interval) (v : ℝ) (hv : v∈length_interval)
      (t : Triple) (ht : t∈F) : ‖f u t - f v t‖ ≤ 3*C*(cap ψ χ)^3*|u-v| := by
    unfold f
    rw [← mul_sub,norm_mul]
    exact (mul_le_mul (hw t ht) (profile_difference ψ χ _ _ _ _ hu hv)
      (norm_nonneg _) hC).trans (le_of_eq (by ring))
  have hab := abel_rows U F (fun d => D/d) hy L (Real.sqrt_nonneg _) hel f
    (A:=C*(cap ψ χ)^3) (B:=3*C*(cap ψ χ)^3) (by positivity) (by positivity) hbase hinc
  refine (pow_le_pow_left₀ (norm_nonneg _) hab 2).trans (le_of_eq ?_)
  rw [mul_pow,Real.sq_sqrt hp]
  unfold P
  ring

#print axioms smooth_window
#print axioms scaled_lipschitz
#print axioms cap_bounds
#print axioms profile_bound
#print axioms product_difference
#print axioms profile_difference
#print axioms abel_rows
end PrimeGap37.PeriodFront.Window


