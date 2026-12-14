import Target168SwitchAbel

/-! target168_rough_flag.md §§1--2.
Finite-dimensional projection calculus in the actual finite span of the
rough tests. U 0 denotes the prime direction.  The last test can be zero.
To work with natural indices repeat the last test after the last cut. -/
noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace PrimeGap37.RoughFlag
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def tailSpace (U : ℕ → E) (i : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (U '' Set.Ici i)

def sectionP (U : ℕ → E) (i : ℕ) := (tailSpace U i).starProjection (U 0)
def layer (U : ℕ → E) (i : ℕ) := sectionP U i - sectionP U (i+1)
def loss (U : ℕ → E) (i : ℕ) : ℝ := ‖U 0 - sectionP U i‖ ^ 2

variable (U : ℕ → E)
omit [FiniteDimensional ℝ E] in
theorem tails (i : ℕ) : U i ∈ tailSpace U i :=
  Submodule.subset_span ⟨i, Set.self_mem_Ici, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem nested : Antitone (tailSpace U) := by
  intro i j hij
  exact Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.mpr hij))

theorem section_mem (i : ℕ) : sectionP U i ∈ tailSpace U i :=
  Submodule.starProjection_apply_mem _ _

theorem first_section : sectionP U 0 = U 0 :=
  (Submodule.starProjection_eq_self_iff).mpr (tails U 0)

theorem layer_mem (i : ℕ) : layer U i ∈ tailSpace U i :=
  Submodule.sub_mem _ (section_mem U i)
    (nested U (Nat.le_succ i) (section_mem U (i+1)))

theorem normal (i : ℕ) (u : E) (hu : u ∈ tailSpace U i) :
    ⟪U 0 - sectionP U i, u⟫ = 0 :=
  Submodule.starProjection_inner_eq_zero _ _ hu

theorem layer_orth (i j : ℕ) (h : i < j) :
    ⟪layer U i, layer U j⟫ = 0 := by
  have h1 := normal U i _ (nested U h.le (layer_mem U j))
  have h2 := normal U (i+1) _ (nested U h (layer_mem U j))
  rw [inner_sub_left] at h1 h2
  rw [layer,inner_sub_left]
  linarith

theorem layer_loss (i : ℕ) : ‖layer U i‖^2 = loss U (i+1) - loss U i := by
  have he : U 0 - sectionP U (i+1) = U 0 - sectionP U i + layer U i := by
    unfold layer
    abel
  rw [loss,loss,he,norm_add_sq_real,normal U i _ (layer_mem U i)]
  ring

theorem zero_loss : loss U 0 = 0 := by simp [loss, first_section]

theorem trial_bound (i : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (hp : ‖U 0‖^2 = 1) (hz : ⟪U 0,U i⟫ = 1) (hu : ‖U i‖^2 ≤ 1+r) :
    loss U i ≤ r/(1+r) := by
  let z := (1/(1+r)) • U i
  have hm : sectionP U i - z ∈ tailSpace U i :=
    Submodule.sub_mem _ (section_mem U i) (Submodule.smul_mem _ _ (tails U i))
  have hl : loss U i ≤ ‖U 0 - z‖^2 := by
    have he : U 0 - z = U 0 - sectionP U i + (sectionP U i - z) := by abel
    rw [loss,he,norm_add_sq_real,normal U i _ hm]
    nlinarith [sq_nonneg ‖sectionP U i - z‖]
  apply hl.trans
  have ha : 0 < 1 + r := by linarith
  dsimp only [z]
  rw [norm_sub_sq_real,hp,real_inner_smul_right,hz,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  linarith

theorem price_abel (n : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i < n, 0 ≤ a i) (hdec : Antitone a)
    (hb : b 0 = 0) (hc : ∀ k ≤ n, loss U k ≤ b k) :
    (∑ i ∈ range n, a i * ‖layer U i‖^2) ≤
    ∑ i ∈ range n, a i * (b (i+1)-b i) := by
  simp only [layer_loss]
  apply SwitchAbel.prefix_abel n _ _ _ ha (fun i _ => hdec (Nat.le_succ i))
  intro k hk
  simp only [sum_range_sub,zero_loss,hb,sub_zero]
  exact hc k hk

theorem price_shrink {ψ : ℝ} (h : 0 ≤ ψ) :
    2 * (1/(1+ψ)) - (1/(1+ψ))^2 - ψ*(1/(1+ψ))^2 = 1/(1+ψ) := by
  have ht : 0 < 1+ψ := by linarith
  field_simp
  ring

#print axioms tails
#print axioms nested
#print axioms section_mem
#print axioms first_section
#print axioms layer_mem
#print axioms normal
#print axioms layer_orth
#print axioms layer_loss
#print axioms zero_loss
#print axioms trial_bound
#print axioms price_abel
#print axioms price_shrink
end PrimeGap37.RoughFlag
