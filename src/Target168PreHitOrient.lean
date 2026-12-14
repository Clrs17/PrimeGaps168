import Target168PreHitExpand
import Target168PreHitWall
/-! First crossing on the original tricolour key, last_solution §§1,5.
Only the crossed axis is expanded to a full pair of terminal slabs. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree SwitchStopping PreU
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 2000000
variable {x m A R j k : ℕ} {i : Owner} {T : Test} {s : TriKey}
variable {S a₁ a₂ f g : ℕ → ℝ} {V : Finset ℕ} {a l J : ℝ}

open PreRough

def frozen (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (c u v : Fin 3)
    (a₁ a₂ : ℕ → ℝ) :=
  block (seeds i x A s) a₁ a₂ (gateAxis (strongSlab A x (s.2 c)) (hitArm T x A R s u v))

theorem frozen_swap (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (c u v : Fin 3)
    (a₁ a₂ : ℕ → ℝ) :
    frozen T i x A R s c u v a₁ a₂ = frozen T i x A R s c v u a₂ a₁ := by
  simp only [frozen,block,hitArm,tagJoint]
  rw [max_comm,conv_comm a₁ a₂]

theorem frozen_triangle (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (c u v : Fin 3)
    (a₁ a₂ : ℕ → ℝ) (q a : ℕ) :
    |discrepancy (ExtY.interval i x) (frozen T i x A R s c u v a₁ a₂) q a| ≤
    |discrepancy (ExtY.interval i x) (terminal T i x A R s c u v a₁ a₂) q a| +
      absoluteError (ExtY.interval i x) (edgeDiff T i x A R s c u v a₁ a₂) q a := by
  have he : discrepancy (ExtY.interval i x) (frozen T i x A R s c u v a₁ a₂) q a =
      discrepancy (ExtY.interval i x) (terminal T i x A R s c u v a₁ a₂) q a +
      discrepancy (ExtY.interval i x) (edgeDiff T i x A R s c u v a₁ a₂) q a := by
    simp only [PreX.discrepancy_eq,←sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold edgeDiff wall frozen hitArm block terminal
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_discrepancy_le_absoluteError ..))

theorem frozen_paid (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : ExtY.Legal T j k) (i : Owner) (hr : (actualRow T).1 ≤ 534000)
    (b e κ : ℕ) (K : ℝ) (hk : 0 < K) (he : PreX.degree 12 b (39+κ)+1 ≤ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, PreX.ProgressionMoment x 12 b K →
    ∀ A, 44 ≤ A → ∀ s ∈ activeTriples T i x A, ∀ (c u v : Fin 3) (a₁ a₂ : ℕ → ℝ),
    (∀ n, a₁ n ≠ 0 → n ∈ strongSlab A x (s.2 u)) →
    (∀ n, a₂ n ≠ 0 → n ∈ strongSlab A x (s.2 v)) →
    FullArm T x a₁ → FullArm T x a₂ →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    (∑ q ∈ PreX.moduli i j k x, PreX.weight q * |discrepancy (ExtY.interval i x)
      (frozen T i x A (resolution e x) s c u v a₁ a₂) q a|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨C,hC,hp⟩ := terminal_paid hDK hl i b e κ K hk (by omega)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hp,edge_paid hl i hr b e κ K hk he] with x ht hw
  intro hP A hA s hs c u v a₁ a₂ h₁ h₂ ha hb ω a hω
  have aux (u v : Fin 3) (f g : ℕ → ℝ)
      (huv : lo (slab A x (s.2 v)) ≤ lo (slab A x (s.2 u)))
      (hf : ∀ n, f n ≠ 0 → n ∈ strongSlab A x (s.2 u)) (hf' : FullArm T x f)
      (hg' : FullArm T x g) :
      (∑ q ∈ PreX.moduli i j k x, PreX.weight q * |discrepancy (ExtY.interval i x)
        (frozen T i x A (resolution e x) s c u v f g) q a|) ≤
        (C+1)*x/(Real.log x)^(39+κ) := by
    have hh := ht hP A hA s hs c u v f g huv hf hf' hg' ω a hω
    have hg := hw hP A hA s hs c u v f g hf' hg' ω a hω
    refine le_trans ?_ ((add_le_add hh hg).trans_eq (by ring))
    rw [←sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (frozen_triangle ..) (by unfold PreX.weight; positivity)
  rcases le_total (lo (slab A x (s.2 v))) (lo (slab A x (s.2 u))) with h|h
  · exact aux u v a₁ a₂ h h₁ ha hb
  simp_rw [frozen_swap T i x A (resolution e x) s c u v a₁ a₂]
  exact aux v u a₂ a₁ h h₂ hb ha

#print axioms frozen_swap
#print axioms frozen_triangle
#print axioms frozen_paid
end PrimeGap37.PreHit
end
