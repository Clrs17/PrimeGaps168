import Target168PreHighLabels
/-! Song–Yue 80_proof.tex L1553 and Lemma 8.28, L1598–1608.
Apply the theorem on the full short interval *after* forming each
nonnegative squared correlation. No selected divisor depends on labels. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreRegular
open PreDiv
set_option maxHeartbeats 1200000

theorem moment_mono {I J : Finset ℕ} (h : I ⊆ J) (A : Finset ℕ+) :
    PreRows.selectedMoment I A ≤ PreRows.selectedMoment J A :=
  sum_le_sum_of_subset_of_nonneg (PreRows.six_subset h) (fun _ _ _ => sq_nonneg _)

theorem SY828.restrict {I J : Finset ℕ} {M U C : ℝ} (h : SY828 J M U C) (hi : I ⊆ J) :
    SY828 I M U C :=
  fun F hF A D L hl hm hd =>
    (moment_mono hi A).trans (h F hF A D L hl hm hd)

theorem selected_labels {X : ℕ} {m C : ℝ} {ms : Finset ℕ+}
    (hl : ∀ n ∈ ms, (n.val:ℝ) ≤ 2*(X:ℝ)^m)
    (h : ∀ d : ℕ, 0 < d → d ≤ X →
      SY828 (Icc 1 ⌊2*(X:ℝ)^m⌋₊) ((X:ℝ)^m) d C) :
    ∀ d : ℕ, 0 < d → d ≤ X → SY828 (labels ms) ((X:ℝ)^m) d C := by
  intro d hd hd'
  refine (h d hd hd').restrict ?_
  intro n hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
  exact mem_Icc.mpr ⟨a.property,Nat.le_floor (hl a ha)⟩

#print axioms moment_mono
#print axioms SY828.restrict
#print axioms selected_labels
end PrimeGap37.PreRegular
end
