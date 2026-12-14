import Target168PreHighFamily
import Target168PreHighPaid
import Target168PreHighLog
import Target168PreFree
/-! One physical three-smooth box of the actual separated family.
Keep the complex sum inside each occupied half-octave. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT Helmert GateAuditFrozen RoughChoice PreU
open GateAuditCenter (Test)
open RoughSchedule (read)
open GateAuditOrdinary (physical)
variable {X j k q a : ℕ} {T : Test} {i : Box.Owner} {l m : ℝ}

open PrePoisson UnifiedError
theorem physical_three (hl : ExtY.Legal T j k) (i : Box.Owner)
    (hr : (actualRow T).1 ≤ 534000) (e r A J : ℕ) (hj : 10000000000 ≤ J) :
    ∀ᶠ X : ℕ in atTop, ∀ (ω : ExtY.Colour X (Mass.W H X) i) (a : ℕ),
    ExtY.Projects (root X) ω a →
    ∀ (l m : ℝ) (Q S : Finset ℕ) (f : ℕ → ℝ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
      (x y z : FreeAxis) (Bw B : ℝ),
      Q.Nonempty → Q ⊆ middleModuli i j k X l →
      0.499986 ≤ l → 0 ≤ m → m ≤ read (actualRow T).2.2.1+micro →
      (∀ n ∈ ms, ∀ u ∈ x.I, ∀ v ∈ y.I, ∀ w ∈ z.I, n.val*(u*v*w) ∈ S) →
      (∀ n ∈ S, (f n:ℂ) = ordered ms α x y z n) →
      (∀ b ∈ ({x,y,z} : Finset FreeAxis),
        1 ≤ b.N ∧ b.sup ≤ (X:ℝ)^2 ∧ seminorm b.F J ≤ X) →
      (∑ n ∈ ms, ‖α n‖) ≤ (X:ℝ)^3 →
      0 ≤ Bw → 0 ≤ B → B*Bw^3 ≤ (Real.log X)^r →
      (∀ n ∈ ms, (n.val:ℝ) ≤ 2*(X:ℝ)^m ∧ n.val ≤ X^2) →
      (∀ t, ‖x.ft t‖ ≤ Bw ∧ ‖y.ft t‖ ≤ Bw ∧ ‖z.ft t‖ ≤ Bw) →
      (∀ n ∈ ms, ‖α n‖ ≤ B * ExtH.tau n ^ e) →
      ∃ G : Family X (read (actualRow T).1) (read (actualRow T).2.2.1)
        (read (actualRow T).2.2.2.2) l m (positives Q),
        MicroGap (read (actualRow T).1) l ∧
        (∀ q ∈ positives Q, (q.val:ℝ) < (X:ℝ)^(0.539:ℝ) ∧ a.Coprime q.val) ∧
        (∀ t ∈ G.keys x y z, P t ≤ X^3) ∧
        (∑ q ∈ Q, weight q * |discrepancy S f q a|) ≤
        ‖∑ t ∈ G.keys x y z, ∑ w ∈ grid X, G.piece a ms α x y z t w‖ +
          2*((X:ℝ)/(Real.log X)^A) := by
  filter_upwards [live_family hl i hr,free_box T i j k hl e r A J hj,
    eventually_gt_atTop 1] with X hG hF hx
  intro ω a ha l m Q S f ms α x y z Bw B hne hq hlo hm hu hs hf hc hw hBw hb hB hn ht hα
  obtain ⟨hg,hp,⟨G⟩⟩ := hG ω a ha l m Q hne hq hlo hm hu
  have hshape := RoughSchedule.sixth_shape (actualRow T) (actualRow_spec hl).1 hr
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx.le
  have hM : (X:ℝ)^m ≤ (X:ℝ)^(0.129486:ℝ) := Real.rpow_le_rpow_of_exponent_le hx'
    (by unfold micro at hu; linarith [hshape.short])
  refine ⟨G,hg,hp,fun _ h => G.support_bound (fun _ h' => (hp _ h').1)
    (hc x (by simp)).1 (hc y (by simp)).1 (hc z (by simp)).1 h,?_⟩
  rw [← G.cell_sum]
  exact hF ω a ha Q S f ms α x y z _ _ _ (fun _ h => (mem_filter.mp (hq h)).1)
    hs hf hc hw (by positivity) hM hBw hb hB hn ht hα

#print axioms physical_three

end PrimeGap37.PreDiv
end

