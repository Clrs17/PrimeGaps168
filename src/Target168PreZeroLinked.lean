import Target168PreZeroCaps
import Target168PreZeroScale
/-! No auxiliary Band, omega or divisor condition remains. The anchor is
an original modulus at the bottom of the nonempty cell. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}

open ExtV ExtVRows RoughContinuous SixthRows SwitchSixthAudit MissingMacro

def zeroTerm (t : Triple) (S : Finset ℕ) (R : ℕ → Finset ℕ) (I : Finset ℕ)
    (a : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (ψ0 : ℂ) :=
  ∑ v ∈ S, ∑ r ∈ R v ×ˢ R v, ∑ p ∈ I ×ˢ I,
    origin a (P t) (b t) (common r) (reduce r).1 (reduce r).2 v p.1 p.2 η α ψ0

theorem zero_linked {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ {H u s l m : ℝ} {t : Triple} {S : Finset ℕ}
      {R : ℕ → Finset ℕ}, Linked X H u s l m t S R →
      MicroGap H l → m ≤ u+micro → Shape H u s →
      ∃ Z : Physical, Z.x = X ∧ (∃ v ∈ S, ∃ r ∈ R v, Z.Q = b t * v * r) ∧
      (∀ v ∈ S, ∀ r ∈ R v, Z.Q ≤ b t * v * r) ∧
      ∀ (I : Finset ℕ) (a : ℕ) (η : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (ψ0 : ℂ),
      (∀ n ∈ I, 0 < n ∧ (n:ℝ) ≤ 2*(X:ℝ)^m ∧ n ≤ X^2) →
      ‖ψ0‖ ≤ (X:ℝ)^ε*Hb X Z.q m (Z.index (P t)) truncEps →
      (∀ v ∈ S, ∀ r ∈ R v, ‖η r v‖ ≤ (X:ℝ)^ε) →
      (∀ n ∈ I, ‖α n‖ ≤ (X:ℝ)^ε) →
      rowContribution X Z.q m (Z.index (A t)) (Z.index (b t)) (Z.index (P t))
        truncEps ‖zeroTerm t S R I a η α ψ0‖ ≤
        ((X:ℝ)^ε)^3 * (2 * Real.sqrt (262144*(X:ℝ)^ε) *
        ((X:ℝ)^(-saving) * fee t)) := by
  filter_upwards [tau_cap 8 ε he,PreMoving.omega_eventually
    (by norm_num : (0:ℝ) < 2) (le_refl (0:ℝ)) he] with X hτ hω
  intro H u s l m t S R F hg hm hw
  obtain ⟨v,hv,r,hr,w,_,hw₀,hws,hvspan,hqspan⟩ := F.span
  obtain ⟨Z,W,h,rfl,hq,rfl,_,_,hq'⟩ := F.witness _ hv _ hr
  have hb : 0 < (b (triple Z h):ℝ) := Nat.cast_pos.mpr (b_pos _)
  refine ⟨Z,rfl,⟨v,hv,r,hr,hq⟩,?_,?_⟩
  · intro y hy z hz
    have hu := (div_le_iff₀ hb).mp (hqspan _ hy _ hz).1
    rw [hq]
    have hu' : ((b (triple Z h)*v*r:ℕ):ℝ) ≤ ((b (triple Z h)*y*z:ℕ):ℝ) := by
      refine hu.trans_eq ?_
      push_cast; ring
    exact_mod_cast hu'
  intro I a η α ψ0 hI hψ hη hα
  have hq0 : (Z.x:ℝ)^Z.q / (Z.x:ℝ)^Z.index (h.b Z) =
      ((b (triple Z h)*v*r:ℕ):ℝ)/b (triple Z h) := by
    rw [← hq, index_rpow Z (h.b_pos Z)]
    exact congrArg (fun y : ℝ => y / (h.b Z:ℝ)) (index_rpow Z
      (show 0 < Z.Q from Nat.pos_of_ne_zero Z.squarefree.ne_zero))
  have hx := base_pos Z
  let B : Band ((Z.x:ℝ)^Z.q / (Z.x:ℝ)^Z.index (h.b Z)) w ((Z.x:ℝ)^m) ((Z.x:ℝ)^ε) :=
    ⟨S,R,I,by positivity,by positivity,hvspan,by rw [hq0]; exact hqspan,
     fun n hn => ⟨(hI n hn).1,(hI n hn).2.1⟩,
     fun _ _ _ hp i hi j hj _ => hτ _ (F.delta hp (hI i hi).2.2 (hI j hj).2.2)⟩
  exact zero_physical W h 1 hg hq' hm hw hws (Real.one_le_rpow (base_gt_one Z).le he.le)
    B a η α ψ0 (by positivity) hψ hη hα (fun _ hy _ hz _ hd => F.omega hω hy hz hd)

#print axioms zero_linked

end PrimeGap37.PreDiv
end

