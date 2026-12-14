import Target168PreRowsFineWindow
import Target168PreRowsAggregate
/-! From each actual pair on either leg select the original witness
for the six-label estimate. Canonical CRT labels are used on both sides. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT PreDiv PreRegular PreShared
variable {H u s l m : ℝ} {X N : ℕ} {t : PreDiv.Triple} {L B P Q : ℝ}
  {S : Finset ℕ} {R : ℕ → Finset ℕ} {J : Finset Raw} {k : ℕ × ℕ}
  {j : Coherent} {α : ℕ → ℂ} {f : Fin N → ℕ}
set_option maxHeartbeats 3200000

structure Literature (X : ℕ) (m : ℝ) (α : ℕ → ℂ) (f : Fin N → ℕ) (L B P Q : ℝ) : Prop where
  inj : Function.Injective f
  short : ∀ i, 0 < f i ∧ (f i:ℝ) ≤ 2*(X:ℝ)^m
  coeff : ∀ i, ‖α (f i)‖ ≤ L
  hB : 0 ≤ B
  hP : 0 ≤ P
  hQ : 0 ≤ Q
  weil : PreFlat.WeilTwo
  fkm : PreFlat.FKM B
  prim : SYPrimitive X 2 2 ((X:ℝ)^m) P N
  sel : ∀ r : ℕ, 0 < r → r ≤ X → SY828 (interval f) ((X:ℝ)^m) r Q

variable (A : Anchor X H u s l m t J k) (v : Slot)

theorem actual_read (F : Linked X H u s l m t S R) {d : Raw}
    (hd : within S R d) (hk : pair d = k) :
    ∃ a : At A v, Reads d a ∧ Squarefree a.u.val ∧ Squarefree a.v.val :=
  sample_of_pair F hd (hk.trans (A.group_eq _ (width_pos A.K_pos v)).symm)

theorem actual_lifted (F : Linked X H u s l m t S R) {d : Raw}
    (hd : within S R d) (hk : pair d = k) {a : At A v} (h : Reads d a) :
    lifted A.sel (refPacket A v) a := by
  obtain ⟨Z,T,b',hx,_,ht,_,hr,_⟩ := F.witness _ hd.1 _ hd.2.1
  let p : ℕ+ := ⟨d.r',(F.witness _ hd.1 _ hd.2.2.1).facts.2.1⟩
  have h₁ : pair d = key A.sel (refPacket A v) := hk.trans (A.group_eq _ _).symm
  have hg : Leg.g T b' p = Leg.g A.sel A.h A.partner := by
    rw [Leg.g,hr]
    exact congrArg Prod.fst h₁
  refine ⟨Z,T,b',p,hx.trans A.hx.symm,congrArg PreDiv.b (ht.trans A.ht.symm),hg,?_⟩
  have h₂ := h.u
  change Leg.g A.sel A.h A.partner * a.u.val = d.r at h₂
  rw [Leg.U,hg,hr,← h₂,Nat.mul_div_cancel_left _ (Leg.g_pos _ _ _)]

theorem actual_map (F : Linked X H u s l m t S R) (hJ : ∀ d ∈ J, within S R d)
    (I : Finset Raw) (hi : I ⊆ J) (hk : ∀ d ∈ I, pair d = k) :
    ∃ σ : Raw → At A v, ∀ d ∈ I, Reads d (σ d) ∧ Squarefree (σ d).u.val ∧
      Squarefree (σ d).v.val := by
  obtain ⟨b,_,_⟩ := actual_read A v F (hJ _ A.mem) A.code
  have h (d : Raw) : ∃ a : At A v, d ∈ I → Reads d a ∧ Squarefree a.u.val ∧ Squarefree a.v.val := by
    by_cases h : d ∈ I
    · obtain ⟨a,ha⟩ := actual_read A v F (hJ d (hi h)) (hk d h)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨b,by simp [h]⟩
  exact ⟨fun d => (h d).choose,fun d => (h d).choose_spec⟩

theorem actual_sel (a : Literature X m α f L B P Q) (h : A.Y.q ≤ 1) :
    SY828 (interval f) ((A.Y.x:ℝ)^m) ((A.Y.x:ℝ)^uExp A.sel (refPacket A v)) Q := by
  rw [(tv_scales A.sel (refPacket A v)).2.1,A.hx]
  apply a.sel _ (Leg.U_pos _ _ _)
  apply le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero A.Y.squarefree.ne_zero)
    (by rw [← Leg.product A.sel A.h A.partner];exact dvd_mul_left _ _))
  apply le_trans _ A.hx.le
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [← index_rpow A.Y (Nat.pos_of_ne_zero A.Y.squarefree.ne_zero)]
  exact (Real.rpow_le_rpow_of_exponent_le (base_gt_one A.Y).le h).trans_eq (Real.rpow_one _)

end PrimeGap37.PreMoving
end
