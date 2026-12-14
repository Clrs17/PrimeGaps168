import Target168PreRowsCanRead
/-! A canonical index and two CRT labels for each real sample.
The admissible support is unchanged. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT PreDiv PreRegular PreShared
variable {H u s l m : ℝ} {X N : ℕ} {t : PreDiv.Triple} {L B P Q : ℝ}
  {S : Finset ℕ} {R : ℕ → Finset ℕ} {J : Finset Raw} {k : ℕ × ℕ}
  {α : ℕ → ℂ} {f : Fin N → ℕ}
set_option maxHeartbeats 4000000

def Faithful (I : Finset Raw) (z : Entry Raw H u s l m) :=
  z.I = I ∧ ∀ d ∈ I, Reads d (z.σ d)

theorem legal_entry (A : Anchor X H u s l m t J k) (v : Slot)
    (F : Linked X H u s l m t S R) (hJ : ∀ d ∈ J, within S R d)
    (I : Finset Raw) (hi : I ⊆ J) (hk : ∀ d ∈ I, pair d = k)
    (hc : ∀ d ∈ I, InSlot A.K d.c v)
    (j : Coherent) (a : Literature X m α f L B P Q)
    (hm : 0 ≤ m) (hp : PreDiv.P t ≤ X^4) (hl : l+0.000004 ≤ 1) :
    ∃ z : Entry Raw H u s l m, Legal X t j α f L B P Q (k,v) z ∧
      (∃ w ∈ S, ∃ r ∈ R w, z.Y.Q = PreDiv.b t*w*r) ∧ Faithful I z := by
  obtain ⟨σ,hσ⟩ := actual_map A v F hJ I hi hk
  have he := Leg.e_pos A.sel A.h A.partner A.d.c
  let z : Entry Raw H u s l m :=
    ⟨A.Y,A.sel,refPacket A v,I,σ,fun d => label (σ d) j he,
      fun d => label (reverse (σ d)) j he⟩
  have win (d : Raw) (hd : d ∈ I) :=
    real_window A v F hJ (hi hd) (hk _ hd) (hc _ hd) (hσ d hd).1
  have hq := A.hq.trans hl
  refine ⟨z,⟨A.hx,A.ht,A.group_eq _ _,width_dyadic A.K v,A.hq,hq,A.bound hm hp,
    (fun d hd => actual_lifted A v F (hJ _ (hi hd)) (hk d hd) (hσ d hd).1),?_⟩,
    ⟨A.d.s,(hJ _ A.mem).1,A.d.r,(hJ _ A.mem).2.1,A.hQ⟩,rfl,fun d hd => (hσ d hd).1⟩
  change Source A.sel (refPacket A v) I σ _ _ j α f L B P Q
  refine ⟨?_,fun d hd => (win d hd).1,fun d hd => (win d hd).2.1,
    fun d hd => (win d hd).2.2.1,fun d hd => (win d hd).2.2.2,
    fun d hd => (hσ d hd).2.1,fun d hd => (hσ d hd).2.2,?_,
    fun d hd => label_leg _ _ he (hσ d hd).2.1,
    fun d hd => label_leg _ _ he (hσ d hd).2.2,a.inj,?_,a.coeff,
    a.hB,a.hP,a.hQ,a.weil,a.fkm,?_,actual_sel A v a hq⟩
  · intro d hd d' hd' h
    exact Reads.inj (σ d') (h ▸ (hσ d hd).1) (hσ d' hd').1
  · intro d hd d' hd'
    have hsign : (0 < (σ d).c₀) ↔ (0 < (σ d').c₀) := by
      rw [← sign_read (hσ d hd).1 he,← sign_read (hσ d' hd').1 he]
      simpa only [decide_eq_decide] using ((hc d hd).2.2.trans (hc d' hd').2.2.symm)
    unfold sameSign
    omega
  · rw [A.hx]
    exact a.short
  · rw [A.hx]
    exact a.prim

end PrimeGap37.PreMoving
end
