import Target168PreRowsAnchor
import Target168PreRowsSlot
/-! SameBand gives factor 2 in each outer variable, independently
of which actual q has the minimum shared s. -/
noncomputable section
open Finset
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT PreDiv PreRegular
variable {H u s l m : ℝ} {X g e : ℕ} {t : PreDiv.Triple}
  {S : Finset ℕ} {R : ℕ → Finset ℕ} {J : Finset Raw} {k : ℕ × ℕ}
set_option maxHeartbeats 3000000

theorem band_compare (F : Linked X H u s l m t S R)
    {v v' r r' : ℕ} (hv : v ∈ S) (hr : r ∈ R v) (hv' : v' ∈ S) (hr' : r' ∈ R v') :
    (r:ℝ) ≤ 2*r' := by
  have h := (F.same v hv r hr v' hv' r' hr').2
  have h' := (F.same v' hv' r' hr' v hv r hr).1
  have hb := b_pos t
  have hp := (F.witness _ hv _ hr).facts.1
  push_cast at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < b t * (v:ℝ) by positivity)
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (b t))) (Nat.cast_nonneg r'))
    (Real.sqrt_nonneg 2)).trans_eq
  rw [show Real.sqrt 2*((b t:ℝ)*(Real.sqrt 2*v)*r') =
    (Real.sqrt 2)^2*(b t:ℝ)*v*r' by ring,Real.sq_sqrt (by norm_num)]
  ring

theorem reduced_compare {r r' n n' : ℕ} (hg : 0 < g) (hn : g*n=r) (hn' : g*n'=r')
    (h : (r:ℝ) ≤ 2*r') : (n:ℝ) ≤ 2*n' := by
  rw [← hn,← hn',Nat.cast_mul,Nat.cast_mul,mul_left_comm] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr hg)

theorem sign_read {d : Raw} {a : Sample g e} (h : Reads d a) (he : 0 < e) :
    (0 < d.c) ↔ 0 < a.c₀ := by
  rw [← h.c]
  exact mul_pos_iff_of_pos_left (by exact_mod_cast he)

theorem slot_read {d : Raw} {a : Sample g e} (h : Reads d a) (he : 0 < e)
    {K : ℝ} {v : Slot} (hv : InSlot K d.c v) :
    shellWidth K v/e ≤ (a.c₀.natAbs:ℝ) ∧ (a.c₀.natAbs:ℝ) ≤ 2*(shellWidth K v/e) := by
  have hp : (0:ℝ) < e := by exact_mod_cast he
  obtain ⟨h₁,h₂,_⟩ := hv
  rw [← h.c,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul] at h₁ h₂
  rw [div_le_iff₀ hp,← mul_div_assoc,le_div_iff₀ hp,mul_comm (a.c₀.natAbs:ℝ)]
  exact ⟨h₁,h₂.le⟩

variable (A : Anchor X H u s l m t J k) (v : Slot)

def refPacket := A.packet (shellWidth A.K v) (width_pos A.K_pos v)
abbrev At := ActualSample A.sel (refPacket A v)

theorem real_window (F : Linked X H u s l m t S R)
    (hJ : ∀ d ∈ J, within S R d) {d : Raw} (hd : d ∈ J) (hk : pair d = k)
    (hc : InSlot A.K d.c v) {a : At A v} (h : Reads d a) :
    let H := refPacket A v
    let V := (A.Y.x:ℝ)^vExp A.sel H
    let U := (A.Y.x:ℝ)^uExp A.sel H
    let W := (A.Y.x:ℝ)^wExp A.sel H
    let C := Czero A.sel H
    PreHit.Window V U C a ∧ U ≤ 2*a.u.val ∧ W ≤ (a.s.val:ℝ)*Leg.g A.sel A.h A.partner ∧
    C ≤ (a.c₀.natAbs:ℝ) := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := tv_scales A.sel (refPacket A v)
  have he := Leg.e_pos A.sel A.h A.partner A.d.c
  have hg := Leg.g_pos A.sel A.h A.partner
  have hs := slot_read h he hc
  have hq : Leg.g A.sel A.h A.partner * Leg.U A.sel A.h A.partner = A.d.r :=
    (Leg.outer_product _ _ _).trans A.hr
  have hx := hJ _ hd
  have hy := hJ _ A.mem
  have hh : (d.s:ℝ) ≤ 2*A.d.s :=
    (F.same d.s hx.1 d.r hx.2.1 A.d.s hy.1 A.d.r hy.2.1).1.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
        (Nat.cast_nonneg A.d.s))
  dsimp only
  rw [h₁,h₂,h₃,Czero,h₄]
  change PreHit.Window (Leg.V A.sel A.h) (Leg.U A.sel A.h A.partner) _ a ∧ _
  refine ⟨⟨by rw [h.s,A.hs];exact hh,
    reduced_compare hg h.u hq (band_compare F hx.1 hx.2.1 hy.1 hy.2.1),
    reduced_compare hg h.v hq (band_compare F hx.1 hx.2.2.1 hy.1 hy.2.1),hs.2⟩,
    reduced_compare hg hq h.u (band_compare F hy.1 hy.2.1 hx.1 hx.2.1),?_,hs.1⟩
  change ((Leg.w A.sel A.h A.partner:ℕ):ℝ) ≤ _
  rw [Leg.w,A.hs,Nat.cast_mul,h.s]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.low _ hd hk)) (Nat.cast_nonneg _)

end PrimeGap37.PreMoving
end
