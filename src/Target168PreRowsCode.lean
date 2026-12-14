import Target168PreRowsFrame
/-! Reconstruct the two physical samples from the data counted at 80:1638.
The line quotient retains all γ lifts. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A z gamma)
variable {g e : ℕ} {V U C0 W : ℝ} {K : ℕ} {a b x y l r' : Sample g e}
set_option maxHeartbeats 1800000

def lift (x y : Sample g e) :=
  (x.v.val / A x y / gamma x y, x.v.val / A x y % gamma x y)
def pair (x y : Sample g e) := (coeff x y,coeff y x)
def wd (x : Sample g e) := x.s.val*g/e
def numeratorAt (a b : Sample g e) (d : ℕ × ℕ) :=
  ((d.1 * A a b : ℕ) : ℤ) - ((d.2 * A b a : ℕ) : ℤ)

theorem Frame.lift_mem (s : Frame V U C0 W K a b x y) (ha : U ≤ 2*a.u.val) :
    lift x y ∈ range 5 ×ˢ range (gamma a b) := by
  rw [← s.hγ]
  apply mem_product.mpr
  apply PreHit.period_index (PreHit.gam_pos x y) (A_pos x y)
  rw [PreHit.gam_A x y]
  have h := s.hx.v.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
  rw [s.left]
  exact_mod_cast h.trans_eq (show (2:ℝ)*(2*a.u.val) = 4*a.u.val by ring)

theorem Frame.num_at (s : Frame V U C0 W K a b x y) :
    numerator x y = numeratorAt a b (pair x y) := by
  rw [numerator,s.A1,s.A2]
  rfl

theorem Frame.wd_mem (s : Frame V U C0 W K a b x y) (hg : 0 < g) (he : 0 < e) :
    wd x ∈ (numeratorAt a b (pair x y)).natAbs.divisors := by
  rw [← s.num_at,Nat.mem_divisors]
  refine ⟨?_,(Int.natAbs_pos.mpr (s.num_ne hg he)).ne'⟩
  rw [← det_h x y hg he s.hs s.hsign,Int.natAbs_mul,Int.natAbs_natCast]
  exact dvd_mul_right _ _

theorem Frame.recover (s : Frame V U C0 W K a b x y)
    (s' : Frame V U C0 W K a b l r') (hg : 0 < g) (he : 0 < e)
    (hp : pair x y = pair l r') (hw : wd x = wd l)
    (hz : (z x y).natAbs = (z l r').natAbs) (hl : lift x y = lift l r') :
    (x,y) = (l,r') := by
  have hs : x.s.val = l.s.val := by
    apply Nat.eq_of_mul_eq_mul_right hg
    have hh := congrArg (fun n => n*e) hw
    unfold wd at hh
    rwa [Nat.div_mul_cancel x.edvd,Nat.div_mul_cancel l.edvd] at hh
  have hs' : y.s.val = r'.s.val :=
    (congrArg Prod.fst s.hs).symm.trans (hs.trans (congrArg Prod.fst s'.hs))
  have hz' := s.z_eq s' hz
  have hv : (A b a:ℤ)*x.v.val - (A a b:ℤ)*y.v.val =
      (A b a:ℤ)*l.v.val - (A a b:ℤ)*r'.v.val := by
    have h := PreHit.det_z x y hg he s.hs
    rw [hs,hz',PreHit.det_z l r' hg he s'.hs,PreHit.num,PreHit.num,s.A1,s.A2,s'.A1,s'.A2] at h
    exact h.symm
  rw [lift,lift,s.A1,s'.A1,s.hγ,s'.hγ,Prod.mk.injEq] at hl
  have hq : x.v.val / A a b = l.v.val / A a b := by
    rw [← Nat.div_add_mod (x.v.val/A a b) (gamma a b),hl.1,hl.2,Nat.div_add_mod]
  obtain ⟨h1,h2⟩ := PreHit.line_param (A_pos a b) (PreHit.A_cop a b) hv
  rw [hq,Nat.mod_add_div] at h1
  rw [hq,sub_add_cancel] at h2
  rw [pair,pair,Prod.mk.injEq] at hp
  apply Prod.ext
  · exact PreHit.sample_ext (Subtype.ext hs) (Subtype.ext (s.left.trans s'.left.symm))
      (Subtype.ext h1) (by rw [s.c_left,s'.c_left,hp.1])
  · exact PreHit.sample_ext (Subtype.ext hs') (Subtype.ext (s.right.trans s'.right.symm))
      (Subtype.ext (Int.ofNat_inj.mp h2)) (by rw [s.c_right,s'.c_right,hp.2])

theorem Frame.recover_direct (s : Frame V U C0 W K a b x y)
    (s' : Frame V U C0 W K a b l r') (hg : 0 < g) (he : 0 < e)
    (hd : denom x y = denom l r') (hn : (direct x y).natAbs = (direct l r').natAbs)
    (hα : ac x y = ac l r') (hz : (z x y).natAbs = (z l r').natAbs)
    (hl : lift x y = lift l r') :
    (x,y) = (l,r') := by
  have hβ : ac y x = ac r' l := by
    rw [denom,denom,hα] at hd
    exact Nat.eq_of_mul_eq_mul_left (ac_pos l r') hd
  have hp : pair x y = pair l r' := by
    rw [pair,pair,← r_ac x y,← r_ac y x,← r_ac l r',← r_ac r' l,s.r1,s.r2,s'.r1,s'.r2,hα,hβ]
  have hdir : direct x y = direct l r' := by
    have hs := s.dsign.trans s'.dsign.symm
    omega
  rw [direct,direct,s.z_eq s' hz] at hdir
  have hhr := mul_right_cancel₀ s'.zne hdir
  have hh : h x y = h l r' := by
    rw [← r0_hr x y hg he s.hs s.hsign,← r0_hr l r' hg he s'.hs s'.hsign,s.hr,s'.hr,hhr]
  have hw : ((wd x:ℕ):ℤ) * h x y = ((wd l:ℕ):ℤ) * h x y := by
    rw [wd,wd,det_h x y hg he s.hs s.hsign,hh,det_h l r' hg he s'.hs s'.hsign,
      s.num_at,s'.num_at,hp]
  exact s.recover s' hg he hp (Int.ofNat_inj.mp (mul_right_cancel₀ s.hne hw)) hz hl

end PrimeGap37.PreRegular
end

