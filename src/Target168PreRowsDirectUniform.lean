import Target168PreRowsDirectScale
/-! One physical sample supplies the coprime SW estimate for all
direct and backfill cells before the choice of a CRT colour. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDirect
open PeriodFront.Outer
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
open PreThree (sample center)
set_option maxHeartbeats 1200000
variable {j l x R b c n m k e t : ℕ} {T : Test} {f g : ℕ → ℝ}

theorem uniform (hl : Legal T j l) (e k : ℕ) (o : Bool) :
    Uniform (Live T e k o) (firstScale o) (secondScale o)
      primary sampled (1/2) 4 1 (k+1) 1 := by
  have hd : ∀ᶠ x : ℕ in atTop, ∀ w, Live T e k o x w →
    valid x (firstScale o x w) (secondScale o x w) (1/2) 4 1 (k+1)
      (primary x w) (sampled x w) := by
    filter_upwards [eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)] with x hx hlog
    intro w hw
    obtain ⟨h1,h2,h3,h4,_,hy,hy',hz,hz'⟩ := scales hl hx hw
    have hR := hw.lo
    have hr : 4 ≤ w.R := by omega
    have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx.le
    have hsmall := Real.rpow_le_rpow_of_exponent_le hx1
      (show (0.3:ℝ) ≤ height T-0.000001 by linarith [(height_range hl).1])
    have hm := hsmall.trans h3
    have hn := hsmall.trans h4
    have ha : firstScale o x w * secondScale o x w = big x w * small x w := by
      cases o
      · exact mul_comm _ _
      rfl
    refine ⟨h1.trans ha.ge,ha.le.trans h2,?_,?_,?_,?_⟩
    · cases o
      · exact hn
      exact hm
    · cases o
      · exact hm
      exact hn
    · exact support hr hw.first hy hy' (bounded.raise hlog hw.f_bound)
    exact support hr hw.second hz hz' (bounded.axis hlog (by omega : 1 ≤ w.R) hw.g_bound w.t)
  refine ⟨by norm_num,by norm_num,by norm_num,hd,?_⟩
  intro A _
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [PreThree.sw_axis (e+4) k A,eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12)] with x hsw hx hlog
  intro w hw
  obtain ⟨_,_,_,_,_,_,_,_,hz'⟩ := scales hl hx hw
  have hR := hw.lo
  have hr : (w.R:ℝ) ≤ Real.log x^(e+4) :=
    (Nat.cast_le (α:=ℝ)).mpr (show w.R ≤ PreUX.cap (resolution e x) x by
      unfold PreUX.cap; have := hw.hi; omega) |>.trans (resolution_size e hlog).2
  exact hsw w.R w.t w.c (secondScale o x w) w.g (by omega) hr
    (by linarith [Nat.cast_nonneg (α:=ℝ) w.m]) hw.axis hw.g_bound
    (fun _ h => slab_ub (by omega : 4 ≤ w.R) hw.second hz' h)

theorem oriented (hl : Legal T j l) (e k : ℕ) (o : Bool) :
    EitherSide (Live T e k o) big small (lhs o) (rhs o) (1/2) 4 1 (k+1) 1 ∧
    EitherEighth (Live T e k o) big small (lhs o) (rhs o) (1/2) 4 1 (k+1) 1 := by
  have h := uniform hl e k o
  cases o
  · exact ⟨Or.inr h,Or.inr (PreTag.weaken h)⟩
  exact ⟨Or.inl h,Or.inl (PreTag.weaken h)⟩

theorem b1_size (hl : Legal T j l) (e k : ℕ) (o : Bool) :
    BOneSize (Live T e k o) small (ExtT.b1Sigma0 (RoughSchedule.read (actualRow T).2.1)) := by
  filter_upwards [eventually_gt_atTop 1] with x hx
  intro w hw
  have h := (scales hl hx hw).2.2.2
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx.le
  have hs : 1/2 - ExtT.b1Sigma0 (RoughSchedule.read (actualRow T).2.1) ≤ height T - 0.000001 := by
    rw [height_row,ExtT.b1Sigma0,ExtT.micro]
    linarith
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hx1 hs).trans h.1,h.2.1⟩

#print axioms uniform
#print axioms oriented
#print axioms b1_size
end PrimeGap37.PreDirect
end
