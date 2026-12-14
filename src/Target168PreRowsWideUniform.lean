import Target168PreRowsWideSW
/-! Bilinear input for an entire pair of smooth cells, not only
products incident to the original interval. One axis remains
visible in the second leg for the uniform coprime SW bound. -/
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
open PreThree (ShortTag liveLabel shortN fibreWeight signedCube clipped clip_mem clip_conv)
open ExtU
variable {u v w : ℕ} {D : Finset ShortTag} {N : ℝ}

structure Wide where
  R : ℕ
  t : ℕ
  f : ℕ → ℝ
  g : ℕ → ℝ
  M : ℝ
  N : ℝ

def Wide.first (_ : ℕ) (s : Wide) := s.M
def Wide.second (_ : ℕ) (s : Wide) := s.N
def Wide.big (o : Bool) := if o then Wide.first else Wide.second
def Wide.small (o : Bool) := if o then Wide.second else Wide.first
def Wide.right (s : Wide) := conv s.g (sample s.R s.t)
def Wide.α (x : ℕ) (s : Wide) := clipped x s.f
def Wide.β (x : ℕ) (s : Wide) := clipped x s.right
def Wide.lhs (o : Bool) := if o then Wide.α else Wide.β
def Wide.rhs (o : Bool) := if o then Wide.β else Wide.α
def Wide.value (s : Wide) := conv s.f s.right

structure Wide.Active (T : Test) (e k : ℕ) (o : Bool) (x : ℕ) (s : Wide) : Prop where
  res : 4 ≤ s.R
  cap : (s.R:ℝ) ≤ Real.log x^e
  axis : (x:ℝ)^(0.05:ℝ) ≤ center s.R s.t
  prod : s.M*s.N = x
  first_lo : (x:ℝ)^(height T - 0.000001) ≤ s.M
  second_lo : (x:ℝ)^(height T - 0.000001) ≤ s.N
  first_weight : bounded x (k+1) s.f
  second_weight : bounded x k s.g
  first_range : ∀ d, 0 < d → s.f d ≠ 0 → s.M ≤ 64*d ∧ (d:ℝ) ≤ 64*s.M
  second_range : ∀ d, 0 < d → s.right d ≠ 0 → s.N ≤ 64*d ∧ (d:ℝ) ≤ 64*s.N
  product_upper : ∀ d, 0 < d → s.f d ≠ 0 → ∀ n, 0 < n → s.right n ≠ 0 → d*n ≤ 3*x
  small_hi : Wide.small o x s ≤ (x:ℝ)^(1/2:ℝ)

theorem clip_support (hf : bounded x k f)
    (hs : ∀ d, 0 < d → f d ≠ 0 → N ≤ 64*d ∧ (d:ℝ) ≤ 64*N) :
    supported x N (1/64) 64 1 k (clipped x f) := by
  intro d hd
  obtain ⟨hi,hg⟩ := clip_mem hd
  have hp := (mem_Icc.mp hi).1
  obtain ⟨h₁,h₂⟩ := hs d hp hg
  refine ⟨by linarith,h₂,?_⟩
  simp only [clipped,Finsupp.onFinset_apply,hi,ite_true,Complex.norm_real,Real.norm_eq_abs,one_mul]
  exact hf d hp

theorem wide_uniform (hl : Legal T j l) (e k : ℕ) (o : Bool) :
    Uniform (Wide.Active T e k o) Wide.first Wide.second Wide.α Wide.β
      (1/64) 64 1 (k+1) 1 := by
  have hd : ∀ᶠ x : ℕ in atTop, ∀ s, Wide.Active T e k o x s →
      valid x s.M s.N (1/64) 64 1 (k+1) (Wide.α x s) (Wide.β x s) := by
    filter_upwards [eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)] with x hx hlog
    intro s h
    have hR := h.res
    have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx.le
    have hlow := Real.rpow_le_rpow_of_exponent_le hx1
      (show (0.3:ℝ) ≤ height T-0.000001 by linarith [(height_range hl).1])
    refine ⟨by rw [h.prod]; linarith,by rw [h.prod]; linarith,hlow.trans h.first_lo,
      hlow.trans h.second_lo,clip_support h.first_weight h.first_range,?_⟩
    exact clip_support (bounded.axis hlog (by omega : 1 ≤ s.R) h.second_weight s.t) h.second_range
  refine ⟨by norm_num,by norm_num,by norm_num,hd,?_⟩
  intro A _
  refine ⟨32,by norm_num,?_⟩
  filter_upwards [wide_sw e k A,hd,((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 0.3)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 32)] with x hsw hd' hx
  intro s hs
  obtain ⟨_,_,hm,hn,_⟩ := hd' s hs
  have hn' := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hn
  refine hsw s.R s.t s.g s.N hs.res hs.cap hn' hs.axis hs.second_weight ?_
  intro d hd hf
  have hb := (hs.second_range d hd hf).2
  refine ⟨?_,hb⟩
  have h32 : 32 ≤ s.M := le_trans (show (32:ℝ) ≤ (x:ℝ)^(0.3:ℝ) from hx) hm
  have hu : (d:ℝ) ≤ 2*x := by linarith [mul_le_mul_of_nonneg_right h32 hn',hs.prod]
  exact_mod_cast hu

theorem wide_oriented (hl : Legal T j l) (e k : ℕ) (o : Bool) :
    EitherSide (Wide.Active T e k o) (Wide.big o) (Wide.small o) (Wide.lhs o) (Wide.rhs o)
      (1/64) 64 1 (k+1) 1 ∧
    EitherEighth (Wide.Active T e k o) (Wide.big o) (Wide.small o) (Wide.lhs o) (Wide.rhs o)
      (1/64) 64 1 (k+1) 1 := by
  have h := wide_uniform hl e k o
  cases o
  · exact ⟨Or.inr h,Or.inr (PreTag.weaken h)⟩
  exact ⟨Or.inl h,Or.inl (PreTag.weaken h)⟩

theorem Wide.short_lo {o : Bool} {s : Wide} (h : Wide.Active T e k o x s) :
    (x:ℝ)^(height T-0.000001) ≤ Wide.small o x s := by
  cases o
  · exact h.first_lo
  exact h.second_lo

theorem wide_b1 (T : Test) (e k : ℕ) (o : Bool) :
    BOneSize (Wide.Active T e k o) (Wide.small o)
      (ExtT.b1Sigma0 (RoughSchedule.read (actualRow T).2.1)) := by
  filter_upwards [eventually_ge_atTop 1] with x hx
  intro s h
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hs : 1/2 - ExtT.b1Sigma0 (RoughSchedule.read (actualRow T).2.1) ≤ height T - 0.000001 := by
    rw [height_row,ExtT.b1Sigma0,ExtT.micro]
    linarith
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hx1 hs).trans (Wide.short_lo h),h.small_hi⟩

theorem Wide.eq_conv {o : Bool} {s : Wide} (h : Wide.Active T e k o x s) (d : ℕ) :
    finiteConvolution (Wide.lhs o x s) (Wide.rhs o x s) d =
      if d ∈ Icc 1 (3*x) then (s.value d:ℂ) else 0 := by
  have hc := clip_conv s.f s.right h.product_upper d
  cases o
  · rw [convolve_comm]; exact hc
  exact hc

#print axioms clip_support
#print axioms wide_uniform
#print axioms wide_oriented
#print axioms Wide.short_lo
#print axioms wide_b1
#print axioms Wide.eq_conv
end PrimeGap37.PreDirect
end
