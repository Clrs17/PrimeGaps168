import Target168PreRowsDirectBase
/-! 168 direct, first-hit and signed backfill. The tolerance on the
first axis is retained on both short and long scales. -/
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

structure Cell where
  R : ℕ
  b : ℕ
  c : ℕ
  n : ℕ
  m : ℕ
  t : ℕ
  f : ℕ → ℝ
  g : ℕ → ℝ

structure Live (T : Test) (e k : ℕ) (o : Bool) (x : ℕ) (w : Cell) : Prop where
  lo : 12 ≤ w.R
  hi : w.R ≤ resolution e x
  first : w.n ∈ slab w.R x w.b
  second : w.m ∈ slab w.R x w.c
  lower : x ≤ w.n*w.m
  upper : w.n*w.m ≤ 2*x
  small : (x:ℝ)^(height T-0.000001) ≤ w.n
  large : (w.n:ℝ) ≤ (x:ℝ)^(1-height T+0.000001)
  axis : (x:ℝ)^(0.05:ℝ) ≤ center w.R w.t
  f_bound : bounded x k w.f
  g_bound : bounded x k w.g
  orientation : if o then w.m ≤ w.n else w.n < w.m

def big (_ : ℕ) (w : Cell) := long w.n w.m
def small (x : ℕ) (w : Cell) := short x w.n w.m
def firstScale (o : Bool) := if o then big else small
def secondScale (o : Bool) := if o then small else big
def primary (x : ℕ) (w : Cell) := side w.f w.R x w.b
def sampled (x : ℕ) (w : Cell) := side (conv w.g (sample w.R w.t)) w.R x w.c
def lhs (o : Bool) := if o then primary else sampled
def rhs (o : Bool) := if o then sampled else primary
def value (x : ℕ) (w : Cell) :=
  box w.R x w.f (conv w.g (sample w.R w.t)) (w.b,w.c)

variable {w : Cell} {o : Bool}

theorem scales (hl : Legal T j l) (hx : 1 < x) (h : Live T e k o x w) :
    (x:ℝ)/4 ≤ big x w*small x w ∧ big x w*small x w ≤ 4*x ∧
    (x:ℝ)^(height T-0.000001) ≤ big x w ∧ (x:ℝ)^(height T-0.000001) ≤ small x w ∧
    small x w ≤ (x:ℝ)^(1/2:ℝ) ∧
    firstScale o x w ≤ w.n ∧ (w.n:ℝ) ≤ 2*firstScale o x w ∧
    secondScale o x w ≤ w.m ∧ (w.m:ℝ) ≤ 2*secondScale o x w := by
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hlow : (x:ℝ) ≤ (w.n:ℝ)*w.m := by exact_mod_cast h.lower
  have hhi : (w.n:ℝ)*w.m ≤ 2*x := by exact_mod_cast h.upper
  have hm : (x:ℝ)^(height T-0.000001) ≤ w.m := by
    by_contra! hlt
    have ht := (mul_le_mul_of_nonneg_right h.large (Nat.cast_nonneg (α:=ℝ) w.m)).trans_lt
      (mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hx0 _))
    rw [←Real.rpow_add hx0,show 1-height T+0.000001+(height T-0.000001)=1 by ring,
      Real.rpow_one] at ht
    exact ht.not_ge hlow
  let z := min (w.n:ℝ) w.m
  have hp : big x w * z = (w.n:ℝ)*w.m := by
    unfold big long z
    rcases le_total (w.n:ℝ) w.m with h|h
    · rw [max_eq_right h,min_eq_left h,mul_comm]
    rw [max_eq_left h,min_eq_right h]
  have hn := h.small
  have hb := hn.trans (show (w.n:ℝ) ≤ big x w from le_max_left _ _)
  have h0 := (Real.rpow_pos_of_pos hx0 _).trans_le hb
  have hz0 : 0 ≤ z := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hz : z ≤ 2*small x w := by
    change z ≤ 2*min z (Real.sqrt x)
    rcases min_choice z (Real.sqrt x) with u|u
    · rw [u]; linarith
    rw [u]
    have hg : z ≤ big x w := (min_le_left _ _).trans (le_max_left _ _)
    have hs := (mul_le_mul_of_nonneg_right hg hz0).trans (hp.le.trans hhi)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) x),Real.sqrt_nonneg (x:ℝ)]
  have hz' : small x w ≤ z := min_le_left _ _
  have hp' := mul_le_mul_of_nonneg_left hz h0.le
  have hp'' := mul_le_mul_of_nonneg_left hz' h0.le
  refine ⟨by linarith,by linarith,hb,le_min (le_min hn hm) ?_,?_,?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [(height_range hl).2])
  · rw [←Real.sqrt_eq_rpow]
    exact min_le_right _ _
  unfold z at hz hz'
  cases o
  · have hnm : (w.n:ℝ) ≤ w.m := by exact_mod_cast (show w.n < w.m from h.orientation).le
    simp only [firstScale,secondScale,Bool.false_eq_true,↓reduceIte,big,long,max_eq_right hnm]
    rw [min_eq_left hnm] at hz hz'
    exact ⟨hz',hz,le_rfl,by linarith [Nat.cast_nonneg (α:=ℝ) w.m]⟩
  have hmn : (w.m:ℝ) ≤ w.n := by exact_mod_cast (show w.m ≤ w.n from h.orientation)
  simp only [firstScale,secondScale,↓reduceIte,big,long,max_eq_left hmn]
  rw [min_eq_right hmn] at hz hz'
  exact ⟨le_rfl,by linarith [Nat.cast_nonneg (α:=ℝ) w.n],hz',hz⟩

theorem as_conv (h : Live T e k o x w) (d : ℕ) :
    finiteConvolution (lhs o x w) (rhs o x w) d =
      if d ∈ Icc 1 (3*x) then (value x w d:ℂ) else 0 := by
  have hc := window h.lo h.first h.second h.upper w.f (conv w.g (sample w.R w.t)) d
  cases o
  · rw [convolve_comm]; exact hc
  exact hc

#print axioms scales
#print axioms as_conv
end PrimeGap37.PreDirect
end
