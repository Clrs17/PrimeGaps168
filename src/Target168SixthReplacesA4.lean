import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! The actual exponents of Song--Yue 80_proof, moving rows, lines
1649–1685, 2607–2639 and 2869–2888, used for the S and A boxes in
research/dhl38/target168_sixth_replaces_a4.md. The analytic estimates
themselves are cited there. All variables are log_x exponents. -/

namespace PrimeGap37.SixthRows

theorem short_factor {a b c m r : ℝ}
    (h : m + a + b + c ≤ 1.000001)
    (hab : 1-r-0.000001 ≤ a+b) (hac : 1-r-0.000001 ≤ a+c)
    (hbc : 1-r-0.000001 ≤ b+c) (hr : r ≤ 0.41651) :
    m ≤ 0.1248 := by linarith

theorem lower_order_width {a w d : ℝ}
    (ha : a ≤ 0.4165) (hw : 0 ≤ w)
    (h : 15*d ≤ 1-54*w-5*(0.5-a) ∨ 16*d ≤ 1-56*w-4*(0.5-a)) :
    28*((0.5+2*w)-0.5) + 16*d ≤ 0.666 := by
  rcases h with h | h <;> linarith

theorem triple_width {a w d : ℝ} (ha : a ≤ 0.4165)
    (h : 16*d ≤ 5*a-1.5-40*w) :
    20*((0.5+2*w)-0.5) + 16*d ≤ 0.5825 := by linarith

def ZeroFreq (z m s t : ℝ) : Prop :=
  t = (m+3*z+s)/2-1 ∨ t = m+3*z/2-1

def Lower (m u v h k D : ℝ) : Prop :=
  D = 2*m-k-2*h ∨ D = 2*m-v-2*h ∨ D = 2*m-k-h ∨
  D = m+v/2-k ∨ D = m+(k+u-v)/2 ∨
  D = (2*m-u/2)+v/2-k ∨ D = (2*m-u/2)+(k+u-v)/2

def Triple (m u v h k d D : ℝ) : Prop :=
  D = 2*m-k-2*h ∨ D = 2*m-v-2*h ∨ D = m-k-h ∨
  D = 2*m-k-h+(k-u)/2 ∨
  D = m+(v-2*k)/3 ∨ D = m+(k+u-v)/3 ∨
  D = (2*m+(-u+d-6*m/7)/3)+(v-2*k)/3 ∨
  D = (2*m+(-u+d-6*m/7)/3)+(k+u-v)/3

theorem lower_zero {z m d t : ℝ} (hc : 28*(z-0.5)+16*d ≤ 0.666)
    (hm : m ≤ 0.1248) (hd : 0 ≤ d) (ht : ZeroFreq z m 0.2633 t) :
    t ≤ -2423 / 336000 := by
  rcases ht with h | h <;> linarith

theorem triple_zero {z m d t : ℝ} (hc : 20*(z-0.5)+16*d ≤ 0.5825)
    (hm : m ≤ 0.1248) (hd : 0 ≤ d) (ht : ZeroFreq z m 0.2636 t) :
    t ≤ -379 / 160000 := by
  rcases ht with h | h <;> linarith

theorem triple_aux {z m : ℝ} (hz : 0.49998 ≤ z) (hm : m ≤ 0.1248) :
    6*m/7 < z-0.2636 := by linarith

set_option maxHeartbeats 2200000 in
theorem lower_nonzero {z m d v b D : ℝ}
    (hc : 28*(z-0.5)+16*d ≤ 0.666)
    (hm : m ≤ 0.1248) (hd : 0 ≤ d) (hl : 0.2633-d ≤ v) (hu : v ≤ 0.2633)
    (hb : b = 0 ∨ b = 2*m-v)
    (hD : Lower m (z-v) v (z-v-v) (1+(z-v)-2*z-m) D) :
    z-0.5-v/4+(2*m+b+D)/12 ≤ -2423 / 336000 := by
  rcases hD with h | h | h | h | h | h | h <;>
    rcases hb with he | he <;> linarith

set_option maxHeartbeats 2200000 in
theorem triple_nonzero {z m d v b D : ℝ}
    (hc : 20*(z-0.5)+16*d ≤ 0.5825)
    (hm : m ≤ 0.1248) (hd : 0 ≤ d) (hl : 0.2636-d ≤ v) (hu : v ≤ 0.2636)
    (hb : b = 0 ∨ b = 2*m-v)
    (hD : Triple m (z-v) v (z-v-v) (1+(z-v)-2*z-m) d D) :
    z-0.5-v/4+(2*m+b+D)/12 ≤ -379 / 160000 := by
  rcases hD with h | h | h | h | h | h | h | h <;>
    rcases hb with he | he <;> linarith

#print axioms short_factor
#print axioms lower_order_width
#print axioms triple_width
#print axioms lower_zero
#print axioms triple_zero
#print axioms triple_aux
#print axioms lower_nonzero
#print axioms triple_nonzero
end PrimeGap37.SixthRows
