import Mathlib
import Target168SwitchSixthAudit

/-! target168_rough_continuous.md.  A single continuous polytope for all
    active trilinear cuts of the integer trial.  The six-trace exponents
    are exactly SwitchSixthAudit.SwitchPower from Song--Yue, 80:1649--1685.
    The second width is the loss *before* the bgf removal, as in the cited
    lemma. No bound on the analytic discrepancy is postulated here. -/
namespace PrimeGap37.RoughContinuous
open SwitchSixthAudit
noncomputable section

/-- H is the level, u the cap on the short coefficient, s the first target. -/
structure Shape (H u s : ℝ) : Prop where
  height : H ≤ 0.534
  short : u ≤ 0.129485
  sl : 0.2608 ≤ s
  su : s ≤ 0.273
  splitLower : 1-4*u+5*H-0.000006 ≤ 12*s
  splitUpper : 12*s ≤ 1-4*u+5*H+0.000006
  first : 26*u+71*H ≤ 40.9977
  second : 1244*u+2933*H ≤ 1714.76
  cap : s+6*u/7+0.15 ≤ H

/-- Exact physical grid of the parent filters requiring R, including
    the base inner triangle H=2X. The rows .535,.536,.537 have R=0. -/
def table : List (ℕ × ℕ × ℕ) :=
  [(524960,100010,268730),
   (526000,107000,266833),
   (527000,113000,265250),
   (528000,119000,263667),
   (529000,125000,262083),
   (529680,129485,260872),
   (530000,128800,261233),
   (530350,128000,261646),
   (530700,127000,262125),
   (531000,126000,262583),
   (531500,125000,263125),
   (532000,123950,263683),
   (532500,122700,264308),
   (533000,121100,265050),
   (534000,118400,266367)]

def rowOK (r : ℕ × ℕ × ℕ) : Prop :=
  Shape (r.1/(1000000:ℝ)) (r.2.1/(1000000:ℝ)) (r.2.2/(1000000:ℝ))

set_option maxHeartbeats 4000000 in
theorem table_valid : ∀ r ∈ table, rowOK r := by
  intro r hr
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> norm_num

/-- E and E₂ in §§4--5 of target168_gateaudit.md.  The extra branch
    is charged only at Y < 0.366-s. -/
def Width (H u s l m e : ℝ) : Prop :=
  e ≤ max ((H-l)/2+0.000004) (s+6*u/7+0.15-l+0.000004) ∨
    (e ≤ 0.45750+min (6*u/7) (0.366-s)-l+0.000004 ∧ 6*m/7 ≤ 0.366-s)

def Relaxed (H s l m e : ℝ) : Prop :=
  e ≤ H-l+0.000005 ∨ (e ≤ 0.823505-s-l ∧ 6*m/7 ≤ 0.366001-s)

variable {H u s l q m v e P : ℝ}

theorem actual_width (hw : Shape H u s) (hl : l ≤ H)
    (he : Width H u s l m e) : Relaxed H s l m e := by
  rcases he with he | ⟨he,hg⟩
  · left
    apply he.trans
    exact max_le (by linarith) (by linarith [hw.cap])
  · right
    exact ⟨by linarith [min_le_right (6*u/7) (0.366-s)],by linarith⟩

theorem available (hw : Shape H u s) (hq : 0.499986 ≤ q) (hm : m ≤ u+0.000001) :
    6*m/7 < q-s := by linarith [hw.short,hw.su]

/- Lines 1 and 5 of the eight D-columns are controlled by 'first'.
    The selected-divisor column with b=0 uses 'second'. The remaining
    cases include the nonzero b and the reserved-marker branch. -/
set_option maxHeartbeats 8000000 in
theorem continuous (hw : Shape H u s) (hl : l ≤ H) (hq : q ≤ l+0.000005)
    (hm : m ≤ u+0.000001) (hv : v ≤ s+0.000001)
    (hd : s-(H-l)/3-0.000005 ≤ v) (he : Relaxed H s l m e)
    (h : SwitchPower q m v e s P) :
    P ≤ -0.000025 := by
  rcases hw with ⟨h1,h3,h13,h14,h16,h15,h17,h18,ht⟩
  rcases h with h | ⟨b,D,hb,hD,rfl⟩
  · rcases h with h | h
    · linarith only [h,h1,hm,hl,hq,h15,h17]
    · linarith only [h,h3,hm,hl,hq,h18]
  · rcases hb with rfl | rfl
    · rcases hD with h | h | h | h | h | h | h | h
      · linarith only [h,hm,hl,hq,hv,h15,h17]
      · linarith only [h,hm,hl,hq,h17,h18]
      · linarith only [h,h1,hm,hl,hq,h17]
      · linarith only [h,hm,hl,hq,h17,h18]
      · linarith only [h,hm,hl,hq,hd,h16,h17]
      · linarith only [h,hm,hl,hq,hd,h16,h17,h18]
      · rcases he with ha | ⟨ha,hb⟩
        · linarith only [h,hm,hl,hq,hd,h16,h18,ha]
        · linarith only [h,h1,hl,hq,hd,h16,h17,ha,hb]
      · rcases he with ha | ⟨ha,hb⟩
        · linarith only [h,h3,hm,hl,hq,hd,h16,h18,ha]
        · linarith only [h,h1,hl,hq,hd,h16,h17,ha,hb]
    · rcases hD with h | h | h | h | h | h | h | h
      · linarith only [h,h3,hm,hl,hq,hv,h15,h18]
      · linarith only [h,h3,hm,hl,hq,hd,h16,h18]
      · linarith only [h,h3,hm,hl,hq,hd,h16,h18]
      · linarith only [h,h3,hm,hl,hq,hd,h16,h18]
      · linarith only [h,h3,hm,hl,hq,hd,h16,h18]
      · linarith only [h,h3,hm,hl,hq,hd,h16,h18]
      · rcases he with ha | ⟨ha,hb⟩
        · linarith only [h,h3,hm,hl,hq,hd,h16,h18,ha]
        · linarith only [h,h3,hl,hq,hd,h16,h18,ha,hb]
      · rcases he with ha | ⟨ha,hb⟩
        · linarith only [h,h3,hm,hl,hq,hd,h16,h18,ha]
        · linarith only [h,h3,hl,hq,hd,h16,h18,ha,hb]

theorem actual_power (hw : Shape H u s) (hl : l ≤ H) (hq : q ≤ l+0.000004)
    (hm : m ≤ u+0.000001) (hv : v ≤ s)
    (hd : s-(H-l)/3-0.000004 ≤ v) (he : Width H u s l m e)
    (h : SwitchPower q m v e s P) :
    P ≤ -0.000025 :=
  continuous hw hl (by linarith only [hq]) hm (by linarith only [hv])
    (by linarith only [hd]) (actual_width hw hl he) h

#print axioms table_valid
#print axioms actual_width
#print axioms available
#print axioms continuous
#print axioms actual_power
end
end PrimeGap37.RoughContinuous
