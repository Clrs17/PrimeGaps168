import Target168PreSTagPrice
import Target168PreSSmoothB
import Target168PreUXMiddleKeys
import Target168PreUXMiddleGuard

/-! Ordered middle words of rough_inverse §§3–6. Orient the actual
witness so the second side supplies SW and is the shorter one. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreMid
open PeriodFront.Outer
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
variable {j l x R : ℕ} {i : Owner} {T : Test}

structure Cell where
  R : ℕ
  key : MiddleKey
  y : ℕ
  z : ℕ

def live (T : Test) (i : Owner) (x : ℕ) (w : Cell) : Prop :=
  4 ≤ w.R ∧ w.y ∈ slab w.R x w.key.1.2 ∧ w.z ∈ slab w.R x w.key.2.2 ∧
  w.y*w.z ∈ interval i x ∧ target T x ≤ w.z ∧ w.z ≤ w.y ∧ w.key.2.1.2 ≠ []

def big (_ : ℕ) (w : Cell) : ℝ := w.y
def small (x : ℕ) (w : Cell) : ℝ := min (w.z:ℝ) (Real.sqrt x)
def ofSlot (x R : ℕ) (s : Slot) := side (normRun x R s.1.2) R x s.2
def lhs (x : ℕ) (w : Cell) := ofSlot x w.R w.key.1
def rhs (x : ℕ) (w : Cell) := ofSlot x w.R w.key.2

variable {w : Cell}

theorem cell_size (hl : Legal T j l) (hx : 168 ≤ x) (h : live T i x w) :
    (x:ℝ)/4 ≤ big x w*small x w ∧ big x w*small x w ≤ 4*x ∧
    target T x ≤ big x w ∧ target T x ≤ small x w ∧ small x w ≤ (x:ℝ)^(1/2:ℝ) ∧
    small x w ≤ w.z ∧ (w.z:ℝ) ≤ 2*small x w := by
  obtain ⟨_,_,_,hm,hz,hy,_⟩ := h
  obtain ⟨h1,h2⟩ := window_bounds hm hx
  have hlow : (x:ℝ) ≤ (w.y:ℝ)*w.z := by exact_mod_cast h1
  have hhi : (w.y:ℝ)*w.z ≤ 2*x := by exact_mod_cast h2
  have hyz : (w.z:ℝ) ≤ w.y := by exact_mod_cast hy
  have hsl : (w.z:ℝ) ≤ 2*small x w := by
    unfold small
    rcases min_choice (w.z:ℝ) (Real.sqrt x) with H|H
    · rw [H]; linarith [Nat.cast_nonneg (α:=ℝ) w.z]
    rw [H]
    have hs := (mul_le_mul_of_nonneg_right hyz (Nat.cast_nonneg _)).trans hhi
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) x),Real.sqrt_nonneg (x:ℝ)]
  have hsmin : small x w ≤ w.z := min_le_left _ _
  have hmul := mul_le_mul_of_nonneg_left hsl (Nat.cast_nonneg (α:=ℝ) w.y)
  have hmul' := mul_le_mul_of_nonneg_left hsmin (Nat.cast_nonneg (α:=ℝ) w.y)
  unfold big
  refine ⟨by linarith,by linarith,hz.trans hyz,le_min hz ?_,?_,hsmin,hsl⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega))
      (by linarith [(height_range hl).2])
  rw [←Real.sqrt_eq_rpow]
  exact min_le_right _ _

theorem uniform (hl : Legal T j l) (i : Owner) :
    Uniform (live T i) big small lhs rhs (1/2) 4 1 3 1 := by
  have hd : ∀ᶠ x : ℕ in atTop, ∀ w, live T i x w →
    valid x (big x w) (small x w) (1/2) 4 1 3 (lhs x w) (rhs x w) := by
    filter_upwards [eventually_ge_atTop 168,(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)] with x hx hlog
    intro w hw
    obtain ⟨h1,h2,h3,h4,_,hz,hz'⟩ := cell_size hl hx hw
    have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    have hsmall := Real.rpow_le_rpow_of_exponent_le hx1
      (show (0.3:ℝ) ≤ height T by linarith [(height_range hl).1])
    have hnorm (l : List ℕ) (n : ℕ) (hn : 0 < n) :
        |normRun x w.R l n| ≤ PreX.divisorWeight 3 (Real.log x) n :=
      (norm_run _ _ _ _).trans (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (PreX.tau_one hn)) (one_le_pow₀ hlog))
    refine ⟨h1,h2,hsmall.trans h3,hsmall.trans h4,?_,?_⟩
    · exact slab_support hw.1 hw.2.1 (Y:=(w.y:ℝ)) le_rfl
        (by linarith [Nat.cast_nonneg (α:=ℝ) w.y]) (hnorm _)
    exact slab_support hw.1 hw.2.2.1 hz hz' (hnorm _)
  refine ⟨by norm_num,by norm_num,by norm_num,hd,?_⟩
  intro A hA
  obtain ⟨K,hK,hs⟩ := middle_sw A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [hd,hs,eventually_ge_atTop 168] with x hdata hsw hx
  intro w hw
  obtain ⟨_,_,_,hn,_,hf⟩ := hdata w hw
  obtain ⟨_,_,_,_,hu,_,hz⟩ := cell_size hl hx hw
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  refine hsw _ ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1:ℝ)/8 ≤ 0.3)).trans hn)
    (hu.trans ?_) w.R w.key.2.2 w.key.2.1.2 hw.2.2.2.2.2.2 hf
    (fun _ h => slab_ub hw.1 hw.2.2.1 hz h)
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)

theorem b1_size (hl : Legal T j l) (i : Owner) :
    BOneSize (live T i) small (ExtT.b1Sigma0 (RoughSchedule.read (actualRow T).2.1)) := by
  filter_upwards [eventually_ge_atTop 168] with x hx
  intro w hw
  have h := (cell_size hl hx hw).2.2.2
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hx1 (size_slack T)).trans h.1,h.2.1⟩

#print axioms cell_size
#print axioms uniform
#print axioms b1_size
end PrimeGap37.PreMid
end
