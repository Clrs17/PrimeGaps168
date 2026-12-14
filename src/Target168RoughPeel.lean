import Target168RoughContinuous

/-! The actual e, g, b, P and frequency shells of the six-trace bound.
    See target168_rough_continuous.md §2 and Song--Yue 80:1655--1685.
    Every argument except j and r is a log_x exponent. -/
namespace PrimeGap37.RoughPeel
open SixthRows SwitchSixthAudit RoughContinuous
noncomputable section

inductive Row where
 | hit1 | hit2 | flat1 | flat2 | short1 | short2 | selected1 | selected2

/-- D' before the outer twelfth root. c is log_x C, so c-E is log_x C₀.
    d is the cost of the second extraction *before* the factors bgf. -/
def density (m U W c E G B d : ℝ) : Row → ℝ
  | .hit1 => 2*m-(c-E)-2*(U-W)
  | .hit2 => 2*m+c-W-(c-E)-2*(U-W)
  | .flat1 => m-(c-E)-(U-W)
  | .flat2 => 2*m-(c-E)-(U-W)+((c-E)-U)/2
  | .short1 => G+m+(W-2*(c-E))/3
  | .short2 => G+m+((c-E)+E+U-W)/3
  | .selected1 => G+2*m+(B+G+d-6*m/7-U)/3+(W-2*(c-E))/3
  | .selected2 => G+2*m+(B+G+d-6*m/7-U)/3+((c-E)+E+U-W)/3

def baseD (q m v d : ℝ) := density m (q-v) v (1+(q-v)-2*q-m) 0 0 0 d

def core (j : Row) (r : Bool) (q m v d : ℝ) :=
  q-1/2-v/4+(2*m+(if r then 2*m-v else 0)+baseD q m v d j)/12

def actual (j : Row) (r : Bool) (q m v d A B P L G E Es z : ℝ) :=
  let U := q-v-B+L-G
  let W := v-L+G
  let c := 1+U-2*q-m+P-B+z
  q-1/2+A-7*B/2-P/2-(v-L)/4-5*G/4+
    min z (-2*z)/2-E/4-5*Es/12+
    (2*m+(if r then E+2*m-W else 0)+density m U W c E G B d j)/12

def paid (A B P G E Es z : ℝ) :=
  14*B/9+17*(P-A)/36+5*G/6+5*|z|/12+E/12+5*Es/12

variable {q m v d A B P L G E Es z : ℝ}

theorem bare (j : Row) :
    Triple m (q-v) v (q-v-v) (1+(q-v)-2*q-m) d (baseD q m v d j) := by
  unfold baseD
  cases j with
  | hit1 => left; rw [density]; ring
  | hit2 => right; left; rw [density]; ring
  | flat1 => right; right; left; rw [density]; ring
  | flat2 => right; right; right; left; rw [density]; ring
  | short1 => right; right; right; right; left; rw [density]; ring
  | short2 => right; right; right; right; right; left; rw [density]; ring
  | selected1 => right; right; right; right; right; right; left; rw [density]; ring
  | selected2 => right; right; right; right; right; right; right; rw [density]; ring

theorem core_power (j : Row) (r : Bool) (s : ℝ) :
    SwitchPower q m v d s (core j r q m v d) := by
  refine .inr ⟨if r then 2*m-v else 0,_,?_,bare j,rfl⟩
  cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem rad_loss (P A B : ℝ) (ha : A ≤ 3*B) (hp : A ≤ P) :
    A-P-5*B/2 ≤ -5*B/2-(P-A) ∧ 0 ≤ 3*B-A ∧ 0 ≤ P-A := by
  constructor
  · exact le_of_eq (by ring)
  constructor <;> linarith

theorem clipped {s δ v' : ℝ} (hl : s-δ-B ≤ v') (hu : v' ≤ s) (hd : 0 ≤ δ) (hb : 0 ≤ B) :
    let v0 := max v' (s-δ)
    s-δ ≤ v0 ∧ v0 ≤ s ∧ 0 ≤ v0-v' ∧ v0-v' ≤ B := by
  dsimp only
  exact ⟨le_max_right _ _,max_le hu (by linarith),sub_nonneg.mpr (le_max_left _ _),
    sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩

theorem shell (z : ℝ) :
    min z (-2*z)/2+5*|z|/12 ≤ z/12 ∧
    min z (-2*z)/2+5*|z|/12 ≤ -z/12 := by
  rcases le_total z 0 with hz | hz
  · rw [abs_of_nonpos hz,min_eq_left (by linarith : z ≤ -2*z)]
    constructor <;> linarith
  · rw [abs_of_nonneg hz,min_eq_right (by linarith : -2*z ≤ z)]
    constructor <;> linarith

set_option maxHeartbeats 9000000 in
theorem all_divisors (j : Row) (r : Bool) (ha : A ≤ 3*B) (hp : A ≤ P)
    (hl : 0 ≤ L) (hl' : L ≤ B) (hg : 0 ≤ G) (he : 0 ≤ E) :
    actual j r q m v d A B P L G E Es z + paid A B P G E Es z ≤ core j r q m v d := by
  obtain ⟨hz,hz'⟩ := shell z
  cases r <;> cases j <;>
    simp only [core,actual,paid,baseD,density,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith only [ha,hp,hl,hl',hg,he,hz,hz']

theorem all_powers (j : Row) (r : Bool) {H u s l : ℝ}
    (hw : Shape H u s) (hls : l ≤ H) (hq : q ≤ l+0.000005)
    (hm : m ≤ u+0.000001) (hv : v ≤ s+0.000001)
    (hd : s-(H-l)/3-0.000005 ≤ v) (he : Relaxed H s l m d)
    (ha : A ≤ 3*B) (hp : A ≤ P)
    (hl : 0 ≤ L) (hl' : L ≤ B) (hg : 0 ≤ G) (hE : 0 ≤ E) :
    actual j r q m v d A B P L G E Es z ≤ -0.000025 - paid A B P G E Es z :=
  le_sub_iff_add_le.mpr ((all_divisors j r ha hp hl hl' hg hE).trans
    (RoughContinuous.continuous hw hls hq hm hv hd he (core_power j r s)))

#print axioms bare
#print axioms core_power
#print axioms rad_loss
#print axioms clipped
#print axioms shell
#print axioms all_divisors
#print axioms all_powers
end
end PrimeGap37.RoughPeel
