import Target168GateAuditLow
section


/-! target168_gateaudit_price.md §10. Increasing individual reciprocal
vertex weights is safe even with signed affine heights. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

theorem height_mono {u w : cube (n+1)} (h : ∀ i, u i ≤ w i)
    {y : cube n} (hy : y ∈ standard n) : height u y ≤ height w y :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (mem_standard.mp hy i)

theorem cubic_mono (h : cube (n+1)) {u w : cube (n+1)} (hw : ∀ i, u i ≤ w i) :
    cubicCost h u ≤ cubicCost h w := by
  apply le_of_mul_le_mul_left _ (normVol_pos n)
  rw [←cubic_moment h u,←cubic_moment h w]
  refine integral_mono_ae
    (standard_int ((height_cont u).mul ((height_cont h).pow 2)))
    (standard_int ((height_cont w).mul ((height_cont h).pow 2))) ?_
  filter_upwards [ae_restrict_mem (measurableSet_simplex n)] with y hy
  exact mul_le_mul_of_nonneg_right (height_mono hw hy) (sq_nonneg _)

theorem cost_chord (h : cube (n+1)) {z : vertices n} {u w : cube (n+1)}
    (hp : ∀ i j, 0 < z i j) (hu : legalChord z u) (hw : ∀ i, u i ≤ w i) :
    Chopped z h (cubicCost h w) := Chopped.vertex hp hu (cubic_mono h hw)

abbrev digs (n : ℕ) := Fin n → ℤ
def scaleVec (d : ℤ) (Z : digs n) : cube n := fun j => (Z j:ℝ)/d
def scaleBase (d : ℤ) := 26*d
def vNumer (d : ℤ) (Z : digs n) := scaleBase d - ∑ j, max (scaleBase d - 125 * Z j) 0

theorem rounded_ratio {p d : ℤ} (hd : 0 < d) :
    (p:ℝ)/d ≤ ((p / d + 1 : ℤ):ℝ) := by
  have h := Int.emod_add_mul_ediv p d
  have hm := Int.emod_lt_of_pos p hd
  apply (div_le_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))).mpr
  exact_mod_cast (show p ≤ (p / d + 1) * d by linarith)

theorem rounded_max {d : ℤ} (hd : 0 < d) (z : ℤ) :
    max (1 - ((z:ℝ)/d)/0.208) 0 =
    ((max (scaleBase d - 125*z) 0:ℤ):ℝ)/scaleBase d := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hb : 0 < (scaleBase d:ℝ) := by unfold scaleBase; positivity
  have he : (1 - ((z:ℝ)/d)/0.208) * scaleBase d = ((scaleBase d - 125*z:ℤ):ℝ) := by
    unfold scaleBase
    push_cast
    field_simp
    ring
  rw [eq_div_iff hb.ne',max_mul_of_nonneg _ _ hb.le,zero_mul,he]
  exact_mod_cast (rfl : max (scaleBase d - 125*z) 0 = max (scaleBase d - 125*z) 0)

theorem vNumer_eq {d : ℤ} (hd : 0 < d) (Z : digs n) :
    vbar (scaleVec d Z) = (vNumer d Z:ℝ)/scaleBase d := by
  have hb : (scaleBase d:ℝ) ≠ 0 := by unfold scaleBase; positivity
  simp only [vbar,scaleVec,rounded_max hd,←sum_div,vNumer,Int.cast_sub,Int.cast_sum]
  rw [sub_div,div_self hb]

#print axioms height_mono
#print axioms cubic_mono
#print axioms cost_chord
#print axioms rounded_ratio
#print axioms rounded_max
#print axioms vNumer_eq
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §10. Homogeneous integer form of the
actual reciprocal on the low vertices. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

open GateAuditSel (q)
def recipTop (n : ℕ) (d : ℤ) := 250*d^n * (scaleBase d)^2
def recipBottom (d : ℤ) (Z : digs n) :=
  (∏ j, Z j) * (scaleBase d ^ 2 + 249 * (vNumer d Z)^2)
def roundedVertex (P d : ℤ) (Z : digs n) :=
  (P * recipTop n d) / recipBottom d Z + 1

theorem recip_pos {d : ℤ} (hd : 0 < d) {Z : digs n} (hz : ∀ j, 0 < Z j) :
    0 < recipBottom d Z := by
  have hp := Finset.prod_pos (s:=univ) (f:=Z) (fun j _ => hz j)
  unfold recipBottom scaleBase
  positivity

theorem base_lower {d : ℤ} (hd : 0 < d) {Z : digs n}
    (h : scaleBase d ≤ 2 * vNumer d Z) : 1/2 ≤ vbar (scaleVec d Z) := by
  rw [vNumer_eq hd,le_div_iff₀ (by unfold scaleBase; positivity : 0 < (scaleBase d:ℝ))]
  have he : (scaleBase d:ℝ) ≤ 2 * (vNumer d Z:ℝ) := by exact_mod_cast h
  linarith

theorem recip_exact {d : ℤ} (hd : 0 < d) {Z : digs n} (hz : ∀ j, 0 < Z j) :
    ((∏ j, scaleVec d Z j) * q (vbar (scaleVec d Z)))⁻¹ =
    (recipTop n d:ℝ) / recipBottom d Z := by
  have hb : 0 < (scaleBase d:ℝ) := by unfold scaleBase; positivity
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hj : 0 < ∏ j, (Z j:ℝ) := Finset.prod_pos (fun j _ => by exact_mod_cast hz j)
  have hk : 0 < (scaleBase d:ℝ)^2 + 249*(vNumer d Z:ℝ)^2 := by positivity
  rw [vNumer_eq hd]
  simp only [scaleVec,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    recipTop,recipBottom,Int.cast_prod,Int.cast_pow,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  have he : q ((vNumer d Z:ℝ)/scaleBase d) =
      ((scaleBase d:ℝ)^2 + 249*(vNumer d Z:ℝ)^2) / (250*(scaleBase d:ℝ)^2) := by
    unfold q
    field_simp
    ring
  rw [he]
  field_simp

theorem rounded_cost {P d : ℤ} (hp : 0 < P) (hd : 0 < d) {Z : digs n}
    (hz : ∀ j, 0 < Z j) :
    ((∏ j, scaleVec d Z j) * q (vbar (scaleVec d Z)))⁻¹ ≤
      (roundedVertex P d Z:ℝ)/P := by
  rw [recip_exact hd hz,le_div_iff₀ (by exact_mod_cast hp : 0 < (P:ℝ))]
  have h := rounded_ratio (p:=P * recipTop n d) (recip_pos hd hz)
  rw [Int.cast_mul,mul_div_assoc,mul_comm] at h
  exact h

def scaleRows (d : ℤ) (Z : Fin (n+1) → digs (n+1)) : vertices n := fun i => scaleVec d (Z i)
def roundRows (P d : ℤ) (Z : Fin (n+1) → digs (n+1)) : digs (n+1) :=
  fun i => roundedVertex P d (Z i)

theorem rounded_leaf {P d : ℤ} (hp : 0 < P) (hd : 0 < d)
    {Z : Fin (n+1) → digs (n+1)} (hz : ∀ i j, 0 < Z i j)
    (hb : ∀ i, scaleBase d ≤ 2 * vNumer d (Z i)) (h : cube (n+1)) :
    Chopped (scaleRows d Z) h (cubicCost h (scaleVec P (roundRows P d Z))) := by
  let v := fun i => vbar (scaleRows d Z i)
  apply cost_chord h (u:=chord (scaleRows d Z) v)
  · intro i j
    exact div_pos (by exact_mod_cast hz i j) (by exact_mod_cast hd)
  · exact Or.inr ⟨v,1/2,by norm_num,by norm_num,fun i => base_lower hd (hb i),
      fun _ => le_rfl,rfl⟩
  intro i
  exact rounded_cost hp hd (hz i)

#print axioms recip_pos
#print axioms base_lower
#print axioms recip_exact
#print axioms rounded_cost
#print axioms rounded_leaf
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §10. Signed integer third moment.
Only the reciprocal and height scales occur in the denominator. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

def cubicNumer (A W : digs n) : ℤ :=
  ((∑ i, A i)^2 + ∑ i, A i^2) * (∑ i, W i) +
    2 * (∑ i, A i) * (∑ i, W i*A i) + 2 * (∑ i, W i*A i^2)
def cubicDenom (n : ℕ) (P e : ℤ) : ℤ := e^2*P*(n:ℤ)*(n+1:ℤ)*(n+2:ℤ)

theorem cubicDenom_pos {P e : ℤ} (hp : 0 < P) (he : 0 < e) (n : ℕ) :
    0 < cubicDenom (n+1) P e := by
  unfold cubicDenom
  positivity

theorem cubic_int (P e : ℤ) (A W : digs (n+1)) :
    cubicCost (n:=n) (scaleVec e A) (scaleVec P W) =
      (cubicNumer A W:ℝ) / cubicDenom (n+1) P e := by
  simp only [cubicCost,scaleVec,div_pow,div_mul_div_comm,←sum_div,
    cubicNumer,cubicDenom,Int.cast_sum,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,Int.cast_ofNat,Int.cast_one,axes,Nat.cast_add,Nat.cast_one]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem integer_leaf {P d e : ℤ} (hp : 0 < P) (hd : 0 < d)
    {Z : Fin (n+1) → digs (n+1)} (hz : ∀ i j, 0 < Z i j)
    (hb : ∀ i, scaleBase d ≤ 2 * vNumer d (Z i)) (A : digs (n+1)) :
    Chopped (scaleRows d Z) (scaleVec e A)
      ((cubicNumer A (roundRows P d Z):ℝ) / cubicDenom (n+1) P e) := by
  rw [←cubic_int]
  exact rounded_leaf hp hd hz hb _

#print axioms cubicDenom_pos
#print axioms cubic_int
#print axioms integer_leaf
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §10. Integer midpoint kernel for
the exact rows, with both denominators doubled at each child. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

abbrev intRows (m : ℕ) := Fin m → digs m
def splitInt (A : digs n) (i j : Fin n) : digs n :=
  fun a => if a = i then A i + A j else 2 * A a
def splitRows (Z : intRows n) (i j : Fin n) : intRows n :=
  fun a b => splitInt (fun r => Z r b) i j a

theorem scale_split (e : ℤ) (A : digs (n+1)) (i j : Fin (n+1)) :
    scaleVec (2*e) (splitInt A i j) = withHalf (scaleVec e A) i j := by
  funext a
  by_cases h : a = i
  · simp only [scaleVec,splitInt,withHalf,ite_eq_left h,Int.cast_mul,Int.cast_add,Int.cast_ofNat]
    ring
  simp only [scaleVec,splitInt,withHalf,ite_eq_right h,Int.cast_mul,Int.cast_ofNat]
  ring

theorem rows_split (d : ℤ) (Z : intRows (n+1)) (i j : Fin (n+1)) :
    scaleRows (2*d) (splitRows Z i j) = halfRows (scaleRows d Z) i j := by
  funext a b
  rw [halfRows_at]
  exact congrFun (scale_split d (fun r => Z r b) i j) a

inductive MidPlan (n : ℕ) : ℕ → Type
  | leaf : MidPlan n 0
  | node {q : ℕ} (i j : Fin n) (l r : MidPlan n q) : MidPlan n (q+1)

def treeDenom (n depth : ℕ) (P e : ℤ) : ℤ :=
  2^depth * cubicDenom n P (2^depth*e)

theorem treeDenom_succ (n depth : ℕ) (P e : ℤ) :
    treeDenom n (depth+1) P e = 2 * treeDenom n depth P (2*e) := by
  rw [treeDenom,treeDenom,pow_succ,mul_assoc ((2:ℤ)^depth) 2 e]
  ring

def mergeCost (u v : Option ℤ) : Option ℤ :=
  match u,v with
  | some a, some b => some (a+b)
  | _,_ => none

def treeNumer (P : ℤ) {m : ℕ} :
    {depth : ℕ} → MidPlan m depth → ℤ → intRows m → digs m → Option ℤ
  | _, .leaf, d, Z, A =>
      if (∀ i j, 0 < Z i j) ∧ (∀ i, scaleBase d ≤ 2 * vNumer d (Z i))
      then some (cubicNumer A (fun i => roundedVertex P d (Z i))) else none
  | _, .node i j l r, d, Z, A =>
      if i = j then none else mergeCost
        (treeNumer P l (2*d) (splitRows Z i j) (splitInt A i j))
        (treeNumer P r (2*d) (splitRows Z j i) (splitInt A j i))

theorem mergeSome {u v : Option ℤ} {c : ℤ} (h : mergeCost u v = some c) :
    ∃ a b, u = some a ∧ v = some b ∧ a+b = c := by
  cases u <;> cases v <;> simp_all [mergeCost]

#print axioms scale_split
#print axioms rows_split
#print axioms treeDenom_succ
#print axioms mergeSome
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §10. A successful integer tree
evaluation proves the full one-sided real-price statement. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

variable {depth : ℕ} {P d e c : ℤ} {A : digs (n+1)} {Z : intRows (n+1)}

theorem tree_den_zero (n : ℕ) (P e : ℤ) : treeDenom n 0 P e = cubicDenom n P e := by
  simp [treeDenom]

theorem tree_mean (n q : ℕ) (P e u v : ℤ) :
    ((u:ℝ)/treeDenom n q P (2*e) + (v:ℝ)/treeDenom n q P (2*e))/2 =
      ((u+v:ℤ):ℝ)/treeDenom n (q+1) P e := by
  rw [treeDenom_succ,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

theorem run_tree (hp : 0 < P) (hd : 0 < d) {t : MidPlan (n+1) depth}
    (hc : treeNumer P t d Z A = some c) :
    Chopped (scaleRows d Z) (scaleVec e A) ((c:ℝ)/treeDenom (n+1) depth P e) := by
  induction t generalizing d Z A c e with
  | leaf =>
    rw [treeNumer] at hc
    split at hc
    · rename_i h
      obtain rfl := Option.some.inj hc
      rw [tree_den_zero]
      exact integer_leaf hp hd h.1 h.2 A
    contradiction
  | @node q i j l r ihl ihr =>
    rw [treeNumer] at hc
    split at hc
    · contradiction
    rename_i h
    obtain ⟨u,v,hl,hr,rfl⟩ := mergeSome hc
    have hl' := ihl (e:=2*e) (by positivity) hl
    have hr' := ihr (e:=2*e) (by positivity) hr
    rw [scale_split,rows_split] at hl' hr'
    exact Chopped.split h hl' hr' (tree_mean _ _ _ _ _ _).le

#print axioms tree_den_zero
#print axioms tree_mean
#print axioms run_tree
end
end PrimeGap37.GateAuditSpectrum

end
