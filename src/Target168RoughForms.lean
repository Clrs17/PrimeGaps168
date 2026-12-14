import Target168RoughPair

/-! target168_rough_threshold.md §4. Linearity is only on the observed
    label. The two physical rows, measure, shift and normalization are fixed. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.RoughChoice
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Pscale)
open RoughHilbert (pair)
open RoughPrice (boundB)
open RoughThreshold (weight width active)
open GateAuditSel (U V terminal row)
open GateAuditCRT (layers retainedJ)
open GateAuditFrozen (fixed H)
open GateAuditWindow (short)
open RoughWitness (trial)
open RoughCompare (test passed)
variable {x w n b j k : ℕ} {i : Owner}

def collect (i : Owner) (j k x w b : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun f :=
    (∑ n ∈ short x w b, B i j x w n * B i k x w n * f (n+shift i)) / Pscale x w
  map_add' f g := by simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' c f := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,←mul_div_assoc,mul_sum]
    exact congrArg (· / Pscale x w) (sum_congr rfl fun _ _ => by ring)

def joint (i : Owner) (j k a d x w b : ℕ) :=
  collect i j k x w b (fun m => pair (tested a x w m) (tested d x w m))
def single (i : Owner) (j k a x w b : ℕ) :=
  collect i j k x w b (fun m => pair (tested a x w m) (V x w m))
def ordinary (i : Owner) (j k x w b : ℕ) :=
  collect i j k x w b (fun m => pair (V x w m) (V x w m))

attribute [local irreducible] B tested V gain RoughThreshold.select weight boundB
theorem same_window {f g : ℕ → ℝ} (h : ∀ m ≥ x, f m = g m) :
    collect i j k x w b f = collect i j k x w b g := by
  refine congrArg (· / Pscale x w) (sum_congr rfl fun n hn => ?_)
  have hl := (mem_Icc.mp (mem_filter.mp hn).1).1
  rw [h (n+shift i) (by omega)]

theorem atom_joint (hx : 1 < x) (i : Owner) (j k w b : ℕ) :
    atomSum i j k x w b = joint i j k 0 0 x w b :=
  same_window (f:=pi) (g:=fun m => pair (tested 0 x w m) (tested 0 x w m))
    (fun _ hm => (prime_pair hx w 0 hm).symm)

theorem joint_swap (i : Owner) (j k a d x w b : ℕ) :
    joint i j k a d x w b = joint i k j d a x w b := by
  change (∑ n ∈ short x w b, B i j x w n * B i k x w n *
    pair (tested a x w (n+shift i)) (tested d x w (n+shift i))) / Pscale x w =
    (∑ n ∈ short x w b, B i k x w n * B i j x w n *
    pair (tested d x w (n+shift i)) (tested a x w (n+shift i))) / Pscale x w
  refine congrArg (· / Pscale x w) (sum_congr rfl fun n _ => ?_)
  rw [mul_comm (B i j x w n),pair_swap]

theorem mixed_entry (hx : 1 < x) (i : Owner) (w b : ℕ)
    (hj : j ≤ 26248) (hk : 26249 ≤ k) (hk' : k ≤ 29140) :
    entry i j k x w b = (∑ t ∈ active, gain j * keep (RoughThreshold.select j t) *
      weight k t * single i j k (RoughThreshold.select j t) x w b) / width := by
  let G (t m : ℕ) := pair (tested (RoughThreshold.select j t) x w m) (V x w m)
  let c (t : ℕ) := gain j * keep (RoughThreshold.select j t) * weight k t
  change collect i j k x w b (benefit j k x w) = _
  have he : collect i j k x w b (benefit j k x w) =
      collect i j k x w b (width⁻¹ • ∑ t ∈ active, c t • G t) := by
    apply same_window
    intro m hm
    rw [mixed_value hx w hm hj hk hk',Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,G,c]
    rw [div_eq_inv_mul]
  rw [he,map_smul,map_sum]
  simp only [map_smul,smul_eq_mul,div_eq_inv_mul,single,G,c]

theorem outer_entry (i : Owner) (x w b : ℕ)
    (hj : 26248 < j) (hk : 26248 < k) :
    entry i j k x w b = -((∑ t ∈ active, weight j t * weight k t) / width) *
      ordinary i j k x w b := by
  let G (m : ℕ) := pair (V x w m) (V x w m)
  let c := -((∑ t ∈ active, weight j t * weight k t) / width)
  have h : benefit j k x w = c • G := by
    funext m
    simp only [benefit,gain_high hj,gain_high hk,leg,ite_eq_right hj.not_ge,
      ite_eq_right hk.not_ge,zero_add,sub_zero,mul_zero,zero_sub,pair_smul,
      Pi.smul_apply,smul_eq_mul,←sum_mul,G,c]
    ring
  change collect i j k x w b (benefit j k x w) = _
  rw [h,map_smul]
  rfl

theorem inner_entry (hx : 1 < x) (i : Owner) (w b : ℕ)
    (hj : j ≤ 26248) (hk : k ≤ 26248) :
    entry i j k x w b =
      (gain j + gain k - gain j * gain k) * atomSum i j k x w b -
      (∑ t ∈ active, gain j * gain k *
        ((1-keep (RoughThreshold.select j t)-keep (RoughThreshold.select k t)) *
          atomSum i j k x w b +
        keep (RoughThreshold.select j t) * keep (RoughThreshold.select k t) *
          joint i j k (RoughThreshold.select j t) (RoughThreshold.select k t) x w b)) / width := by
  let R := gain j * gain k
  let c := gain j + gain k - R
  let K := fun t => keep (RoughThreshold.select j t)
  let L := fun t => keep (RoughThreshold.select k t)
  let Y := fun t m => pair (tested (RoughThreshold.select j t) x w m)
    (tested (RoughThreshold.select k t) x w m)
  let F := c • pi - width⁻¹ • ∑ t ∈ active, R •
    ((1-K t-L t) • pi + (K t * L t) • Y t)
  have h : collect i j k x w b (benefit j k x w) = collect i j k x w b F := by
    apply same_window
    intro m hm
    simp only [benefit,leg,ite_eq_left hj,ite_eq_left hk,pair_smul,inner_product hx _ _ _ hm,
      F,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.add_apply,div_eq_inv_mul,
      R,c,K,L,Y]
    rw [mul_comm (pi m)]
  change collect i j k x w b (benefit j k x w) = _
  rw [h]
  simp only [F,map_sub,map_smul,map_sum,map_add,smul_eq_mul,div_eq_inv_mul]
  rfl

#print axioms same_window
#print axioms atom_joint
#print axioms joint_swap
#print axioms mixed_entry
#print axioms outer_entry
#print axioms inner_entry
end PrimeGap37.RoughChoice
end
