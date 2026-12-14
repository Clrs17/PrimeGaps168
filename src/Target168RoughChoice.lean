import Target168GateAuditSpectrum
import Target168RoughLabel
import Target168RoughThreshold

/-! target168_rough_threshold.md §§2 and 4. Values on the original
    observed integer m, with the common outer comparison vector V. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughChoice
open RoughHilbert (pair)
open RoughPrice (boundB)
open RoughThreshold (weight active width)
open GateAuditSel (U V terminal)
open GateAuditCRT (direction)
open RoughLabel (A)

def pi (m : ℕ) : ℝ := if m.Prime then 1 else 0
def tested (k x w m : ℕ) : ℝ × ℝ :=
  if k < 18 then U x w m (A k x m) else terminal x w m
def keep (k : ℕ) := 1 - boundB k
def rem (k x w m : ℕ) := tested 0 x w m - keep k • tested k x w m
def gain (j : ℕ) := if j ≤ 26248 then RoughPrice.inner (10*j) else 0
def leg (j t x w m : ℕ) : ℝ × ℝ :=
  if j ≤ 26248 then gain j • rem (RoughThreshold.select j t) x w m
  else weight j t • V x w m
def benefit (j k x w m : ℕ) :=
  pi m * (gain j + gain k - gain j * gain k) -
    (∑ t ∈ active, pair (leg j t x w m) (leg k t x w m)) / width

variable {x w m i j k : ℕ}

theorem pair_swap (u v : ℝ × ℝ) : pair u v = pair v u := by
  unfold pair
  ring

theorem pair_smul (u v : ℝ × ℝ) (a b : ℝ) :
    pair (a • u) (b • v) = a*b*pair u v := by
  change (a*u.1)*(b*v.1)+(a*u.2)*(b*v.2) = a*b*(u.1*v.1+u.2*v.2)
  ring

theorem prime_test (hx : 1 < x) (w k : ℕ) (hm : x ≤ m) (hp : m.Prime) :
    tested k x w m = direction := by
  obtain ⟨_,hu,hf⟩ := GateAuditSel.atom hx w hp hm
  rw [tested,RoughLabel.prime_value _ _ hp,hu,hf]
  simp

theorem first_test (hx : 1 < x) (w : ℕ) (hm : x ≤ m) :
    tested 0 x w m = pi m • direction := by
  by_cases hp : m.Prime
  · rw [prime_test hx _ _ hm hp,pi,ite_eq_left hp,one_smul]
  simp [tested,RoughLabel.atom,hp,pi,U,RoughHilbert.liftValue]

theorem prime_pair (hx : 1 < x) (w k : ℕ) (hm : x ≤ m) :
    pair (tested 0 x w m) (tested k x w m) = pi m := by
  by_cases hp : m.Prime
  · rw [prime_test hx _ _ hm hp,prime_test hx _ _ hm hp,pi,ite_eq_left hp]
    exact GateAuditCRT.direction_one
  rw [first_test hx _ hm,pi,ite_eq_right hp,zero_smul]
  simp [pair]

theorem prime_V (hx : 1 < x) (w : ℕ) (hm : x ≤ m) :
    pair (tested 0 x w m) (V x w m) = pi m := by
  by_cases hp : m.Prime
  · rw [prime_test hx _ _ hm hp,(GateAuditSel.atom hx w hp hm).1,pi,ite_eq_left hp]
    exact GateAuditCRT.direction_one
  rw [first_test hx _ hm,pi,ite_eq_right hp,zero_smul]
  simp [pair]

theorem restore (hx : 1 < x) (w : ℕ) (hm : x ≤ m) (hk : k < 18) :
    pair (tested k x w m) (V x w m) = A k x m := by
  rw [tested,ite_eq_left hk]
  exact RoughHilbert.restore (by norm_num) (by norm_num)
    (GateAuditOrdinary.cut_bounds hx .small).1 (by omega) (RoughLabel.small_rough hx hm)

theorem inner_product (hx : 1 < x) (w j k : ℕ) (hm : x ≤ m) :
    pair (rem j x w m) (rem k x w m) =
      (1-keep j-keep k)*pi m +
        keep j*keep k*pair (tested j x w m) (tested k x w m) := by
  have h0 := prime_pair hx w 0 hm
  have hj := prime_pair hx w j hm
  have hk := prime_pair hx w k hm
  unfold pair at h0 hj hk ⊢
  simp only [rem,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination h0 - keep j * hj - keep k * hk

theorem cross_product (hx : 1 < x) (w j : ℕ) (hm : x ≤ m) :
    pair (rem j x w m) (V x w m) = pi m - keep j * pair (tested j x w m) (V x w m) := by
  have h := prime_V hx w hm
  unfold pair at h ⊢
  simp only [rem,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination h

theorem symm (j k x w m : ℕ) : benefit j k x w m = benefit k j x w m := by
  rw [benefit,benefit,add_comm (gain j),mul_comm (gain j)]
  have he : (∑ t ∈ active, pair (leg j t x w m) (leg k t x w m)) =
      ∑ t ∈ active, pair (leg k t x w m) (leg j t x w m) :=
    sum_congr rfl fun _ _ => pair_swap ..
  rw [he]

theorem mixed_value (hx : 1 < x) (w : ℕ) (hm : x ≤ m)
    (hj : j ≤ 26248) (hk : 26249 ≤ k) (hk' : k ≤ 29140) :
    benefit j k x w m =
      (∑ t ∈ active, gain j * keep (RoughThreshold.select j t) * weight k t *
        pair (tested (RoughThreshold.select j t) x w m) (V x w m)) / width := by
  have hz : gain k = 0 := ite_eq_right (by omega)
  have hc : pi m * gain j = (∑ t ∈ active, pi m * gain j * weight k t) / width := by
    rw [←mul_sum,mul_div_assoc,RoughThreshold.weight_sum hk',mul_one]
  rw [benefit,hz,mul_zero,add_zero,sub_zero,hc,←sub_div,←sum_sub_distrib]
  refine congrArg (· / width) (sum_congr rfl fun t _ => ?_)
  rw [leg,leg,ite_eq_left hj,ite_eq_right (show ¬k ≤ 26248 by omega),
    pair_smul,cross_product hx _ _ hm]
  ring

#print axioms pair_swap
#print axioms pair_smul
#print axioms prime_test
#print axioms first_test
#print axioms prime_pair
#print axioms prime_V
#print axioms restore
#print axioms inner_product
#print axioms cross_product
#print axioms symm
#print axioms mixed_value
end PrimeGap37.RoughChoice
end
