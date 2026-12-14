import Target168RoughSubcell
import Target168GateAuditPrice

/-! target168_rough_dice.md §1. Use the exact short-side and long-side prices,
    including the negative part. All weights are genuine physical cell masses. -/
open MeasureTheory Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughDice
open Helmert.SmallTail

abbrev Throws (n : ℕ) := Fin n → Face
variable {n : ℕ}
def total (d : Throws n) := ∑ i, ((d i).val+1)
def offered (k : ℕ) := RoughPrice.physical (min ((k+1)/2) 29140)
def raw (n k : ℕ) := ∑ d : Throws n, offered (k+total d)
def uniform (n k : ℕ) := raw n k / 40^n
def massOn (x : Slots n) (d : Throws n) := ∏ i, weight (x i) (d i)
def volumeOn (x : Slots n) := ∏ i, whole (x i)
def billOn (x : Slots n) (k : ℕ) := ∑ d : Throws n, massOn x d * offered (k+total d)

theorem total_cons (a : Face) (d : Throws n) :
    total (Fin.cons a d : Throws (n+1)) = a.val+1+total d := by
  rw [total,Fin.sum_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  rfl

theorem total_le (d : Throws n) : total d ≤ n*40 := by
  calc
    _ ≤ ∑ _ : Fin n, 40 := sum_le_sum fun i _ => (d i).isLt
    _ = _ := by simp

theorem offer_dec : Antitone offered := by
  intro i j h
  exact RoughPrice.physical_dec (min_le_min (Nat.div_le_div_right (Nat.succ_le_succ h))
    le_rfl) (min_le_right _ _)

theorem raw_dec (n : ℕ) : Antitone (raw n) := by
  intro i j h
  exact sum_le_sum fun d _ => offer_dec (Nat.add_le_add_right h (total d))

theorem uniform_dec (n : ℕ) : Antitone (uniform n) := by
  intro i j h
  exact div_le_div_of_nonneg_right (raw_dec n h) (by positivity)

theorem raw_split (n k : ℕ) :
    raw (n+1) k = ∑ a : Face, raw n (k+(a.val+1)) := by
  have he := (Fin.consEquiv (fun _ : Fin (n+1) => Face)).sum_comp
    (fun d => offered (k+total d))
  rw [Fintype.sum_prod_type] at he
  rw [raw,←he]
  refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
  change offered (k+total (Fin.cons a d : Throws (n+1))) = _
  rw [total_cons, Nat.add_assoc k (a.val+1) (total d)]

theorem uniform_split (n k : ℕ) :
    uniform (n+1) k = (∑ a : Face, uniform n (k+(a.val+1))) / 40 := by
  unfold uniform
  rw [raw_split,←sum_div,pow_succ]
  ring

theorem mass_cons (x : Slots (n+1)) (a : Face) (d : Throws n) :
    massOn x (Fin.cons a d) = weight (x 0) a * massOn (leave 0 x) d := by
  rw [massOn,Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  rfl

theorem bill_split_at (x : Slots (n+1)) (k : ℕ) :
    billOn x k = ∑ a : Face, weight (x 0) a * billOn (leave 0 x) (k+(a.val+1)) := by
  have he := (Fin.consEquiv (fun _ : Fin (n+1) => Face)).sum_comp
    (fun d => massOn x d * offered (k+total d))
  rw [Fintype.sum_prod_type] at he
  rw [billOn,←he]
  refine sum_congr rfl fun a _ => ?_
  rw [billOn,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  change massOn x (Fin.cons a d) * offered (k+total (Fin.cons a d : Throws (n+1))) = _
  rw [total_cons, mass_cons, mul_assoc, Nat.add_assoc k (a.val+1) (total d)]

theorem volume_cons (x : Slots (n+1)) :
    volumeOn x = whole (x 0) * volumeOn (leave 0 x) := by
  rw [volumeOn,Fin.prod_univ_succ]
  rfl

theorem volume_nonneg (x : Slots n) : 0 ≤ volumeOn x :=
  prod_nonneg fun _ _ => whole_nonneg _

theorem chebyshev (n k j : ℕ) :
    whole j * uniform (n+1) k ≤ ∑ a : Face, weight j a * uniform n (k+(a.val+1)) := by
  have ha : Antitone (fun a : Face => uniform n (k+(a.val+1))) :=
    fun _ _ h => uniform_dec n (Nat.add_le_add_left (Nat.succ_le_succ h) _)
  have hc := ((weight_anti j).monovary ha).sum_mul_sum_le_card_mul_sum
  rw [weight_total] at hc
  norm_num only [Face,Fintype.card_fin,Nat.cast_ofNat] at hc
  rw [uniform_split,←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 40),mul_comm _ (40:ℝ)]
  exact hc

/-- No division by a cell mass and no sign condition on the price. -/
theorem product_lower (x : Slots n) (k : ℕ) : volumeOn x * uniform n k ≤ billOn x k := by
  induction n generalizing k with
  | zero => simp [billOn,volumeOn,massOn,uniform,raw,total,Throws]
  | succ n ih =>
    let q := leave 0 x
    rw [bill_split_at, volume_cons, mul_comm (whole _), mul_assoc]
    refine (mul_le_mul_of_nonneg_left (chebyshev n k (x 0)) (volume_nonneg q)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih q (k+(a.val+1))) (weight_nonneg _ _)

#print axioms total_cons
#print axioms total_le
#print axioms offer_dec
#print axioms raw_dec
#print axioms uniform_dec
#print axioms raw_split
#print axioms uniform_split
#print axioms mass_cons
#print axioms bill_split_at
#print axioms volume_cons
#print axioms volume_nonneg
#print axioms chebyshev
#print axioms product_lower
end PrimeGap37.RoughDice
end
