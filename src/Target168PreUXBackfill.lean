import Target168PreUXAnchorScale
import Target168BackfillStopping

/-! target168_last_solution.md §3. The fine representative product
actually forces a complete signed prefix before both lists end. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open SwitchStopping SwitchStopping.Backfill
open ExtQ (factorProduct)
variable {x R P u v w d e : ℕ} {a : ℝ} {S T : Finset ℕ}

def epsilon : ℝ := 0.00000001
def backThreshold (x R : ℕ) (a : ℝ) (m n : ℕ) :=
  (x:ℝ)^(a-epsilon) / ((rep R x m:ℝ)*rep R x n)

theorem eventual_back_margin :
    ∀ᶠ x : ℕ in atTop, ∀ a : ℝ, a ≤ 0.43662 →
    4*(x:ℝ)^(a-epsilon) ≤ (x:ℝ)^(1-a) := by
  filter_upwards [eventually_gt_atTop 1, ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 0.1)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 4)] with x hx hh
  intro a ha
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  refine le_trans (mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ (x:ℝ)^(0.1:ℝ) from hh)
    (Real.rpow_nonneg (Nat.cast_nonneg x) (a-epsilon))) ?_
  rw [←Real.rpow_add (zero_lt_one.trans hx1)]
  exact Real.rpow_le_rpow_of_exponent_le hx1.le (by unfold epsilon; linarith)

theorem back_range (hx : 1 < x) (hR : 4 ≤ R)
    (hu : u ∈ Icc 1 (2*x)) (hv : v ∈ Icc 1 (2*x)) (hd : d ∣ u) (he : e ∣ v)
    (hm : x ≤ P*(u*v*w)) (hw : (P:ℝ)*w < (x:ℝ)^a)
    (hmarg : 4*(x:ℝ)^(a-epsilon) ≤ (x:ℝ)^(1-a))
    (hsmall : (rep R x (u/d):ℝ)*rep R x (v/e) < (x:ℝ)^(a-2*epsilon)) :
    1 < backThreshold x R a (u/d) (v/e) ∧
    backThreshold x R a (u/d) (v/e) ≤ ((d*e:ℕ):ℝ) := by
  have hu' := axis_cap hu hd
  have hv' := axis_cap hv he
  have hu0 : (0:ℝ) < rep R x (u/d) := by exact_mod_cast (rep_bounds R hu').1
  have hv0 : (0:ℝ) < rep R x (v/e) := by exact_mod_cast (rep_bounds R hv').1
  refine ⟨backfill_threshold_gt_one (by exact_mod_cast hx)
    (show (0:ℝ) < epsilon by norm_num [epsilon]) hu0 hv0 (by simpa using hsmall),?_⟩
  have hpair := complete_pair (zero_lt_one.trans hx) hm hw
  have hl := rep_product hR hu' hv'
  rw [backThreshold,div_le_iff₀ (mul_pos hu0 hv0)]
  have h : (u:ℝ)*v ≤ 4*(((d*e:ℕ):ℝ)*((rep R x (u/d):ℝ)*rep R x (v/e))) := calc
    _ = ((d*e:ℕ):ℝ)*(((u/d:ℕ):ℝ)*((v/e:ℕ):ℝ)) := by
      rw [Nat.cast_mul,mul_mul_mul_comm,←Nat.cast_mul d (u/d),←Nat.cast_mul e (v/e),
        Nat.mul_div_cancel' hd,Nat.mul_div_cancel' he]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans_eq (by ring)
  linarith

def signedFill (a : ℝ) (x R u v : ℕ) (S T : Finset ℕ) (s : FactorSplit) : Prop :=
  IsFirstCrossing (backThreshold x R a (u/factorProduct S) (v/factorProduct T))
    1 (twoColourFactors S T) s ∧
  factorProduct S * factorProduct T = (s.pre.prod*s.last)*s.post.prod ∧
  ArithmeticFunction.moebius (factorProduct S) * ArithmeticFunction.moebius (factorProduct T) =
    signedCoefficient s.pre * signedCoefficient [s.last] * signedCoefficient s.post ∧
  (FirstColourBackfill S T s ∨ SecondColourBackfill S T s)

theorem actual_backfill (hx : 1 < x) (hR : 4 ≤ R)
    (hu : u ∈ Icc 1 (2*x)) (hv : v ∈ Icc 1 (2*x))
    (hs : S ∈ (smallPrimes ((x:ℝ)^(1-2*a))).powerset)
    (ht : T ∈ (smallPrimes ((x:ℝ)^(1-2*a))).powerset)
    (hd : factorProduct S ∣ u) (he : factorProduct T ∣ v)
    (hm : x ≤ P*(u*v*w)) (hw : (P:ℝ)*w < (x:ℝ)^a)
    (hmarg : 4*(x:ℝ)^(a-epsilon) ≤ (x:ℝ)^(1-a))
    (hsmall : (rep R x (u/factorProduct S):ℝ)*rep R x (v/factorProduct T) <
      (x:ℝ)^(a-2*epsilon)) : ∃! s, signedFill a x R u v S T s := by
  have hS : ∀ q ∈ S, q.Prime := fun _ h => (mem_smallPrimes.mp (mem_powerset.mp hs h)).1
  have hT : ∀ q ∈ T, q.Prime := fun _ h => (mem_smallPrimes.mp (mem_powerset.mp ht h)).1
  obtain ⟨hl,hh⟩ := back_range hx hR hu hv hd he hm hw hmarg hsmall
  obtain ⟨s,h,huniq⟩ := twoColour_signed_backfill hS hT hl hh
  exact ⟨s,⟨h.1,h.2.1,h.2.2,twoColour_backfill_partition hS hT h.1⟩,
    fun t h' => huniq t ⟨h'.1,h'.2.1,h'.2.2.1⟩⟩

#print axioms eventual_back_margin
#print axioms back_range
#print axioms actual_backfill
end PrimeGap37.PreUX
