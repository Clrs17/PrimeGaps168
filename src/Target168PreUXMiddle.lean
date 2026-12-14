import Target168PreUXTriple
import Target168PreUXPTriple

/-! Sections 2 and 3 of target168_rough_inverse.md. Read the actual
middle by complementary integer divisors. Both orientations retain
their original total weight one. The Q sign is negative. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open RoughLabel (a lam full)
open GateAuditCenter (Test label)
variable {x m k d : ℕ} {t : ℝ}

def groupList (x : ℕ) (t : ℝ) (F : Finset ℕ) :=
  F.powerset.filter fun U => t ≤ mass x U ∧ t ≤ mass x (F \ U)

def middleSlot (x : ℕ) (t : ℝ) (K : Finset ℕ → ℝ) (u v : ℕ) :=
  let F := u.primeFactors ∪ v.primeFactors
  if t ≤ wt x u ∧ t ≤ wt x v then ((groupList x t F).card:ℝ)⁻¹ * K F else 0

def middleSum (x : ℕ) (t : ℝ) (K : Finset ℕ → ℝ) (m : ℕ) :=
  ∑ d ∈ m.divisors, middleSlot x t K d (m/d)

theorem complement_set (hd : d ∈ m.divisors) :
    d.primeFactors ∪ (m/d).primeFactors = m.primeFactors := by
  have h1 := Nat.pos_of_mem_divisors hd
  obtain ⟨h2,h3⟩ := Nat.mem_divisors.mp hd
  have h4 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h3) h2) h1
  rw [←Nat.primeFactors_mul h1.ne' h4.ne',Nat.mul_div_cancel' h2]

theorem middle_count (x : ℕ) (t : ℝ) (K : Finset ℕ → ℝ) (hs : Squarefree m) :
    middleSum x t K m = ∑ _U ∈ groupList x t m.primeFactors,
      ((groupList x t m.primeFactors).card:ℝ)⁻¹ * K m.primeFactors := by
  rw [middleSum,divisor_sum hs]
  conv_rhs => rw [groupList,sum_filter]
  refine sum_congr rfl fun U hU => ?_
  have h := mem_powerset.mp hU
  have hd := ExtQ.factorProduct_dvd hs h
  have hu : mass x U = wt x (ExtQ.factorProduct U) := by
    have hh := RoughInner.actual_mass (x:=(x:ℝ)) (sq_div hs hd)
    rw [ExtQ.factorProduct_primeFactors h] at hh
    exact hh
  have hv : mass x (m.primeFactors \ U) = wt x (m/ExtQ.factorProduct U) := by
    have hh := RoughInner.actual_mass (x:=(x:ℝ)) (sq_div hs (Nat.div_dvd_of_dvd hd))
    have hr : (m/ExtQ.factorProduct U).primeFactors = m.primeFactors \ U :=
      ExtQ.cofactor_primeFactors hs h
    rw [hr] at hh
    exact hh
  simp only [middleSlot,complement_set (Nat.mem_divisors.mpr ⟨hd,hs.ne_zero⟩),hu,hv,groupList]

theorem middle_once (x : ℕ) (t : ℝ) (K : Finset ℕ → ℝ) (hs : Squarefree m) :
    middleSum x t K m =
    if (groupList x t m.primeFactors).Nonempty then K m.primeFactors else 0 := by
  rw [middle_count _ _ _ hs,sum_const,nsmul_eq_mul]
  split
  next h =>
    have h0 : ((groupList x t m.primeFactors).card:ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr h).ne'
    rw [←mul_assoc,mul_inv_cancel₀ h0,one_mul]
  next h => simp [not_nonempty_iff_eq_empty.mp h]

def qMiddleWeight (k x : ℕ) (F : Finset ℕ) :=
  if ∀ p ∈ F, lam k ≤ wt x p then -full k x F else 0

theorem q_middle (k x : ℕ) (hs : Squarefree m) :
    middleSum x (a k) (qMiddleWeight k x) m =
      -(ExtQ.middleAverage k x m * (qMain k x m + qThree k x m)) := by
  rw [middle_count _ _ _ hs,←sum_mul,qMain,q_divisors hs,q_three hs]
  change ExtQ.middleAverage k x m * qMiddleWeight k x m.primeFactors = _
  unfold qMiddleWeight
  rw [ExtQ.full_split]
  unfold ExtQ.phi ExtQ.rough
  by_cases hr : ∀ p ∈ m.primeFactors, lam k ≤ wt x p
  · simp only [ite_eq_left hr]; ring
  simp only [ite_eq_right hr]; ring

def pMiddleWeight (T : Test) (x : ℕ) (F : Finset ℕ) : ℝ :=
  let S := F.filter fun p => wt x p < 0.2
  let C := (F \ S).filter fun p => wt x p+mass x S < 0.4
  if ∀ p ∈ F, 0.089 < wt x p then
    slotLabel T x F - (if mass x S < 0.4 then ExtP.weight T x S else 0)
      - ∑ p ∈ C, (ExtP.weight T x (insert p S)-ExtP.weight T x S)
  else 0

theorem p_middle (T : Test) (hx : 1 < x) (hs : Squarefree m) :
    middleSum x 0.4 (pMiddleWeight T x) m = ExtP.middleR T x m := by
  have hh : (groupList x 0.4 m.primeFactors).Nonempty ↔ ExtP.middle x m := by
    simp only [groupList,ExtP.middle,Finset.Nonempty,mem_filter,mem_powerset]
  rw [middle_once _ _ _ hs,ExtP.middleR]
  by_cases h : ExtP.middle x m
  · have hn : ¬m.Prime := by
      intro hp
      obtain ⟨U,hU,h1,h2⟩ := h
      rw [hp.primeFactors] at hU h2
      rcases subset_singleton_iff.mp hU with he|he
      · rw [he] at h1; norm_num [mass] at h1
      rw [he] at h2; norm_num [mass] at h2
    rw [ite_eq_left (hh.mpr h)]
    simp only [pMiddleWeight,ExtP.admissible,hs,true_and,ExtP.strict_rough_iff hx,
      slot_label T x hs hn,ExtP.middleTerm,ite_eq_left h]
    rfl
  rw [ite_eq_right (mt hh.mp h),ExtP.middleTerm,ite_eq_right h,ite_self]

#print axioms complement_set
#print axioms middle_count
#print axioms middle_once
#print axioms q_middle
#print axioms p_middle
end PrimeGap37.PreUX
