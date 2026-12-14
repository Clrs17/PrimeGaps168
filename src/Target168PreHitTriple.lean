import Target168PreHitUnit
import Target168PreUXTriGrid
/-! Tricolour first crossings, last_solution §§1,5. The scalar
coefficient at 1 selects the unmodified stopping identity of UX.
The whole remaining colour is retained on its original side. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree SwitchStopping
open ExtQ (factorProduct)
set_option maxHeartbeats 1600000
variable {x w d p m R : ℕ} {a l J B Z : ℝ}

open PreX (exceptional)
open GateAuditCenter (Test)
open Helmert.Box (Owner)
variable {A u v : ℕ} {T : Test} {i : Owner} {s : TriKey}

theorem phi_le (x w : ℕ) (l : ℝ) : |finePhi x l w| ≤ 1 := by
  unfold finePhi
  split <;> norm_num

theorem free_le (hw : 0 < w) (x : ℕ) (a l J : ℝ) : |unhit x a l J w| ≤ tau w := by
  rw [unhit_divisors]
  refine (bound_by_card _ _ (M:=1) ?_).trans ((mul_one _).le.trans (parts_le hw))
  intro d _
  unfold mob
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))

theorem exceptional_le (hd : d ∣ m) (D : Finset ℕ) : exceptional D d ≤ exceptional D m := by
  unfold exceptional
  split
  next h =>
    obtain ⟨k,hk,hh⟩ := h
    rw [ite_eq_left (show ∃ t ∈ D, t ∣ m from ⟨k,hk,hh.trans hd⟩)]
  split <;> norm_num

theorem hit_parent (hw : 0 < w) (hx : 1 < x) (hm : 0 < m) (hd : w ∣ m)
    (hj : 0 < J ∧ J < (x:ℝ)^a) :
    |crossed x a l J w - hit x R a l J w| ≤ tau m^3 *
      exceptional (pairMarks R ((x:ℝ)^l)) m := by
  refine (hit_error hw hx hj.1 hj.2).trans ?_
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hm hd) _)
    (exceptional_le hd _) (by unfold exceptional; split <;> norm_num)
    (pow_nonneg (Nat.cast_nonneg _) _)

def ice (R x A P : ℕ) (a l : ℝ) (u v w : ℕ) :=
  let J₁ := anchor A x P v w
  let J₂ := anchor A x P u w
  let J₃ := anchor A x P u v
  hit x R a l J₁ u * finePhi x l v * finePhi x l w +
  unhit x a l J₁ u * hit x R a l J₂ v * finePhi x l w +
  unhit x a l J₁ u * unhit x a l J₂ v * hit x R a l J₃ w

theorem hit_total {P : ℕ} (hx : 1 < x) (hm : 0 < m)
    (hp : P ∈ Icc 1 (2*x)) (hu : u ∈ Icc 1 (2*x))
    (hv : v ∈ Icc 1 (2*x)) (hw : w ∈ Icc 1 (2*x)) (he : P*(u*v*w) = m)
    (h₁ : (P:ℝ)*u < (x:ℝ)^a) (h₂ : (P:ℝ)*v < (x:ℝ)^a) (h₃ : (P:ℝ)*w < (x:ℝ)^a) :
    |firstHits x A P a l u v w - ice R x A P a l u v w| ≤
      3*tau m^5 * exceptional (pairMarks R ((x:ℝ)^l)) m := by
  let E := exceptional (pairMarks R ((x:ℝ)^l)) m
  have hE : 0 ≤ E := by unfold E exceptional; split <;> norm_num
  have ht : 1 ≤ tau m := PreX.tau_one hm
  have hdu : u ∣ m := he ▸ dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hdv : v ∣ m := he ▸ dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hdw : w ∣ m := he ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have U := hit_parent (l:=l) (R:=R) (mem_Icc.mp hu).1 hx hm hdu (anchor_range A hp hv hw h₂ h₃)
  have V := hit_parent (l:=l) (R:=R) (mem_Icc.mp hv).1 hx hm hdv (anchor_range A hp hu hw h₁ h₃)
  have W := hit_parent (l:=l) (R:=R) (mem_Icc.mp hw).1 hx hm hdw (anchor_range A hp hu hv h₁ h₂)
  have hU := (free_le (mem_Icc.mp hu).1 x a l (anchor A x P v w)).trans (tau_mono hm hdu)
  have hV := (free_le (mem_Icc.mp hv).1 x a l (anchor A x P u w)).trans (tau_mono hm hdv)
  have hY := (phi_le x v l).trans ht
  have hZ := (phi_le x w l).trans ht
  dsimp only [firstHits,ice]
  rw [add_sub_add_comm,add_sub_add_comm,←sub_mul,←sub_mul,←sub_mul,←mul_sub,←mul_sub]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  have h0 : 0 ≤ tau m := zero_le_one.trans ht
  have hn : 0 ≤ tau m^3*exceptional (pairMarks R ((x:ℝ)^l)) m :=
    mul_nonneg (by positivity) hE
  refine (add_le_add (add_le_add
    (mul_le_mul (mul_le_mul U hY (abs_nonneg _) hn) hZ (abs_nonneg _) (mul_nonneg hn h0))
    (mul_le_mul (mul_le_mul hU V (abs_nonneg _) h0) hZ (abs_nonneg _) (mul_nonneg h0 hn)))
    (mul_le_mul (mul_le_mul hU hV (abs_nonneg _) h0) W (abs_nonneg _) (mul_nonneg h0 h0))).trans_eq ?_
  ring

#print axioms phi_le
#print axioms free_le
#print axioms exceptional_le
#print axioms hit_parent
#print axioms hit_total
end PrimeGap37.PreHit
end
