import Target168PreUXStop
import Target168PreUXP
import Target168PreUXQ

/-! The unmarked quotient is expanded before splitting into boxes.
No truncation in the chosen prime sets or the positive divisors. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open SwitchStopping
open ExtQ (factorProduct)
open GateAuditCenter (Test)
open RoughInner (wt mass)
variable {m x d p : ℕ} {B Z : ℝ}

theorem reassemble {τ : Type*} (I : Finset τ) (t : τ → ℕ) (g : τ → ℕ → ℝ)
    (h : ℕ → ℝ) (ht : ∀ i ∈ I, 0 < t i) (m : ℕ) :
    (∑ d ∈ m.divisors, ∑ i ∈ I,
       if t i ∣ m/d then g i d * h (m/d/t i) else 0) =
      conv (fun y => ∑ i ∈ I, if t i ∣ y then g i (y/t i) else 0) h m := by
  rw [sum_comm,conv]
  simp_rw [sum_mul]
  rw [sum_comm (s:=m.divisors)]
  refine sum_congr rfl fun i hi => ?_
  rw [lift_index (ht i hi) (fun d w => g i d * h w)]
  exact sum_congr rfl fun y _ => by split <;> simp

theorem collect (A : ℕ → ℝ) (hA : ∀ d, A d ≠ 0 → (d:ℝ) < B) (m : ℕ) :
    conv A (roughQ Z) m =
      (∑ p ∈ smallPrimes Z, conv (crossCoeff A Z B p) (after Z p) m) +
        conv (freeCoeff A Z B) (fun _ => 1) m := by
  unfold conv
  simp_rw [stopped_point A hA]
  rw [sum_add_distrib,sum_comm]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun p hp => ?_
    exact reassemble (before Z p) (fun S => factorProduct S*p)
      (crossHead A B p) (after Z p) (fun _ hS => cross_pos hp hS) m
  exact reassemble (smallPrimes Z).powerset factorProduct
    (freeHead A B) (fun _ => 1) (fun _ hs => free_pos hs) m

theorem rough_quotient (Z : ℝ) (m : ℕ) (hm : 0 < m) :
    roughQ Z m = if ∀ p ∈ m.primeFactors, Z ≤ (p:ℝ) then 1 else 0 := by
  by_cases h : ∀ p ∈ m.primeFactors, Z ≤ (p:ℝ)
  · have hz (p : ℕ) (hp : p ∈ smallPrimes Z) : ¬p ∣ m :=
      fun hd => (mem_smallPrimes.mp hp).2.not_ge
        (h p (Nat.mem_primeFactors.mpr ⟨(mem_smallPrimes.mp hp).1,hd,hm.ne'⟩))
    rw [roughQ,ite_eq_left h]
    rw [prod_eq_one (fun p hp => ite_eq_right (hz p hp)),Int.cast_one]
  rw [roughQ,ite_eq_right h]
  push Not at h
  obtain ⟨p,hp,hh⟩ := h
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
  have hz : (∏ q ∈ smallPrimes Z, if q ∣ m then (0:ℤ) else 1) = 0 :=
    prod_eq_zero (mem_smallPrimes.mpr ⟨h1,hh⟩) (ite_eq_left h2)
  rw [hz,Int.cast_zero]

theorem quotient_conv (A : ℕ → ℝ) (x : ℕ) (hx : 1 < x) (a : ℝ) (m : ℕ) :
    conv A (fun w => if ∀ p ∈ w.primeFactors, a ≤ wt x p then 1 else 0) m =
    conv A (roughQ ((x:ℝ)^a)) m := by
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  refine sum_congr rfl fun d hd => ?_
  have hm : 0 < m := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have ht := Nat.div_pos (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1)
    (Nat.pos_of_mem_divisors hd)
  rw [rough_quotient _ _ ht]
  have he : (∀ p ∈ (m/d).primeFactors, a ≤ wt x p) ↔
      (∀ p ∈ (m/d).primeFactors,(x:ℝ)^a ≤ p) := by
    apply forall_congr'
    intro p
    apply forall_congr'
    intro hp
    have hpt : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.le_logb_iff_rpow_le hx1 hpt
  simp only [he]

theorem mass_lt (hx : 1 < x) (hs : Squarefree d)
    (h : mass x d.primeFactors < B) : (d:ℝ) < (x:ℝ)^B := by
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  rw [RoughInner.actual_mass hs] at h
  exact (Real.logb_lt_iff_lt_rpow hx1 hd).mp h

theorem p_lt (T : Test) (hx : 1 < x) (h : pOne T x d + pTwo T x d ≠ 0) :
    (d:ℝ) < (x:ℝ)^(0.4:ℝ) := by
  by_cases hs : Squarefree d
  · apply mass_lt hx hs
    by_contra hh
    apply h
    rw [pOne,ite_eq_right (fun h => hh h.2.2),pTwo,ite_eq_left hs,zero_add]
    apply sum_eq_zero
    intro p hp
    apply ite_eq_right
    exact fun he => hh (by rw [← ExtQ.erase_mass hp]; exact he.2.2)
  simp [pOne,pTwo,hs] at h

theorem q_lt (k : ℕ) (hx : 1 < x) (h : qInv k x d ≠ 0) :
    (d:ℝ) < (x:ℝ)^RoughLabel.a k := by
  unfold qInv at h
  split at h
  next he => exact mass_lt hx he.1 he.2.2
  exact (h rfl).elim

def stopped (A : ℕ → ℝ) (Z B : ℝ) (m : ℕ) : ℝ :=
  (∑ p ∈ smallPrimes Z, conv (crossCoeff A Z B p) (after Z p) m) +
    conv (freeCoeff A Z B) (fun _ => 1) m

def pHead (T : Test) (x d : ℕ) := pOne T x d + pTwo T x d

theorem p_stop (T : Test) (hx : 1 < x) (m : ℕ) :
    pMain T x m = stopped (pHead T x) ((x:ℝ)^(0.2:ℝ)) ((x:ℝ)^(0.4:ℝ)) m := by
  have he : pPhi x = (fun w : ℕ => if ∀ p ∈ w.primeFactors, (0.2:ℝ) ≤ wt x p then (1:ℝ) else 0) := by
    funext w
    simp [pPhi,ExtP.Phi]
  rw [pMain,←conv_add,he]
  exact (quotient_conv (pHead T x) x hx 0.2 m).trans
    (collect _ (fun _ h => p_lt T hx h) m)

theorem q_stop (k : ℕ) (hx : 1 < x) (m : ℕ) :
    qMain k x m = stopped (qInv k x) ((x:ℝ)^RoughLabel.lam k)
      ((x:ℝ)^RoughLabel.a k) m + conv (qMark k x) (ExtQ.phi k x) m := by
  unfold qMain
  apply congrArg (· + conv (qMark k x) (ExtQ.phi k x) m)
  exact (quotient_conv _ x hx (RoughLabel.lam k) m).trans
    (collect _ (fun _ h => q_lt k hx h) m)

#print axioms p_stop
#print axioms q_stop
#print axioms reassemble
#print axioms collect
#print axioms quotient_conv
#print axioms p_lt
#print axioms q_lt
end PrimeGap37.PreUX
