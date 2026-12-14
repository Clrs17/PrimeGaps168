import Target168PreUXMarkBound
import Target168PreUXStable

/-! Freeze the distinguished prime once, before opening the quotient.
No power of the number of cells is charged in the error. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughLabel (a)
open RoughInner (wt)
variable {x k d p m R : ℕ} {C : ℝ}

def jump (x k R m : ℕ) : Prop :=
  ∃ f : ℕ, f ∣ m ∧ |(f:ℝ)-(x:ℝ)^a k| ≤ (2/(R:ℝ))*(x:ℝ)^a k
def errMark (k x R m : ℕ) :=
  if Squarefree m then markPanel k x (markJ k x) m - frozenMark k x R m else 0
def hardMark (k x R m : ℕ) := if jump x k R m then errMark k x R m else 0
def softMark (k x R m : ℕ) := if jump x k R m then 0 else errMark k x R m

theorem mark_cost (hC : 0 ≤ C)
    (hslot : ∀ p ∈ marks k x, ∀ d : ℕ, d*p ∣ m → Squarefree (d*p) →
      |markJ k x p d - slotMark k x (wt x (rep R x p)) d| ≤ C) :
    |errMark k x R m| ≤ tau m^2 * C := by
  have ht : 0 ≤ tau m := Nat.cast_nonneg _
  rw [errMark]
  split
  next hs =>
    have hm := Nat.pos_of_ne_zero hs.ne_zero
    let V := (marks k x).filter fun p => p ∣ m
    have hv : (V.card:ℝ) ≤ tau m := Nat.cast_le.mpr (card_le_card
      fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hs.ne_zero⟩)
    rw [frozenMark,markPanel,markPanel,←sum_filter,←sum_filter,←sum_sub_distrib,
      sq,mul_assoc]
    refine (bound_by_card _ _ ?_).trans (mul_le_mul_of_nonneg_right hv
      (mul_nonneg ht hC))
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    rw [conv,conv,←sum_sub_distrib]
    refine (bound_by_card _ _ ?_).trans
      (mul_le_mul_of_nonneg_right (tau_mono hm (Nat.div_dvd_of_dvd hp')) hC)
    intro d hd
    have hd' : d*p ∣ m := by
      rw [mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hp').mp (Nat.mem_divisors.mp hd).1
    rw [←sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by unfold ExtQ.phi; split <;> norm_num)).trans
      (hslot p hp d hd' (sq_div hs hd'))
  rw [abs_zero]
  positivity

theorem hard_mark_le (hk : k < 18) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ), 1 < x → ∀ R m, |hardMark k x R m| ≤ tau m^2*C := by
  obtain ⟨U,hU,hu⟩ := slot_cap hk
  refine ⟨U+U,by positivity,fun x hx R m => ?_⟩
  rw [hardMark]
  split
  · refine mark_cost (by positivity) ?_
    intro p hp d _ hs
    rw [mark_slot hp hs]
    obtain ⟨hz,ht⟩ := prime_weights hx hk hp R
    exact (abs_sub _ _).trans (add_le_add (hu x hx _ hz d) (hu x hx _ ht d))
  rw [abs_zero]
  positivity

theorem soft_mark_le (hx : 1 < x) (hl : 1 ≤ Real.log x) (hR : 4 ≤ R) :
    |softMark k x R m| ≤ tau m^2*(|slope k| * (2/(R:ℝ))) := by
  rw [softMark]
  split
  · rw [abs_zero]; positivity
  next h =>
    refine mark_cost (by positivity) ?_
    intro p hp d hd hs
    rw [mark_slot hp hs]
    have ht := (mem_filter.mp hp).1
    have hh : stable k x (wt x p) (wt x (rep R x p)) d.primeFactors :=
      Classical.byContradiction (fun he => h (gate_crossing hx hR
        (sq_div hs (dvd_mul_right d p)) ht hd he))
    exact (slot_lip hh).trans (mul_le_mul_of_nonneg_left
      (representative_weight hR hl ht) (abs_nonneg _))

theorem mark_exact (hk : 1 ≤ k) (hx : 1 < x) (hs : Squarefree m) (hu : m ≤ 2*x) (R : ℕ) :
    conv (qMark k x) (ExtQ.phi k x) m =
      frozenMark k x R m + hardMark k x R m + softMark k x R m := by
  rw [mark_panel hk hx (Nat.pos_of_ne_zero hs.ne_zero) hu]
  simp only [hardMark,softMark,errMark,ite_eq_left hs]
  split <;> ring

#print axioms mark_cost
#print axioms hard_mark_le
#print axioms soft_mark_le
#print axioms mark_exact
end PrimeGap37.PreUX
