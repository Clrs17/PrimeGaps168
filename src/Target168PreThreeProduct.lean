import Target168PreThreeFree
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PreUX SwitchStopping
open ExtQ (factorProduct)
set_option maxHeartbeats 1500000
variable {x w d : ℕ} {a l J : ℝ}

variable {P u v n e f : ℕ}

def unhit3 (x R P : ℕ) (a l : ℝ) (u v w : ℕ) :=
  unhit x a l (anchor R x P v w) u * unhit x a l (anchor R x P u w) v *
    unhit x a l (anchor R x P u v) w

theorem product_free (x R P : ℕ) (a l : ℝ) (u v w : ℕ) :
    unhit3 x R P a l u v w =
    ∑ d ∈ parts x a l (anchor R x P v w) u,
      ∑ e ∈ parts x a l (anchor R x P u w) v,
        ∑ f ∈ parts x a l (anchor R x P u v) w, mob d * mob e * mob f := by
  simp only [unhit3,unhit_divisors]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [mul_sum]

theorem recombine (hu : d ∣ u) (hv : e ∣ v) (hw : f ∣ w) (P : ℕ) :
    P*(u*v*w) = (P*d*e*f)*((u/d)*(v/e)*(w/f)) := by
  calc
    _ = P*((d*(u/d))*(e*(v/e))*(f*(w/f))) := by
      rw [Nat.mul_div_cancel' hu,Nat.mul_div_cancel' hv,Nat.mul_div_cancel' hw]
    _ = _ := by ring

theorem actual_free_length {R : ℕ} (hx : 0 < x) (hR : 4 ≤ R) (hp : P ∈ Icc 1 (2*x))
    (hv : v ∈ Icc 1 (2*x)) (hw : w ∈ Icc 1 (2*x))
    (hm : x ≤ P*(u*v*w)) (hv' : (P:ℝ)*v < (x:ℝ)^a) (hw' : (P:ℝ)*w < (x:ℝ)^a)
    (hu' : (P:ℝ)*u < (x:ℝ)^a) (hd : d ∈ parts x a l (anchor R x P v w) u) :
    (x:ℝ)^(1-2*a)/4 < ((u/d:ℕ):ℝ) ∧ ((u/d:ℕ):ℝ) < (x:ℝ)^a := by
  have h := mem_filter.mp hd
  refine ⟨free_length hx hR hp hv hw hm hv' hw' h.2 (mem_filter.mp h.1).2,?_⟩
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast (mem_Icc.mp hp).1
  exact lt_of_le_of_lt ((Nat.cast_le.mpr (Nat.div_le_self u d)).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hp')) hu'

#print axioms product_free
#print axioms recombine
#print axioms actual_free_length
end PrimeGap37.PreThree
end
