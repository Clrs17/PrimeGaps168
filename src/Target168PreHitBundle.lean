import Target168PreHitMass
import Target168PreHitArms
import Target168PreRowsCube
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

open ExtP (labelProd)
variable {b : ℕ} {f g h : ℕ → ℝ}


variable {V : Finset ℕ} {S a₁ a₂ : ℕ → ℝ} {Y : ℝ}

theorem conv_mon {F G F' G' : ℕ → ℝ} (hf : ∀ n, F n ≤ F' n) (hg : ∀ n, G n ≤ G' n)
    (hF : ∀ n, 0 ≤ F' n) (hG : ∀ n, 0 ≤ G n) (m : ℕ) : conv F G m ≤ conv F' G' m :=
  sum_le_sum fun _ _ => mul_le_mul (hf _) (hg _) (hG _) (hF _)

theorem nonneg (f g : ℕ → ℝ) (n : ℕ) : 0 ≤ conv (mag f) (mag g) n :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem by_mag (f g : ℕ → ℝ) (m : ℕ) :
    mag (conv f g) m ≤ conv (mag f) (mag g) m := by
  simp only [mag,conv,←abs_mul]
  exact abs_sum_le_sum_abs _ _

theorem rearrange (s a b f g : ℕ → ℝ) :
    conv (conv (conv s f) a) (conv g b) = conv (conv s (conv a b)) (conv f g) := by
  rw [conv_assoc s f a,conv_assoc s (conv f a),conv_assoc s (conv a b)]
  congr 1
  rw [conv_assoc f a,conv_comm g b,←conv_assoc a b g,←conv_assoc f,conv_comm f (conv a b),
    conv_assoc (conv a b)]

theorem rearrange_abs (s a b f g : ℕ → ℝ) (m : ℕ) :
    conv (mag (conv (conv s f) a)) (mag (conv g b)) m ≤
      conv (conv (mag s) (conv (mag a) (mag b))) (conv (mag f) (mag g)) m := by
  rw [←rearrange]
  refine conv_mon ?_ (by_mag g b) ?_ (fun _ => abs_nonneg _) m
  · intro d
    refine (by_mag (conv s f) a d).trans ?_
    exact conv_mon (by_mag s f) (fun _ => le_rfl) (nonneg s f) (fun _ => abs_nonneg _) d
  exact fun _ => sum_nonneg fun _ _ => mul_nonneg (nonneg s f _) (abs_nonneg _)

theorem conv_tau {p q : ℕ} (hf : ∀ n, 0 < n → |f n| ≤ tau n^p)
    (hg : ∀ n, 0 < n → |g n| ≤ tau n^q) (hm : 0 < m) :
    |conv f g m| ≤ tau m^(p+q+1) := by
  rw [pow_succ,pow_add,mul_comm]
  refine bound_by_card _ _ fun d hd => ?_
  have h := (Nat.mem_divisors.mp hd).1
  have hv := Nat.div_dvd_of_dvd h
  rw [abs_mul]
  exact mul_le_mul ((hf d (Nat.pos_of_mem_divisors hd)).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hm h) _))
    ((hg _ (Nat.pos_of_dvd_of_pos hv hm)).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hm hv) _))
    (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

theorem bundle_cost (hm : 0 < m) (hS : ∀ n, |S n| ≤ 1)
    (ha : ∀ n, 0 < n → |a₁ n| ≤ tau n) (hb : ∀ n, 0 < n → |a₂ n| ≤ tau n) :
    (∑ t ∈ entries x R V Z,
      conv (mag (conv (conv S (pick x R Z B t)) a₁))
        (mag (conv (tail x R Z t) a₂)) m) ≤ tau m^8 := by
  refine (sum_le_sum (fun t _ =>
    rearrange_abs S a₁ a₂ (pick x R Z B t) (tail x R Z t) m)).trans ?_
  let L := conv (mag S) (conv (mag a₁) (mag a₂))
  let G := fun d => ∑ t ∈ entries x R V Z, conv (mag (pick x R Z B t)) (mag (tail x R Z t)) d
  have hg : ∀ d, 0 < d → |G d| ≤ tau d^3 := by
    intro d hd
    rw [abs_of_nonneg (show 0 ≤ G d from sum_nonneg fun _ _ => nonneg _ _ _)]
    exact entry_mass hd x R V Z B
  have hl : ∀ d, 0 < d → |L d| ≤ tau d^4 := by
    intro d hd
    exact conv_tau (f:=mag S) (g:=conv (mag a₁) (mag a₂)) (p:=0) (q:=3) (fun n _ => by simpa [mag] using hS n)
      (fun n hn => conv_tau (f:=mag a₁) (g:=mag a₂) (p:=1) (q:=1) (fun _ h => by simpa [mag] using ha _ h)
        (fun _ h => by simpa [mag] using hb _ h) hn) hd
  have he := congrFun (conv_sum_left (entries x R V Z)
    (fun t => conv (mag (pick x R Z B t)) (mag (tail x R Z t))) L) m
  rw [conv_comm] at he
  refine le_trans ?_ ((le_abs_self _).trans (conv_tau hl hg hm))
  exact le_of_eq (by
    change _ = conv L (fun d => ∑ t ∈ entries x R V Z,
      conv (mag (pick x R Z B t)) (mag (tail x R Z t)) d) m
    rw [he]
    exact sum_congr rfl fun t _ => congrFun (conv_comm _ _) m)

#print axioms conv_mon
#print axioms nonneg
#print axioms by_mag
#print axioms rearrange
#print axioms rearrange_abs
#print axioms conv_tau
#print axioms bundle_cost
end PrimeGap37.PreHit
end
