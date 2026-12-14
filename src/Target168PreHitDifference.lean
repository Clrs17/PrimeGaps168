import Target168PreHitBundle
import Target168PreFinePrice
/-! First crossing on the original tricolour key, last_solution §§1,5.
Only the crossed axis is expanded to a full pair of terminal slabs. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree SwitchStopping PreU
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 2000000
variable {x m A R j k : ℕ} {i : Owner} {T : Test} {s : TriKey}
variable {S a₁ a₂ f g : ℕ → ℝ} {V : Finset ℕ} {a l J : ℝ}

def block (S a₁ a₂ f : ℕ → ℝ) := conv (conv S f) (conv a₁ a₂)

def wall (x R : ℕ) (S a₁ a₂ : ℕ → ℝ) (V : Finset ℕ) (a l J : ℝ) (m : ℕ) :=
  block S a₁ a₂ (gateAxis V (hit x R a l J)) m -
    block S a₁ a₂ (spread x R V ((x:ℝ)^l) ((x:ℝ)^a/J)) m

theorem block_bound (hm : 0 < m) (hS : ∀ n, |S n| ≤ 1)
    (ha : ∀ n, 0 < n → |a₁ n| ≤ tau n) (hb : ∀ n, 0 < n → |a₂ n| ≤ tau n)
    (hf : ∀ n, 0 < n → |f n| ≤ tau n^3) : |block S a₁ a₂ f m| ≤ tau m^8 := by
  refine conv_tau (f:=conv S f) (g:=conv a₁ a₂) (p:=4) (q:=3) ?_ ?_ hm
  · exact fun _ h => conv_tau (f:=S) (p:=0) (fun n _ => by simpa using hS n) hf h
  exact fun _ h => conv_tau (f:=a₁) (g:=a₂) (p:=1) (q:=1)
    (fun _ h => by simpa using ha _ h) (fun _ h => by simpa using hb _ h) h

theorem wall_bound (hm : 0 < m) (hl : 2 ≤ Real.log x) (hS : ∀ n, |S n| ≤ 1)
    (ha : ∀ n, 0 < n → |a₁ n| ≤ tau n) (hb : ∀ n, 0 < n → |a₂ n| ≤ tau n)
    (R : ℕ) (V : Finset ℕ) (a l J : ℝ) :
    |wall x R S a₁ a₂ V a l J m| ≤ PreX.divisorWeight 12 (Real.log x) m := by
  have hh : ∀ n, 0 < n → |gateAxis V (hit x R a l J) n| ≤ tau n^3 := by
    intro n hn
    unfold gateAxis
    split
    · exact hit_bound hn x R a l J
    rw [abs_zero];exact pow_nonneg (Nat.cast_nonneg _) _
  refine (abs_sub _ _).trans ((add_le_add (block_bound hm hS ha hb hh)
    (block_bound hm hS ha hb (f:=spread x R V ((x:ℝ)^l) ((x:ℝ)^a/J))
      (fun _ h => spread_bound h _ _ _ _ _))).trans ?_)
  rw [←mul_two]
  change _ ≤ tau m^12 * Real.log x^12
  exact mul_le_mul (pow_le_pow_right₀ (show 1 ≤ tau m from PreX.tau_one hm) (by decide))
    (hl.trans (le_self_pow₀ (by linarith : 1 ≤ Real.log x) (by decide)))
    (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)

theorem wall_dvd (hm : m ∈ Icc 1 (2*x)) (hR : 4 ≤ R)
    (h : wall x R S a₁ a₂ V a l J m ≠ 0) : ∃ d : ℕ, d ∣ m ∧ near x R V d := by
  by_contra! hn
  apply h
  unfold wall block
  rw [sub_eq_zero,conv_comm S,conv_comm S,conv_assoc,conv_assoc (spread _ _ _ _ _)]
  refine sum_congr rfl fun d hd => ?_
  have hv := (Nat.mem_divisors.mp hd).1
  have hd' : d ∈ Icc 1 (2*x) := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
    (Nat.le_of_dvd (mem_Icc.mp hm).1 hv).trans (mem_Icc.mp hm).2⟩
  rw [spread_exact hR hd' (hn d hv)]
  rfl

#print axioms block_bound
#print axioms wall_bound
#print axioms wall_dvd
end PrimeGap37.PreHit
end
