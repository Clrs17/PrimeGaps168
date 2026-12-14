import Target168PreHitBundle
import Target168PreSBatchSupport
import Target168PreRowsHead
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

open PreRough PreDirect
variable {V : Finset ℕ} {S a₁ a₂ : ℕ → ℝ} {Y : ℝ}

theorem entries_count (e : ℕ) (h : 12 ≤ Real.log x) (hz : Z ≤ x) :
    ((entries x (resolution e x) V Z).card:ℝ) ≤ Real.log x^((e+4)*3) := by
  let R := resolution e x
  have hc : (cells Z R).card ≤ cap R x := by
    rw [←card_range (cap R x)]
    apply card_le_card
    intro b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    obtain ⟨h1,h2⟩ := mem_smallPrimes.mp hp
    have hp' : p ≤ x := by exact_mod_cast h2.le.trans hz
    exact mem_cap R (mem_Icc.mpr ⟨h1.pos,by omega⟩)
  have hpp : (pairs x R V).card ≤ cap R x*cap R x :=
    (card_le_card (filter_subset _ _)).trans_eq (by rw [card_product,card_range])
  have he : (entries x R V Z).card ≤ (cap R x)^3 := by
    rw [entries,card_product]
    exact (Nat.mul_le_mul hc hpp).trans_eq (by ring)
  rw [pow_mul]
  exact (Nat.cast_le.mpr he).trans (by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (resolution_size e h).2 _)

theorem pick_bound {t : Idx} (ht : t ∈ entries x R V Z) (hm : 0 < m) :
    |pick x R Z B t m| ≤ tau m^2 := by
  unfold pick axis
  split
  · have ho := single_le_sum (f:=fun p => |frozenHead start Z B R p m|)
      (fun _ _ => abs_nonneg _) (mem_product.mp ht).1
    exact (ho.trans (head_sum_bound zero_le_one hm (A:=start) (fun d _ => start_bound d)
      (dvd_refl _) Z B R)).trans_eq (by ring)
  rw [abs_zero]; exact sq_nonneg _

theorem tail_bound (x R : ℕ) (Z : ℝ) (t : Idx) (d : ℕ) :
    |tail x R Z t d| ≤ 1 := by
  unfold tail axis frozenAfter
  split_ifs <;> norm_num

theorem sides_bound {t : Idx} (hL : 1 ≤ Real.log x) (ht : t ∈ entries x R V Z)
    (hS : ∀ n, |S n| ≤ 1) (ha : ∀ n, 0 < n → |a₁ n| ≤ tau n) :
    bounded x 3 (conv (tail x R Z t) a₁) ∧ bounded x 3 (conv S (pick x R Z B t)) := by
  constructor
  · intro d hd
    have hu := conv_tau (f:=tail x R Z t) (g:=a₁) (p:=0) (q:=1)
      (fun n _ => by simpa only [pow_zero] using tail_bound x R Z t n)
      (fun n h => by simpa only [pow_one] using ha n h) hd
    exact hu.trans ((pow_le_pow_right₀ (show 1 ≤ tau d from PreX.tau_one hd)
      (by decide : 0+1+1 ≤ 3)).trans (le_mul_of_one_le_right
        (pow_nonneg (Nat.cast_nonneg _) _) (one_le_pow₀ hL)))
  intro d hd
  have hu := conv_tau (f:=S) (g:=pick x R Z B t) (p:=0) (q:=2)
    (fun n _ => by simpa only [pow_zero] using hS n) (fun _ h => pick_bound ht h) hd
  exact hu.trans (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) _) (one_le_pow₀ hL))

theorem batch_eq (x R : ℕ) (V : Finset ℕ) (Z B : ℝ) (S a b : ℕ → ℝ) :
    conv (conv S (spread x R V Z B)) (conv a b) =
      fun m => ∑ t ∈ entries x R V Z,
        conv (conv (conv S (pick x R Z B t)) a) (conv (tail x R Z t) b) m := by
  rw [spread_eq,conv_comm S,conv_sum_left,conv_sum_left]
  funext m
  refine sum_congr rfl fun t _ => ?_
  rw [conv_comm _ S,group_heads]

#print axioms entries_count
#print axioms pick_bound
#print axioms tail_bound
#print axioms sides_bound
#print axioms batch_eq
end PrimeGap37.PreHit
end
