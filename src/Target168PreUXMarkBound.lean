import Target168PreUXMarkSlot
import Target168PreUXAnchors

/-! Uniform constants for freezing the single distinguished prime and
for the exact marked average before the first crossing. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughLabel (a lam zeta small)
open RoughInner (wt mass)
variable {x k d p m R : ℕ} {z : ℝ}

theorem slot_cap (hk : k < 18) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ), 1 < x → ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ d,
      |slotMark k x z d| ≤ C := by
  obtain ⟨U,hU,hu⟩ := GateAuditCenter.interval_bound (lowScalar k)
    (by unfold lowScalar; fun_prop)
  let V := ∑ j ∈ range 9, |RoughLabel.coeff k j|
  have hV : 0 ≤ V := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨U+V,by positivity,fun x hx z hz d => ?_⟩
  rw [slotMark]
  split
  next h =>
    rw [abs_mul]
    have h1 : 1 ≤ (((also k x z d.primeFactors).card+1:ℕ):ℝ) := by
      exact_mod_cast Nat.succ_pos _
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ h1)).trans ?_
    rw [markScalar]
    split_ifs with _ h3 h4
    · have h0 : 0 ≤ mass x d.primeFactors :=
        sum_nonneg fun _ hp => (RoughInner.wt_pos (by exact_mod_cast hx) hp).le
      have hm : mass x d.primeFactors < a k := h.2.2.1
      exact (hu _ ⟨add_nonneg hz.1 h0,by linarith [hz.2,(ExtQ.a_bounds hk).2]⟩).trans
        (le_add_of_nonneg_right hV)
    · rw [abs_zero]; positivity
    · refine le_trans ?_ (le_add_of_nonneg_left hU.le)
      exact single_le_sum (f:=fun j => |RoughLabel.coeff k j|) (fun _ _ => abs_nonneg _)
        (mem_range.mpr (by omega : d.primeFactors.card+1+3 < 9))
    rw [abs_zero]; positivity
  rw [abs_zero]; positivity

theorem prime_weights (hx : 1 < x) (hk : k < 18) (hp : p ∈ marks k x) (R : ℕ) :
    wt x p ∈ Set.Icc (0:ℝ) 1 ∧ wt x (rep R x p) ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h,hpr,_,hz⟩ := mem_filter.mp hp
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hl := Real.log_pos hx1
  have hu := hz.trans (ExtQ.zeta_bounds hk).2.2
  have h0 : (1:ℝ) ≤ rep R x p := by exact_mod_cast (rep_bounds R h).1
  have h1 : (rep R x p:ℝ) ≤ p := by exact_mod_cast (rep_bounds R h).2.1
  have h2 : 0 ≤ wt x (rep R x p) := div_nonneg (Real.log_nonneg h0) hl.le
  have h3 : wt x (rep R x p) ≤ wt x p :=
    div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le h0) h1) hl.le
  exact ⟨⟨h2.trans h3,hu.le⟩,h2,h3.trans hu.le⟩

theorem slot_support (hx : 1 < x) (h : slotMark k x z d ≠ 0) :
    Squarefree d ∧ ExtQ.rough k x d ∧ (d:ℝ) < (x:ℝ)^a k := by
  unfold slotMark at h
  split at h
  next hh => exact ⟨hh.1,hh.2.1,mass_lt hx hh.1 hh.2.2.1⟩
  exact (h rfl).elim

def markPanel (k x : ℕ) (A : ℕ → ℕ → ℝ) (m : ℕ) :=
  ∑ p ∈ marks k x, if p ∣ m then conv (A p) (ExtQ.phi k x) (m/p) else 0

def frozenMark (k x R : ℕ) := markPanel k x (fun p => slotMark k x (wt x (rep R x p)))

theorem mark_panel (hk : 1 ≤ k) (hx : 1 < x) (hm : 0 < m) (hu : m ≤ 2*x) :
    conv (qMark k x) (ExtQ.phi k x) m = markPanel k x (markJ k x) m := by
  rw [mark_stop hk hx hm hu,markPanel]
  refine sum_congr rfl fun p _ => ?_
  split
  · exact ((quotient_conv _ x hx (lam k) _).trans
      (collect _ (fun _ h => (mark_j_range hx h).2.2.2.2.2) _)).symm
  rfl

theorem frozen_mark_stop (k x R m : ℕ) (hx : 1 < x) :
    frozenMark k x R m =
    ∑ p ∈ marks k x, if p ∣ m then
      stopped (slotMark k x (wt x (rep R x p))) ((x:ℝ)^lam k) ((x:ℝ)^a k) (m/p)
    else 0 := by
  unfold frozenMark markPanel
  refine sum_congr rfl fun p _ => ?_
  split
  · exact (quotient_conv _ x hx (lam k) _).trans
      (collect _ (fun _ h => (slot_support hx h).2.2) _)
  rfl

#print axioms slot_cap
#print axioms prime_weights
#print axioms slot_support
#print axioms mark_panel
#print axioms frozen_mark_stop
end PrimeGap37.PreUX
