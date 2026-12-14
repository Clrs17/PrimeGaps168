import Target168PreUXMarkSlot
import Target168PreUXAnchorScale

/-! The mark is piecewise affine in the marked prime exponent.
All its jumps come from a single physical threshold x^a. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughLabel (a lam zeta small alphaBeta)
open RoughInner (wt mass)
open ExtQ (factorProduct)
variable {k x R d p m : ℕ} {z t : ℝ} {D E : Finset ℕ}

def stable (k x : ℕ) (z t : ℝ) (D : Finset ℕ) :=
  ∀ E ⊆ D, z + mass x E < a k ↔ t + mass x E < a k

def slope (k : ℕ) := (alphaBeta[k-1]!).2 / (100:ℝ) / (5*a k-2)

theorem also_fixed (h : stable k x z t D) : also k x z D = also k x t D := by
  ext p
  simp only [also,mem_filter,h _ (erase_subset p D)]

theorem scalar_lip (h : stable k x z t D) :
    |markScalar k x z D - markScalar k x t D| ≤ |slope k| * |z-t| := by
  have hh : (∀ p ∈ D, z + mass x (D.erase p) < a k) ↔
      (∀ p ∈ D, t + mass x (D.erase p) < a k) :=
    forall_congr' fun p => forall_congr' fun _ => h _ (erase_subset p D)
  simp only [markScalar,hh]
  split_ifs <;> first
    | rw [sub_self,abs_zero]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    | rw [←abs_mul]; apply le_of_eq; congr 1; unfold lowScalar slope; ring

theorem slot_lip (h : stable k x z t d.primeFactors) :
    |slotMark k x z d - slotMark k x t d| ≤ |slope k| * |z-t| := by
  have he := h _ (Subset.refl _)
  simp only [slotMark,he,also_fixed h]
  split
  · rw [←mul_sub,abs_mul]
    refine le_trans ?_ (scalar_lip h)
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _)
  rw [sub_self,abs_zero]
  exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem representative_weight (hR : 4 ≤ R) (hl : 1 ≤ Real.log x) (hp : p ∈ Icc 1 (2*x)) :
    |wt x p-wt x (rep R x p)| ≤ 2/(R:ℝ) := by
  obtain ⟨h1,h2,h3⟩ := rep_bounds R hp
  have hg := (bin_rel hR h3.symm).2
  have h0 : (0:ℝ) < rep R x p := by exact_mod_cast h1
  have h0' : (rep R x p:ℝ) ≤ p := by exact_mod_cast h2
  have hlog := zero_lt_one.trans_le hl
  rw [wt,wt,←sub_div,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr (Real.log_le_log h0 h0')) hlog.le)]
  rw [←Real.log_div (h0.trans_le h0').ne' h0.ne']
  apply (div_le_self (Real.log_nonneg ((one_le_div h0).mpr h0')) hl).trans
  have h := Real.log_le_sub_one_of_pos (div_pos (h0.trans_le h0') h0)
  exact h.trans (by linarith [(div_le_iff₀ h0).mpr hg])

theorem product_gate (hx : 1 < x) (hp : 0 < p) (hs : Squarefree d)
    (he : E ⊆ d.primeFactors) :
    wt x p + mass x E < a k ↔ ((p*factorProduct E:ℕ):ℝ) < (x:ℝ)^a k := by
  have ht := sq_div hs (ExtQ.factorProduct_dvd hs he)
  have hl := RoughInner.actual_mass (x:=(x:ℝ)) ht
  rw [ExtQ.factorProduct_primeFactors he] at hl
  have h1 : (1:ℝ) < x := by exact_mod_cast hx
  have h2 : (0:ℝ) < p := by exact_mod_cast hp
  have h3 : (0:ℝ) < factorProduct E := by exact_mod_cast ExtQ.factorProduct_pos he
  rw [Nat.cast_mul,←Real.logb_lt_iff_lt_rpow h1 (mul_pos h2 h3),Real.logb,
    Real.log_mul h2.ne' h3.ne',add_div,hl,wt]

theorem gate_crossing (hx : 1 < x) (hR : 4 ≤ R) (hs : Squarefree d)
    (hp : p ∈ Icc 1 (2*x)) (hd : d*p ∣ m)
    (hn : ¬stable k x (wt x p) (wt x (rep R x p)) d.primeFactors) :
    ∃ f : ℕ, f ∣ m ∧ |(f:ℝ)-(x:ℝ)^a k| ≤ (2/(R:ℝ))*(x:ℝ)^a k := by
  unfold stable at hn
  obtain ⟨E,hE⟩ := not_forall.mp hn
  obtain ⟨he,hn⟩ := not_imp.mp hE
  obtain ⟨h1,h2,h3⟩ := rep_bounds R hp
  have hh := (bin_rel hR h3.symm).2
  rw [product_gate hx (mem_Icc.mp hp).1 hs he,product_gate hx h1 hs he] at hn
  have hm : ((rep R x p*factorProduct E:ℕ):ℝ) ≤ ((p*factorProduct E:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right _ h2)
  have ha : (x:ℝ)^a k ≤ ((p*factorProduct E:ℕ):ℝ) :=
    le_of_not_gt fun h => hn (iff_of_true h (hm.trans_lt h))
  have hb : ((rep R x p*factorProduct E:ℕ):ℝ) < (x:ℝ)^a k :=
    lt_of_not_ge fun h => hn (iff_of_false (not_lt.mpr ha) (not_lt.mpr h))
  refine ⟨p*factorProduct E,dvd_trans ?_ hd,?_⟩
  · rw [mul_comm]
    exact mul_dvd_mul_right (ExtQ.factorProduct_dvd hs he) _
  rw [abs_of_nonneg (sub_nonneg.mpr ha),Nat.cast_mul]
  rw [Nat.cast_mul] at hb
  have hg : (p:ℝ)*factorProduct E ≤ (1+2/(R:ℝ))*(x:ℝ)^a k := by
    refine (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb.le (by positivity)
  linarith

#print axioms slot_lip
#print axioms representative_weight
#print axioms product_gate
#print axioms gate_crossing
end PrimeGap37.PreUX
