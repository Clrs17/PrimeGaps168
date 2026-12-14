import Target168PreUXDelta
import Target168PreUXStable

/-! Nonexceptional integers compare to any compatible actual witness.
The tested divisor belongs to the original integer even if the
witness chosen on the box is different. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open ExtQ (factorProduct)
variable {x R p q m r : ℕ} {F D : Finset ℕ} {e : ℕ ↪ ℕ} {t : ℝ}

def onGate (x R m : ℕ) : Prop :=
  ∃ t ∈ faces, ∃ d : ℕ, d ∣ m ∧ |(d:ℝ)-(x:ℝ)^t| ≤ 44/(R:ℝ)*(x:ℝ)^t

theorem power_budget (hR : 44 ≤ R) (hr : r ≤ 11) :
    (1+2/(R:ℝ))^r ≤ 1+44/(R:ℝ) := by
  let z := 2/(R:ℝ)
  have hz : 0 ≤ z := by unfold z; positivity
  have hR1 : (44:ℝ) ≤ R := by exact_mod_cast hR
  have ht : 22*z ≤ 1 := by unfold z; rw [←mul_div_assoc,div_le_iff₀ (by linarith)]; linarith
  have hh : (1+z)^r ≤ 1+2*(r:ℝ)*z := by
    induction r with
    | zero => simp
    | succ n ih =>
      have h1 : (n:ℝ) ≤ 11 := by exact_mod_cast (show n ≤ 11 by omega)
      have h2 : 2*(n:ℝ)*z ≤ 1 :=
        (mul_le_mul_of_nonneg_right (show 2*(n:ℝ) ≤ 22 by linarith) hz).trans ht
      rw [pow_succ,Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity : 0 ≤ 1+z)).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right h2 hz]
  refine hh.trans ?_
  have hr1 : (r:ℝ) ≤ 11 := by exact_mod_cast hr
  rw [show 44/(R:ℝ) = 22*z by unfold z; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hz) _

theorem matched_upper (hR : 44 ≤ R) (hr : D.card ≤ 11) (f g : ℕ → ℕ)
    (h : ∀ p ∈ D, bin R (f p) = bin R (g p)) :
    (∏ p ∈ D, (f p:ℝ)) ≤ (1+44/(R:ℝ))*(∏ p ∈ D, (g p:ℝ)) := by
  calc
    _ ≤ ∏ p ∈ D, ((1+2/(R:ℝ))*(g p:ℝ)) := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun p hp => (bin_rel (by omega) (h p hp)).2)
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const]
      exact mul_le_mul_of_nonneg_right (power_budget hR hr)
        (prod_nonneg fun _ _ => Nat.cast_nonneg _)

theorem gate_two_sides {d d' Y c : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ Y)
    (hu : d ≤ (1+c)*d') (hv : d' ≤ (1+c)*d) (hf : ¬|d-Y| ≤ c*Y) :
    (d < Y ↔ d' < Y) ∧ (Y < d ↔ Y < d') := by
  have hz : 0 ≤ c*Y := mul_nonneg hc hy
  have ha := lt_of_not_ge hf
  rw [lt_abs] at ha
  rcases ha with h|h
  · have h1 : Y < d := by linarith
    have h2 : Y < d' := by
      by_contra! he
      linarith [mul_le_mul_of_nonneg_left he hc]
    exact ⟨iff_of_false h1.not_gt h2.not_gt,iff_of_true h1 h2⟩
  have h1 : d < Y := by linarith
  have h2 : d' < Y := by linarith [mul_le_mul_of_nonneg_left h1.le hc]
  exact ⟨iff_of_true h1 h2,iff_of_false h1.not_gt h2.not_gt⟩

theorem mass_physical {F : Finset ℕ} (hp : ∀ p ∈ F, 0 < p) (x : ℕ) :
    mass x F = Real.logb x (factorProduct F) := by
  rw [mass,Real.logb,ExtQ.factorProduct,Nat.cast_prod,
    Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne'),sum_div]
  rfl

theorem band_test (hx : 1 < x) (hR : 44 ≤ R) (h : ¬onGate x R m)
    (hp : ∀ p ∈ D, 0 < p ∧ 0 < e p ∧ bin R (e p) = bin R p)
    (hd : factorProduct D ∣ m) (hc : D.card ≤ 11) (ht : t ∈ faces) :
    (mass x D < t ↔ mass x (D.map e) < t) ∧ (t < mass x D ↔ t < mass x (D.map e)) := by
  have h1 (p : ℕ) (h : p ∈ D) := (hp p h).1
  have h2 : ∀ p ∈ D.map e, 0 < p := all_map.mpr fun p hp' => (hp p hp').2.1
  have hf : ¬ |(factorProduct D:ℝ)-(x:ℝ)^t| ≤ 44/(R:ℝ)*(x:ℝ)^t :=
    fun hh => h ⟨t,ht,_,hd,hh⟩
  have hu : (factorProduct D:ℝ) ≤ (1+44/(R:ℝ))*(factorProduct (D.map e):ℝ) := by
    simp only [ExtQ.factorProduct,Nat.cast_prod,prod_map]
    exact matched_upper hR hc id e fun p h => (hp p h).2.2.symm
  have hv : (factorProduct (D.map e):ℝ) ≤ (1+44/(R:ℝ))*(factorProduct D:ℝ) := by
    simp only [ExtQ.factorProduct,Nat.cast_prod,prod_map]
    exact matched_upper hR hc e id fun p h => (hp p h).2.2
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have h3 : 0 < (factorProduct D:ℝ) := by exact_mod_cast (prod_pos h1 : 0 < factorProduct D)
  have h4 : 0 < (factorProduct (D.map e):ℝ) := by
    exact_mod_cast (prod_pos h2 : 0 < factorProduct (D.map e))
  rw [mass_physical h1,mass_physical h2,Real.logb_lt_iff_lt_rpow hx1 h3,
    Real.logb_lt_iff_lt_rpow hx1 h4,Real.lt_logb_iff_rpow_lt hx1 h3,
    Real.lt_logb_iff_rpow_lt hx1 h4]
  exact gate_two_sides (by positivity) (by positivity) hu hv hf

theorem wt_range (hx : 1 < x) (hp : p ∈ Icc 1 (2*x)) : |wt x p| ≤ 2 := by
  have h1 : (1:ℝ) < x := by exact_mod_cast hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hp
  have h2 : (1:ℝ) ≤ p := by exact_mod_cast hl
  have hp0 := zero_lt_one.trans_le h2
  rw [wt,abs_of_nonneg (div_nonneg (Real.log_nonneg h2) (Real.log_pos h1).le)]
  exact (Real.logb_le_iff_le_rpow h1 hp0).mpr (by
    rw [Real.rpow_two]
    exact_mod_cast (hu.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hx)))

theorem gate_match (hx : 1 < x) (hL : 1 ≤ Real.log x) (hR : 44 ≤ R)
    (hf : ¬onGate x R m) (hc : F.card ≤ 11) (hd : factorProduct F ∣ m)
    (hs : ∀ p ∈ F, p ∈ Icc 1 (2*x) ∧ e p ∈ Icc 1 (2*x) ∧ bin R (e p) = bin R p) :
    SameFaces x (2/(R:ℝ)) e F := by
  have hh (D : Finset ℕ) (hD : D ⊆ F) (t : ℝ) (ht : t ∈ faces) :=
    band_test (e:=e) (D:=D) hx hR hf (fun p hp => ⟨(mem_Icc.mp (hs _ (hD hp)).1).1,
      (mem_Icc.mp (hs _ (hD hp)).2.1).1,(hs _ (hD hp)).2.2⟩)
      (dvd_trans (prod_dvd_prod_of_subset D F id hD) hd) ((card_le_card hD).trans hc) ht
  refine ⟨by positivity,hc,?_,fun D hD t ht => (hh D hD t ht).1,
    fun D hD t ht => (hh D hD t ht).2⟩
  intro p hp
  obtain ⟨h1,h2,h3⟩ := hs p hp
  refine ⟨wt_range hx h1,wt_range hx h2,?_⟩
  have he : rep R x (e p) = rep R x p := by rw [rep,h3]; rfl
  have hg := representative_weight (R:=R) (by omega) hL h2
  rw [he] at hg
  exact (abs_sub_le _ (wt x (rep R x p)) _).trans (by
    rw [abs_sub_comm _ (wt x (e p)),two_mul]
    exact add_le_add (representative_weight (by omega) hL h1) hg)

#print axioms power_budget
#print axioms gate_two_sides
#print axioms band_test
#print axioms gate_match
end PrimeGap37.PreUX
