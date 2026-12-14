import Target168PreRowsPhysical
import Target168PreRowsDyadScale
/-! The single-shell bound with no threshold depending on the shell,
the moduli or the labels. -/
noncomputable section
open Finset Filter
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT ExtV PreShared PreRegular
variable {H u s l m : ℝ} {Y : Physical}
  (S : SixthSelection Y H u s l m (lossD H l)) (a : Packet) {n N : ℕ}
set_option maxHeartbeats 3300000

theorem size_in_x (hq : Y.q ≤ 1) :
    2*(Y.x:ℝ)^uExp S a ≤ (Y.x:ℝ)^2 ∧ 2*(Y.x:ℝ)^wExp S a ≤ (Y.x:ℝ)^2 := by
  have hQ := Nat.pos_of_ne_zero Y.squarefree.ne_zero
  have h₁ : (Y.Q:ℝ) ≤ Y.x := by
    rw [← index_rpow Y hQ]
    exact (Real.rpow_le_rpow_of_exponent_le (base_gt_one Y).le hq).trans_eq (Real.rpow_one _)
  have t {b : ℕ} (hb : b ∣ Y.Q) : 2*(b:ℝ) ≤ (Y.x:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast Y.hx) ((Nat.cast_le.mpr (Nat.le_of_dvd hQ hb)).trans h₁)
      (by positivity) (by positivity)
  have h := tv_scales S a
  rw [h.2.1,h.2.2.1]
  rw [← Leg.product S a.h a.partner] at t
  exact ⟨t (dvd_mul_left _ _),t ((dvd_mul_left _ _).trans (dvd_mul_right _ _))⟩

theorem uniform_tail {B η : ℝ} (hb : 0 ≤ B) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, ∀ n : ℕ,
      Uniform (remote x n) 2 B ((remote x n:ℝ)^(η/100)) ((remote x n)^24) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (uniform (by norm_num : (0:ℝ)<2) hb hη 24)
  exact eventually_atTop.2 ⟨N,fun x hx n => hN _ (hx.trans (remote_ge x n))⟩

variable {ι : Type*} {I : Finset ι} {σ : ι → ActualSample S a}
  {ρ : ∀ i, UnitAt (modulus (σ i))} {τ : ∀ i, UnitAt (modulus (reverse (σ i)))}
  {j : Coherent} {α : ℕ → ℂ} {f : Fin N → ℕ}

abbrev Source (I : Finset ι) (σ : ι → ActualSample S a)
    (ρ : ∀ i, UnitAt (modulus (σ i))) (τ : ∀ i, UnitAt (modulus (reverse (σ i))))
    (j : Coherent) (α : ℕ → ℂ) (f : Fin N → ℕ) (L B P Q : ℝ) :=
  PhysicalRows I σ ρ τ j α f ((Y.x:ℝ)^vExp S a) ((Y.x:ℝ)^uExp S a)
    (Czero S a) ((Y.x:ℝ)^wExp S a) ((Y.x:ℝ)^m) Y.x 2 L B P Q

abbrev moved (I : Finset ι) (σ : ι → ActualSample S a)
    (ρ : ∀ i, UnitAt (modulus (σ i))) (τ : ∀ i, UnitAt (modulus (reverse (σ i))))
    (j : Coherent) (α : ℕ → ℂ) (f : Fin N → ℕ) :=
  shellContribution S a I σ (first (a.h.b Y) (gNat S a).val α f σ ρ)
    (second (a.h.b Y) α f σ τ) (sharedL (gNat S a) (Leg.e S a.h a.partner a.c) j f)

variable {L B P Q η : ℝ}

theorem remote_paid (A : Source S a I σ ρ τ j α f L B P Q)
    (h : ∀ i ∈ I, lifted S a (σ i)) (hg : MicroGap H l) (hm : 0 ≤ m)
    (hq : Y.q ≤ l+0.000004) (hu : m ≤ u+micro) (hw : RoughContinuous.Shape H u s)
    (hq1 : Y.q ≤ 1) (hm1 : m ≤ 1) (hd : dyadic ((Y.x:ℝ)^Leg.logK S a.h a.partner) a.C n)
    (hk : Leg.logK S a.h a.partner ≤ 5) (hη : 0 < η)
    (ht : Uniform (remote Y.x n) 2 B ((remote Y.x n:ℝ)^(η/100)) ((remote Y.x n)^24))
    (hL : L ≤ (Y.x:ℝ)^(η/100)) (hP : P ≤ (Y.x:ℝ)^(η/100)) (hQ : Q ≤ (Y.x:ℝ)^(η/100)) :
    moved S a I σ ρ τ j α f ≤
      (Y.x:ℝ)^(-saving - RoughPeel.paid (datum S a).A (datum S a).B (datum S a).P
        (datum S a).G (datum S a).E (datum S a).Es (datum S a).z + η*(1+|(datum S a).z|)) := by
  have hx := (base_gt_one Y).le
  have hy : (Y.x:ℝ) ≤ remote Y.x n := by exact_mod_cast remote_ge _ _
  have h' := Real.rpow_le_rpow (Nat.cast_nonneg Y.x) hy (by positivity : 0 ≤ η/100)
  have ht1 := (Real.one_le_rpow hx (by positivity)).trans h'
  have hs := size_in_x S a hq1
  have hs' : (Y.x:ℝ)^2 ≤ (remote Y.x n:ℝ)^6 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg Y.x) hy _).trans
      (pow_le_pow_right₀ (hx.trans hy) (by decide))
  have hI := physical_inputs A (Leg.g_pos S a.h a.partner) (Leg.e_pos S a.h a.partner a.c)
    (by norm_num) hx hy ht1 (hL.trans h') (by simpa using hs.1) (by simpa using hs.2)
    (hs.1.trans hs') (remote_c S a hd hk) ht
  have cap := ht.all _ _ _ (Real.one_le_rpow hx hm)
    (((Real.rpow_le_rpow_of_exponent_le hx hm1).trans_eq (Real.rpow_one _)).trans hy)
    (hP.trans h') (hQ.trans h')
  apply single_paid S a hI h hg hm hq hu hw (by positivity)
  exact threshold (base_pos Y) (by positivity) (by rw [← remote_power S a hd η]; exact cap)
    ht1 hI.hT A.hP A.hQ

end PrimeGap37.PreMoving
end
