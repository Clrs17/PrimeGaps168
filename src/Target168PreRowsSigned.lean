import Target168PreRowsNonzero
/-! Second Poisson, fixed ordered triple and physical band.
We keep the actual complex outer coefficients until the final triangle
inequality. Absolute convergence over all nonzero c follows simultaneously. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT PreRegular PreShared ExtV ExtVRows
variable {H u s l m η : ℝ} {N : ℕ} {t : PreDiv.Triple} {L B P Q D : ℝ}
  {S : Finset ℕ} {R : ℕ → Finset ℕ}
  {α : ℕ → ℂ} {f : Fin N → ℕ}
  {Z : Physical}
set_option maxHeartbeats 4000000

def period (d : Raw) : ℝ :=
  ((d.r/(pair d).1:ℕ):ℝ)*((d.r'/(pair d).1:ℕ):ℝ)*((d.s:ℝ)*(pair d).1)

def signed (d : Raw) (b : ℕ) (j : Coherent) (α : ℕ → ℂ) (f : Fin N → ℕ)
    (β : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ) : ℂ :=
  if h : ∃ a : Sample (pair d).1 (pair d).2, Reads d a then
    (outer h.choose:ℂ) *
      (β d.r d.s * star (β d.r' d.s) * (ψ ((d.c:ℝ)/period d)/(period d:ℂ))) *
      both h.choose b j α f
  else 0

def nonzeroTerm (S : Finset ℕ) (R : ℕ → Finset ℕ) (b : ℕ) (j : Coherent)
    (α : ℕ → ℂ) (f : Fin N → ℕ) (β : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ) :=
  ∑' d : Raw, if within S R d then signed d b j α f β ψ else 0

theorem reads_weight {d : Raw} {a : Sample (pair d).1 (pair d).2}
    (h : Reads d a) (Hb : ℝ) :
    0 < period d ∧ poissonWeight (d.c.natAbs:ℝ) (period d/Hb) = originalWeight Hb a := by
  have hw := Nat.pos_of_ne_zero a.sq.ne_zero
  have hg : 0 < (pair d).1 := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hw
  have h₁ : d.r/(pair d).1 = a.u.val :=
    (congrArg (fun r => r / (pair d).1) h.u.symm).trans (Nat.mul_div_cancel_left _ hg)
  have h₂ : d.r'/(pair d).1 = a.v.val :=
    (congrArg (fun r => r / (pair d).1) h.v.symm).trans (Nat.mul_div_cancel_left _ hg)
  have hc : d.c.natAbs = (pair d).2*a.c₀.natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs h.c.symm
  rw [period,h₁,h₂,← h.s,hc,Nat.cast_mul]
  exact ⟨mul_pos (mul_pos (Nat.cast_pos.mpr a.u.property) (Nat.cast_pos.mpr a.v.property))
    (mul_pos (Nat.cast_pos.mpr a.s.property) (Nat.cast_pos.mpr hg)),rfl⟩

theorem signed_cost (d : Raw) (b : ℕ) (j : Coherent) (α : ℕ → ℂ) (f : Fin N → ℕ)
    (β : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ) {Hb : ℝ} (hD : 0 ≤ D)
    (hr : ‖β d.r d.s‖ ≤ D) (hv : ‖β d.r' d.s‖ ≤ D)
    (hψ : ‖ψ ((d.c:ℝ)/period d)‖/period d ≤
      D * poissonWeight (d.c.natAbs:ℝ) (period d/Hb)) :
    ‖signed d b j α f β ψ‖ ≤ D^3 * originalTerm d Hb b j α f := by
  rw [signed,originalTerm]
  split
  next h =>
    obtain ⟨hp,he⟩ := reads_weight h.choose_spec Hb
    have ho : 0 ≤ outer h.choose := by unfold outer; positivity
    rw [he] at hψ
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ho,
      norm_mul,norm_mul,norm_star,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    have h' := mul_le_mul (mul_le_mul hr hv (norm_nonneg _) hD) hψ
      (div_nonneg (norm_nonneg _) hp.le) (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' ho)
      (norm_nonneg _)).trans_eq (by ring)
  next => simp

theorem signed_summable (F : PreDiv.Linked Z.x H u s l m t S R) (h : Minimum Z t S R)
    (j : Coherent) (a : Literature Z.x m α f L B P Q)
    (hc : Common Z.x H u s l m L B P Q η)
    (hp : PreDiv.P t ≤ Z.x^4) (hl : l+0.000004 ≤ 1)
    (β : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ) (hD : 0 ≤ D)
    (hβ : ∀ v ∈ S, ∀ r ∈ R v, ‖β r v‖ ≤ D)
    (hψ : ∀ d : Raw, within S R d → ‖ψ ((d.c:ℝ)/period d)‖/period d ≤
      D * poissonWeight (d.c.natAbs:ℝ) (period d/commonHb Z m t)) :
    let Fd := fun d : Raw => if within S R d then signed d (PreDiv.b t) j α f β ψ else 0
    Summable (fun d => ‖Fd d‖) ∧
      commonPref Z m t ^ 2 * ‖∑' d, Fd d‖ ≤
      D^3 * (1024 * ((Z.x:ℝ)^(-saving+η)*PreDiv.fee t)^2 * geoFee Z.x) := by
  intro Fd
  let K := D^3 * (1024 * ((Z.x:ℝ)^(-saving+η)*PreDiv.fee t)^2 * geoFee Z.x)
  have hz : 0 < commonPref Z m t := by
    rw [commonPref,prefactor_eq (base_pos Z)]
    exact Real.rpow_pos_of_pos (base_pos Z) _
  have hf (J : Finset Raw) : ∑ d ∈ J, ‖Fd d‖ ≤ K/(commonPref Z m t)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    have he : (∑ d ∈ J, ‖Fd d‖) = ∑ d ∈ J.filter (within S R),
        ‖signed d (PreDiv.b t) j α f β ψ‖ := by
      rw [sum_filter]
      exact sum_congr rfl fun d _ => by simp only [Fd];split <;> simp
    rw [he]
    have h₁ := raw_total F h (J:=J.filter (within S R)) (fun _ hd => (mem_filter.mp hd).2)
      j a hc hp hl
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hD 3))
    rw [mul_left_comm,mul_sum,mul_sum,mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hd' := (mem_filter.mp hd).2
    exact mul_le_mul_of_nonneg_left (signed_cost d _ _ _ _ _ _ hD
      (hβ d.s hd'.1 d.r hd'.2.1) (hβ d.s hd'.1 d.r' hd'.2.2.1) (hψ d hd')) (sq_nonneg _)
  have hs := summable_of_sum_le (f:=fun d => ‖Fd d‖) (fun _ => norm_nonneg _) hf
  refine ⟨hs,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < (commonPref Z m t)^2)).mp
    ((norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hf))

theorem nonzero_linked (F : PreDiv.Linked Z.x H u s l m t S R) (h : Minimum Z t S R)
    (j : Coherent) (a : Literature Z.x m α f L B P Q)
    (hc : Common Z.x H u s l m L B P Q η)
    (hp : PreDiv.P t ≤ Z.x^4) (hl : l+0.000004 ≤ 1)
    (β : ℕ → ℕ → ℂ) (ψ : ℝ → ℂ) (hD : 0 ≤ D)
    (hβ : ∀ v ∈ S, ∀ r ∈ R v, ‖β r v‖ ≤ D)
    (hψ : ∀ d : Raw, within S R d → ‖ψ ((d.c:ℝ)/period d)‖/period d ≤
      D * poissonWeight (d.c.natAbs:ℝ) (period d/commonHb Z m t)) :
    rowContribution Z.x Z.q m (Z.index (PreDiv.A t)) (Z.index (PreDiv.b t))
      (Z.index (PreDiv.P t)) truncEps ‖nonzeroTerm S R (PreDiv.b t) j α f β ψ‖ ≤
      Real.sqrt (D^3) * (32 * ((Z.x:ℝ)^(-saving+η)*PreDiv.fee t) * Real.sqrt (geoFee Z.x)) := by
  have h' := Real.sqrt_le_sqrt (signed_summable F h j a hc hp hl β ψ hD hβ hψ).2
  have hz : 0 ≤ commonPref Z m t := by
    rw [commonPref,prefactor_eq (base_pos Z)]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hz,Real.sqrt_mul (pow_nonneg hD 3),
    Real.sqrt_mul (by positivity : 0 ≤ 1024 * ((Z.x:ℝ)^(-saving+η)*PreDiv.fee t)^2),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1024),Real.sqrt_sq (by unfold PreDiv.fee; positivity),
    show Real.sqrt 1024 = 32 by norm_num] at h'
  exact h'

end PrimeGap37.PreMoving
end
