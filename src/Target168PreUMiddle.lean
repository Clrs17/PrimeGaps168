import Target168PreUBOne

/-! 186:50737,109368,130554; 168 rough_inverse §6.
The same common a, same cut and same divisor weight as in low_separated. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreU
open ExtT Helmert GateAuditFrozen RoughChoice
open GateAuditCenter (Test)
open UnifiedError (discrepancy)

variable {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {k s : ℕ} {c C W ω δ σ : ℝ}

set_option maxHeartbeats 900000 in
theorem weighted_b1 (u : EitherEighth active M N α β c C W k s)
    (hs : BOneSize active N σ)
    (hω : 0<ω) (hδ : 0<δ) (hσ : 0<σ)
    (hI : 54*ω + 15*δ + 5*σ < 1) (hII : 68*ω + 14*δ < 1)
    (J : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ∀ a : ℕ, a.Coprime (∏ p ∈ P, p) →
      ∀ S : Finset ℕ, S ⊆ denseLevels x (1/2+2*ω) δ P →
      (∑ q ∈ S, (q.divisors.card:ℝ)^J *
        ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) q a‖) ≤
        K*x/(Real.log x)^A := by
  have hC : 1 ≤ C^3 := one_le_pow₀ u.upper
  obtain ⟨E,G,hG,growth⟩ := weighted_fullDiscrepancy_positiveSupport_log_growth
    (1/2+2*ω) (by positivity) (by linarith) (2*k+1) (2*J) ((2*k:ℕ):ℝ) (C^3) hC
  obtain ⟨D,hD,hbv⟩ := dense_b1 u hs hω hδ hσ hI hII (2*A+E) (by positivity)
  refine ⟨D + (G*W^2+1),by positivity,?_⟩
  filter_upwards [hbv,u.data,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Real.exp 1))]
      with x hv hdata hx
  intro i hi P hp a ha S hS
  have hx1 : (1:ℝ) < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  let f := finiteConvolution (α x i) (β x i)
  have hsmall : (∑ q ∈ S, ‖fullDiscrepancy f q a‖) ≤ D*x/(Real.log x)^(2*A+E) :=
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)).trans (hv i hi P hp a ha)
  have hd := masked_growth_data hx1.le u.lower u.upper u.bound (hdata i hi) 1
  have he : f.filter (fun t => t.Coprime 1) = f := by ext; simp
  rw [he] at hd
  have sub : S ⊆ Icc 1 ⌊(x:ℝ)^(1/2+2*ω)⌋₊ := fun _ h => (mem_filter.mp (hS h)).1
  have hg := growth x hx (W^2) (sq_nonneg W) S sub (fun _ => a)
    (fun q h => ha.of_dvd_right (mem_filter.mp (hS h)).2.1) f hd.1 hd.2
  have hlarge : (∑ q ∈ S, (q.divisors.card:ℝ)^(2*J) * ‖fullDiscrepancy f q a‖) ≤
      (G*W^2+1) * x * (Real.log x)^E :=
    hg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx0.le) (by positivity))
  exact sum_divisor_weighted_log_saving_of_two_bounds S J
    (fun q => ‖fullDiscrepancy f q a‖) (fun _ _ => norm_nonneg _)
    x (Real.log x) A D (G*W^2+1) E hx0.le hl hD (by positivity) hsmall hlarge

open RoughSchedule (Row read grid)

def actualRow : Test → Row
  | .inner _ _ | .last _ => (524960,400000,100010,345000,268730)
  | .single b => grid[b]!

theorem actualRow_spec {T : Test} {j l : ℕ} (h : ExtY.Legal T j l) :
    actualRow T ∈ grid ∧ PreFRO.rowHeight T = read (actualRow T).1 := by
  cases T with
  | inner | last => exact ⟨by simp [actualRow,grid],by norm_num [PreFRO.rowHeight,actualRow,RoughSchedule.read]⟩
  | single b =>
    have hb : b < 18 := h.2.2.2.1
    have hb' : b < grid.length := hb
    refine ⟨?_,rfl⟩
    rw [actualRow,getElem!_pos grid b hb']
    exact List.getElem_mem hb'

theorem microgap_of_read {r : Row} (hr : r ∈ grid) {z : ℕ} (hh : read z ≤ 0.515) :
    MicroGap (read r.1) (read z) := by
  have hh' := (RoughSchedule.valid_grid r hr).1
  have hle : z ≤ r.1 := by
    unfold RoughSchedule.read at hh hh'
    exact_mod_cast (show (z:ℝ) ≤ r.1 by linarith)
  refine ⟨r.1-z,?_⟩
  rw [Nat.cast_sub hle]
  unfold RoughSchedule.read micro
  ring

theorem b1_parameters {r : Row} (hr : r ∈ grid) {z : ℕ}
    (hl : 0.499986 ≤ read z) (hh : read z ≤ 0.515) :
    0 < b1Omega (read z) ∧ 0 < b1Delta (read r.1) (read z) ∧
    0 < b1Sigma0 (read r.2.1) ∧
    54*b1Omega (read z)+15*b1Delta (read r.1) (read z)+5*b1Sigma0 (read r.2.1) < 1 ∧
    68*b1Omega (read z)+14*b1Delta (read r.1) (read z) < 1 := by
  have ho := RoughSchedule.valid_grid r hr
  have hg := microgap_of_read hr hh
  obtain ⟨⟨hi,hii⟩,_,hs,_⟩ := b1_smooth_parameters ho hl hh (by linarith [hg.nonneg])
  have hpos := lossD_nonneg _ _ hg
  have ht : 0.500001 ≤ b1T (read z) := le_max_left _ _
  refine ⟨?_,?_,hs,?_,?_⟩ <;>
    simp only [b1Omega,b1Delta,b1Theta,b1Sigma0,micro] <;> linarith

theorem middle_separated {r : Row} (hr : r ∈ grid) {z : ℕ}
    (hl : 0.499986 ≤ read z) (hh : read z ≤ 0.515)
    (u : EitherEighth active M N α β c C W k s)
    (hs : BOneSize active N (b1Sigma0 (read r.2.1))) (κ : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (T : Test) (i : Box.Owner) (j l : ℕ), ExtY.Legal T j l → actualRow T = r →
      ∀ col : ExtY.Colour x (Mass.W H x) i, ∀ a, ExtY.Projects (root x) col a →
      ∀ b, active x b → ∀ (window : Finset ℕ) (g : ℕ → ℝ),
        (∀ n, finiteConvolution (α x b) (β x b) n =
          if n ∈ window then (g n : ℂ) else 0) →
        (∑ q ∈ middleModuli i j l x (read z), PreX.weight q * |discrepancy window g q a|) ≤
          D*x/(Real.log x)^(39+κ) := by
  obtain ⟨hω,hδ,hσ,hI,hII⟩ := b1_parameters hr hl hh
  obtain ⟨D,hD,hb⟩ := weighted_b1 u hs hω hδ hσ hI hII 7 ((39+κ:ℕ):ℝ) (by positivity)
  refine ⟨D,hD,?_⟩
  filter_upwards [hb,middle_moduli_eventually] with x h hv
  intro T i j l hle ht col a ha b hact window g hg
  obtain ⟨hp,hu,hsub⟩ := hv T i j l hle col a ha
  rw [(actualRow_spec hle).2,ht] at hsub
  have hS := hsub _ hl (microgap_of_read hr hh) (RoughSchedule.valid_grid r hr).1
  have he : b1Theta (read z) = 1/2+2*b1Omega (read z) := by unfold b1Omega; ring
  rw [he] at hS
  have h1 := h b hact _ hp _ hu _ hS
  rw [Real.rpow_natCast] at h1
  simp only [discrepancy_window hg,PreX.weight] at h1 ⊢
  exact h1

#print axioms weighted_b1
#print axioms actualRow_spec
#print axioms microgap_of_read
#print axioms b1_parameters
#print axioms middle_separated
end PrimeGap37.PreU
