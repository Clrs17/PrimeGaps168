import Target168PreUJoinedWeighted
import Target168PreMerge
import Target168PreLive

/-! target168_rough_inverse.md §§6,9. Use O's original floor, the level
including the wheel and the common Projects representative on the Y side.
Compare the support of the full convolution with the whole separated window.
No averaging over a second copy of the CRT representative is used. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreU
open Helmert GateAuditFrozen RoughChoice
open GateAuditOrdinary (physical)
open GateAuditCenter (Test)
open UnifiedError (discrepancy)

def bareFloor (x q : ℕ) : ℝ :=
  ExtO.microFloor (physical x (q / Mass.W H x))

def lowModuli (i : Box.Owner) (j k x : ℕ) : Finset ℕ :=
  (PreX.moduli i j k x).filter fun q => bareFloor x q < 0.499986

theorem bareFloor_level {x : ℕ} (S : Finset (Local.Index x (Mass.W H x))) :
    bareFloor x (ExtY.level S) = ExtO.microFloor (physical x (ExtY.bare S)) := by
  rw [bareFloor, ExtY.level, Nat.mul_div_cancel_left _ (Mass.W_positive H x)]

/-- For all three tests the same preimage gives both the cut and the actual
modulus. This uses the upper bound on the full level, including the wheel. -/
theorem low_moduli_eventually :
    ∀ᶠ x : ℕ in atTop, ∀ (T : Test) (i : Box.Owner) (j k : ℕ), ExtY.Legal T j k →
      ∀ ω : ExtY.Colour x (Mass.W H x) i, ∀ a, ExtY.Projects (root x) ω a →
        lowModuli i j k x ⊆ Icc 1 ⌊(x:ℝ)^(0.49999:ℝ)⌋₊ ∧
        ∀ q ∈ lowModuli i j k x, a.Coprime q := by
  filter_upwards [PreFRO.live_facts_eventually, eventually_gt_atTop 1] with x hf hx
  intro T i j k hl ω a ha
  have hg := (hf T i j k hl ω a ha).2
  refine ⟨?_,fun q hq => (hg q (mem_filter.mp hq).1).unit⟩
  intro q hq
  obtain ⟨hm, hu⟩ := mem_filter.mp hq
  have h := hg q hm
  obtain ⟨S,_,he,hS,_⟩ := h.attained
  have hu' : physical x q ≤ bareFloor x q + 0.000004 := by
    rw [← he,bareFloor_level]
    exact hS.upper
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hq0 : (0:ℝ) < q := by exact_mod_cast h.positive
  have hlength : physical x q ≤ 0.49999 := by linarith
  refine mem_Icc.mpr ⟨h.positive, Nat.le_floor ?_⟩
  apply (Real.log_le_log_iff hq0 (Real.rpow_pos_of_pos hx0 _)).mp
  rw [Real.log_rpow hx0]
  exact (div_le_iff₀ (Real.log_pos hx1)).mp hlength

theorem sum_on_window {s : Finset ℕ} {f : ℕ →₀ ℂ} {g : ℕ → ℝ}
    (hf : ∀ n, f n = if n ∈ s then (g n : ℂ) else 0)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ n ∈ f.support, if P n then f n else 0) =
      ((∑ n ∈ s.filter P, g n : ℝ) : ℂ) := by
  have hsub : f.support ⊆ s := by
    intro n hn
    by_contra h
    exact Finsupp.mem_support_iff.mp hn (by rw [hf,ite_eq_right h])
  rw [sum_subset hsub (fun n _ hn => by rw [Finsupp.notMem_support_iff.mp hn,ite_self]),
    sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [hf, ite_eq_left hn]
  split <;> simp

theorem discrepancy_window {s : Finset ℕ} {f : ℕ →₀ ℂ} {g : ℕ → ℝ}
    (hf : ∀ n, f n = if n ∈ s then (g n : ℂ) else 0) (q a : ℕ) :
    ‖fullDiscrepancy f q a‖ = |discrepancy s g q a| := by
  have hp : progressionMass f q a = (UnifiedError.residueSum s g q a : ℂ) := by
    unfold progressionMass UnifiedError.residueSum
    have h := sum_on_window hf (fun n => Nat.ModEq q n a)
    rw [sum_filter] at h ⊢
    refine h.trans (congrArg Complex.ofReal (sum_congr rfl fun n _ => ?_))
    by_cases he : n % q = a % q <;> simp [Nat.ModEq,he]
  have hc : reducedMass f q = ((∑ n ∈ s.filter (fun n => n.Coprime q), g n : ℝ) : ℂ) :=
    sum_on_window hf (fun n => n.Coprime q)
  rw [fullDiscrepancy, hp, hc, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rfl

variable {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {k s : ℕ} {c C W : ℝ}

/-- The low-modulus part of the per-box hypothesis of uniform39_separated.
The controlling constant precedes the box, owner, colour and CRT lift. -/
theorem low_separated (u : EitherEighth active M N α β c C W k s) (κ : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (T : Test) (i : Box.Owner) (j l : ℕ), ExtY.Legal T j l →
      ∀ ω : ExtY.Colour x (Mass.W H x) i, ∀ a, ExtY.Projects (root x) ω a →
      ∀ b, active x b → ∀ (window : Finset ℕ) (g : ℕ → ℝ),
        (∀ n, finiteConvolution (α x b) (β x b) n =
          if n ∈ window then (g n : ℂ) else 0) →
        (∑ q ∈ lowModuli i j l x, PreX.weight q * |discrepancy window g q a|) ≤
          D*x/(Real.log x)^(39+κ) := by
  obtain ⟨D,hD,hb⟩ := weighted_low u 7 ((39+κ:ℕ):ℝ) (by positivity)
  refine ⟨D,hD,?_⟩
  filter_upwards [hb,low_moduli_eventually] with x h hv
  intro T i j l hl ω a ha b hact window g hg
  obtain ⟨hs,hu⟩ := hv T i j l hl ω a ha
  have h1 := h b hact 1 Nat.one_pos _ hs (fun _ => a) hu
  have hid : ((finiteConvolution (α x b) (β x b)).filter
      (fun n => n.Coprime 1)) = (finiteConvolution (α x b) (β x b)) := by
    ext n
    simp
  rw [hid,Real.rpow_natCast] at h1
  simp only [Nat.divisors_one, card_singleton, Nat.cast_one, one_pow,
    mul_one,discrepancy_window hg,PreX.weight] at h1 ⊢
  exact h1

#print axioms bareFloor_level
#print axioms low_moduli_eventually
#print axioms sum_on_window
#print axioms discrepancy_window
#print axioms low_separated
end PrimeGap37.PreU
