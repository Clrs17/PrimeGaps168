import Target168PreSWeighted
import Target168PreHighActual
import Target168PreCrossDebit

/-! Bilinear §§1,7 and rough_inverse §6. The bare floor alone decides
membership in aboveB1. The complete physical level with its wheel,
including the same attaining hit, is used for each schedule selection.
The dual Boolean depends on the common γ only. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Opening PeriodFront.Bilinear
open Helmert GateAuditFrozen RoughChoice PreU
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open RoughSchedule (read)

set_option maxHeartbeats 900000 in
theorem live_physical {x j l q a : ℕ} {T : Test} {i : Box.Owner} {γ : ℝ}
    (hx : 1<x) (hl : ExtY.Legal T j l)
    (hf : PreFRO.LiveFacts T i j l x (Mass.W H x) a q)
    (hlo : 0.515 < bareFloor x q)
    (hγ : read (actualRow T).2.1 - 0.000007 ≤ γ) (hγu : γ ≤ 0.5) :
    Physical x γ (decide (0.46 ≤ γ)) q := by
  obtain ⟨hg,hq,hu,hgate⟩ := PreDiv.at_live hx hl hf (l:=bareFloor x q) rfl
  let M : ExtT.Physical := ⟨x,q,hx,hf.squarefree⟩
  have ho := RoughSchedule.valid_grid (actualRow T) (actualRow_spec hl).1
  have hw := ExtT.window_of_gate M hg (by linarith) hq ho.1
    (by norm_num : (0:ℝ) ≤ 0.423) hgate
  have hw' : if decide (0.46 ≤ γ) then 0.46 ≤ γ else γ ≤ 0.46 := by
    split
    next h => exact of_decide_eq_true h
    next h => exact le_of_not_ge (by simpa only [decide_eq_true_eq] using h)
  have hd := ExtT.lossD_upper (read (actualRow T).1) (bareFloor x q)
  have he := ExtT.lossE_upper (read (actualRow T).1) (bareFloor x q)
  have hF := ExtT.lossE_le_lossF (read (actualRow T).1) (bareFloor x q) hg
  norm_num [ExtT.micro,ExtT.lossF] at hd he hF
  obtain ⟨r,q',v,D,hm,_,hv,hD,hi⟩ := schedule_integer hx hf.squarefree ho hw hlo.le
    (sub_nonneg.mp hg.nonneg) hq hu hγ hγu hw' (by linarith only [hd]) (by linarith only [he])
    (by linarith only [hF]) (by linarith only [ho.2.2.1])
  exact ⟨hf.squarefree,r,q',v,D,hm,hv,hD,hi⟩

variable {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W : ℝ} {k s : ℕ}

set_option maxHeartbeats 1100000 in
theorem high_separated (hDK : ExtR5.DeligneKatzRankFour 19)
    (u : EitherSide active M N α β c C W k s) (κ : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (T : Test) (i : Box.Owner) (j l : ℕ), ExtY.Legal T j l →
      ∀ ω : ExtY.Colour x (Mass.W H x) i, ∀ a, ExtY.Projects (root x) ω a →
      ∀ b, active x b → ∀ γ : ℝ, N x b = (x:ℝ)^γ →
      read (actualRow T).2.1 - 0.000007 ≤ γ → γ ≤ 0.5 →
      ∀ (window : Finset ℕ) (g : ℕ → ℝ),
        (∀ n, finiteConvolution (α x b) (β x b) n =
          if n ∈ window then (g n : ℂ) else 0) →
        (∑ q ∈ PreX.aboveB1 i j l x, PreX.weight q * |discrepancy window g q a|) ≤
          D*x/(Real.log x)^(39+κ) := by
  obtain ⟨D,hD,h⟩ := weighted_high hDK u 7 ((39+κ:ℕ):ℝ) (by positivity)
  refine ⟨D,hD,?_⟩
  filter_upwards [h,PreFRO.live_facts_eventually,eventually_gt_atTop 1] with x hv hf hx
  intro T i j l hl ω a ha b hb γ hn hγ hγu window g hg
  obtain ⟨hu,hf'⟩ := hf T i j l hl ω a ha
  have hp : 0 < PreFRO.fullLevel x (Mass.W H x) :=
    Nat.pos_of_ne_zero (PreFRO.full_squarefree x (ExtO.presieving_squarefree H x)).ne_zero
  have hS (q : ℕ) (hq : q ∈ PreX.aboveB1 i j l x) :=
    live_physical hx hl (hf' q (mem_filter.mp hq).1) (mem_filter.mp hq).2 hγ hγu
  have h1 := hv b hb γ _ _ _ hn hS hp
    (fun q hq => (hf' q (mem_filter.mp hq).1).divides) a hu
  rw [Real.rpow_natCast] at h1
  simp only [discrepancy_window hg,PreX.weight] at h1 ⊢
  exact h1

#print axioms PreDiv.at_live
#print axioms ExtT.window_of_gate
#print axioms schedule_integer
#print axioms live_physical
#print axioms high_separated
end PrimeGap37.PreS
end
