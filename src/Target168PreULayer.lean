import Target168PreUMiddle

/-! Sum the 186:130554 estimate over the *fixed* finite microgrid,
not over a growing family of colours or ordered cofactors. The same
separated convolution is charged once per actual level. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreU
open ExtT Helmert GateAuditFrozen RoughChoice
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open RoughSchedule (read)

def microgrid : Finset ℝ := (Icc 499986 515000).image read

theorem grid_spec {y : ℝ} (hy : y ∈ microgrid) :
    ∃ z : ℕ, read z = y ∧ 0.499986 ≤ y ∧ y ≤ 0.515 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨h1,h2⟩ := mem_Icc.mp hz
  have h1' : (499986:ℝ) ≤ z := by exact_mod_cast h1
  have h2' : (z:ℝ) ≤ 515000 := by exact_mod_cast h2
  exact ⟨z,rfl,by unfold RoughSchedule.read; linarith,by unfold RoughSchedule.read; linarith⟩

theorem floor_mem {x q : ℕ} (hl : 0.499986 ≤ bareFloor x q)
    (hh : bareFloor x q ≤ 0.515) : bareFloor x q ∈ microgrid := by
  let z := ⌊1000000 * GateAuditOrdinary.physical x (q / Mass.W H x)⌋₊
  change 0.499986 ≤ (z:ℝ)/1000000 at hl
  change (z:ℝ)/1000000 ≤ 0.515 at hh
  refine mem_image.mpr ⟨z,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
  · exact_mod_cast (show (499986:ℝ) ≤ z by linarith)
  · exact_mod_cast (show (z:ℝ) ≤ 515000 by linarith)

def b1Moduli (i : Box.Owner) (j l x : ℕ) :=
  (PreX.moduli i j l x).filter fun q => bareFloor x q ≤ 0.515

set_option maxHeartbeats 2500000 in
theorem split_b1 (i : Box.Owner) (j l x : ℕ) (g : ℕ → ℝ) :
    (∑ q ∈ b1Moduli i j l x, g q) = (∑ q ∈ lowModuli i j l x, g q) +
      ∑ y ∈ microgrid, ∑ q ∈ middleModuli i j l x y, g q := by
  let h := fun q => bareFloor x q < 0.499986
  let S := (b1Moduli i j l x).filter fun q => ¬ h q
  have hl : (b1Moduli i j l x).filter h = lowModuli i j l x := by
    ext q
    simp only [h,b1Moduli,lowModuli,mem_filter]
    exact ⟨fun v => ⟨v.1.1,v.2⟩,fun v => ⟨⟨v.1,by linarith [v.2]⟩,v.2⟩⟩
  have hm : ∀ q ∈ S, bareFloor x q ∈ microgrid :=
    fun q hq => floor_mem (le_of_not_gt (mem_filter.mp hq).2)
      (mem_filter.mp (mem_filter.mp hq).1).2
  rw [← sum_filter_add_sum_filter_not (b1Moduli i j l x) h g,hl]
  change _ + (∑ q ∈ S, g q) = _
  rw [←sum_fiberwise_of_maps_to hm]
  apply congrArg (fun r : ℝ => (∑ q ∈ lowModuli i j l x, g q) + r)
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨_,_,hlo,hhi⟩ := grid_spec hy
  have he : S.filter (fun q => bareFloor x q = y) = middleModuli i j l x y := by
    ext q
    simp only [S,h,b1Moduli,middleModuli,mem_filter]
    exact ⟨fun v => ⟨v.1.1.1,v.2⟩,fun v =>
      ⟨⟨⟨v.1,v.2.le.trans hhi⟩,not_lt.mpr (hlo.trans v.2.ge)⟩,v.2⟩⟩
  rw [he]

variable {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {k s : ℕ} {c C W : ℝ}
    {T : Test} {j l : ℕ}

/- All q with bare microfloor ≤ .515 of a common separated box.
The size condition applies to N even when α supplies SW. -/
set_option maxHeartbeats 900000 in
theorem through_b1 (hle : ExtY.Legal T j l)
    (u : EitherEighth active M N α β c C W k s)
    (hs : BOneSize active N (b1Sigma0 (read (actualRow T).2.1))) (κ : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      ∀ i : Box.Owner, ∀ col : ExtY.Colour x (Mass.W H x) i, ∀ a,
      ExtY.Projects (root x) col a → ∀ b, active x b →
      ∀ (window : Finset ℕ) (g : ℕ → ℝ),
        (∀ n, finiteConvolution (α x b) (β x b) n =
          if n ∈ window then (g n : ℂ) else 0) →
        (∑ q ∈ b1Moduli i j l x, PreX.weight q * |discrepancy window g q a|) ≤
          D*x/(Real.log x)^(39+κ) := by
  have hall : ∀ y ∈ microgrid, ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      ∀ i : Box.Owner, ∀ col : ExtY.Colour x (Mass.W H x) i, ∀ a,
      ExtY.Projects (root x) col a → ∀ b, active x b →
      ∀ (window : Finset ℕ) (g : ℕ → ℝ),
        (∀ n, finiteConvolution (α x b) (β x b) n =
          if n ∈ window then (g n : ℂ) else 0) →
        (∑ q ∈ middleModuli i j l x y, PreX.weight q * |discrepancy window g q a|) ≤
          D*x/(Real.log x)^(39+κ) := by
    intro y hy
    obtain ⟨z,rfl,hl,hh⟩ := grid_spec hy
    obtain ⟨D,hD,hb⟩ := middle_separated (actualRow_spec hle).1 hl hh u hs κ
    refine ⟨D,hD,?_⟩
    filter_upwards [hb] with x hx
    exact fun i => hx T i j l hle rfl
  choose! D hD hb using hall
  obtain ⟨K,hK,hlo⟩ := low_separated u κ
  refine ⟨K + ∑ y ∈ microgrid, D y,
    add_pos_of_pos_of_nonneg hK (sum_nonneg fun y hy => (hD y hy).le),?_⟩
  filter_upwards [hlo,(eventually_all_finset microgrid).mpr hb] with x hx hm
  intro i col a ha b hact window g hg
  rw [split_b1,add_mul,add_div,sum_mul,sum_div]
  exact add_le_add (hx T i j l hle col a ha b hact window g hg)
    (sum_le_sum fun y hy => hm y hy i col a ha b hact window g hg)

#print axioms grid_spec
#print axioms floor_mem
#print axioms split_b1
#print axioms through_b1
end PrimeGap37.PreU
