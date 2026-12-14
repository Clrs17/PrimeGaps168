import Target168GateAuditFacet
/-! Private copy of the drafted geometry modules, moved into
PrimeGap37.ExtE so that the original PrimeGap37.GateAuditSpectrum
declarations can be loaded alongside this package. Definitions and
theorems are unchanged; only the namespace line differs.
Source: formal/Target168GateAuditSpectrumAdvance.lean, formal/Target168GateAuditSpectrumClosed.lean, formal/Target168GateAuditSpectrumClosedPrice.lean
-/ 
section


/-! target168_gateaudit_price.md §15. Advance on a transverse ray
at a point of the closed union, including the shared-face case. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)


variable {α : Type} {H : Set (cube (n+1))} {C : α → FacetCell n}
  {y z : cube (n+1)} {t : ℝ}

def raySet (C : α → FacetCell n) (y z : cube (n+1)) :=
  {r : ℝ | ∃ a, cellContains (C a) (path y z r)}

theorem ray_closed [Fintype α] (C : α → FacetCell n) (y z : cube (n+1)) :
    IsClosed (raySet C y z) := by
  have he : raySet C y z = ⋃ a, ⋂ i, {r | 0 ≤ loc (C a) (path y z r) i} := by
    ext r
    simp [raySet,cellContains]
  rw [he]
  exact isClosed_iUnion_of_finite fun a => isClosed_iInter fun i =>
    isClosed_le continuous_const (loc_path_cont (C a) y z i)

theorem ray_inside (a : α) (ha : ∀ i, 0 < loc (C a) (path y z t) i) :
    ∀ᶠ r in 𝓝 t, r ∈ raySet C y z := by
  have h (i) : ∀ᶠ r in 𝓝 t, 0 < loc (C a) (path y z r) i :=
    (loc_path_cont (C a) y z i).continuousAt.eventually (Ioi_mem_nhds (ha i))
  filter_upwards [eventually_all.mpr h] with r hr
  exact ⟨a,fun i => (hr i).le⟩

theorem ray_side (a : α) (i : Fin (n+1))
    (ha : ∀ j ≠ i, 0 < loc (C a) (path y z t) j) :
    ∀ᶠ r in 𝓝 t, ∀ j ≠ i, 0 < loc (C a) (path y z r) j := by
  apply eventually_all.mpr
  intro j
  by_cases hj : j = i
  · exact .of_forall (fun _ he => (he hj).elim)
  have h : ∀ᶠ r in 𝓝 t, 0 < loc (C a) (path y z r) j :=
    (loc_path_cont (C a) y z j).continuousAt.eventually (Ioi_mem_nhds (ha j hj))
  exact h.mono (fun _ hr _ => hr)

theorem ray_advance (hg : glued H C) (hy : weakRoom H y) (hz : openRoom H z)
    (hc : ∀ a, transverse (C a) y z)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : t ∈ raySet C y z) :
    ∀ᶠ r in 𝓝 t, r ∈ raySet C y z := by
  obtain ⟨a,ha⟩ := ha
  by_cases h : ∀ i, 0 < loc (C a) (path y z t) i
  · exact ray_inside a h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he := (ha i).antisymm hi
  have hn (j) (hj : j ≠ i) : 0 < loc (C a) (path y z t) j :=
    lt_of_le_of_ne (ha j) (Ne.symm (hc a i j (Ne.symm hj) t ht he.symm))
  rcases hg a i with hw|⟨b,j,hb⟩
  · exact (wall_ne hw (room_path hy hz ht ht') he.symm).elim
  filter_upwards [ray_side a i hn,ray_side b j (common_pos hb he.symm hn)] with r h₁ h₂
  rcases covers_two hb h₁ h₂ with h'|h'
  · exact ⟨a,h'⟩
  exact ⟨b,h'⟩

theorem push_ray {D : Set ℝ} (h : ∀ᶠ r in 𝓝 t, r ∈ D) (ht : t < 1) :
    ∃ r ∈ D, t < r ∧ r < 1 := by
  have hh : ∀ᶠ r in 𝓝[>] t, r ∈ D ∧ t < r ∧ r < 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds h,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with r hr htr hr'
    exact ⟨hr,htr,hr'⟩
  exact hh.exists

#print axioms ray_closed
#print axioms ray_inside
#print axioms ray_side
#print axioms ray_advance
#print axioms push_ray
end
end PrimeGap37.ExtE

end
section


/-! target168_gateaudit_price.md §15. Take the greatest covered
ray parameter in the compact parameter interval, then use the face check. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)


variable {α : Type} [Fintype α] {H : Set (cube (n+1))} {C : α → FacetCell n}
  {y z : cube (n+1)}

theorem ray_end (hg : glued H C) (hy : weakRoom H y) (hz : openRoom H z)
    (hc : ∀ a, transverse (C a) y z)
    (a : α) (ha : ∀ i, 0 < loc (C a) y i) :
    ∃ b, cellContains (C b) z := by
  have hs : ∀ᶠ r in 𝓝 (0:ℝ), r ∈ raySet C y z :=
    ray_inside a (by rw [path_start]; exact ha)
  obtain ⟨r,hr,hr₀,hr₁⟩ := push_ray hs zero_lt_one
  have hk : IsCompact (Set.Icc (0:ℝ) 1 ∩ raySet C y z) :=
    isCompact_Icc.inter_right (ray_closed C y z)
  obtain ⟨t,ht,hmax⟩ := hk.exists_isMaxOn ⟨r,⟨hr₀.le,hr₁.le⟩,hr⟩ continuousOn_id
  have hrt : r ≤ t := hmax ⟨⟨hr₀.le,hr₁.le⟩,hr⟩
  have ht₀ : 0 < t := hr₀.trans_le hrt
  have ht₁ : t = 1 := by
    by_contra h
    have ht' := lt_of_le_of_ne ht.1.2 h
    obtain ⟨u,hu,htu,hu'⟩ :=
      push_ray (ray_advance hg hy hz hc ht₀ ht.1.2 ht.2) ht'
    exact htu.not_ge (hmax ⟨⟨(ht₀.trans htu).le,hu'.le⟩,hu⟩)
  simpa only [raySet,Set.mem_ofPred_eq,ht₁,path_end] using ht.2

theorem glue_ae (hg : glued H C) (a : α)
    (ha : ∀ i, weakRoom H ((C a).v i)) :
    ∀ᵐ z : cube n, openRoom H (finish z) → ∃ b, z ∈ shell (C b).v := by
  let y := average (fun _ => 1) (C a).v
  have hy : weakRoom H y := by
    intro u hu
    dsimp only [y]
    rw [plane_avg]
    exact sum_nonneg fun i _ => mul_nonneg zero_le_one (ha i u hu)
  have h₀ (i) : 0 < loc (C a) y i := by
    dsimp only [y]
    rw [loc_avg]
    exact zero_lt_one
  filter_upwards [eventually_all.mpr (fun b => transverse_ae (C b) y)] with z hz
  intro hr
  obtain ⟨b,hb⟩ := ray_end hg hy hr hz a h₀
  exact ⟨b,holds_in_shell z hb⟩

#print axioms ray_end
#print axioms glue_ae
end
end PrimeGap37.ExtE

end
section



/-! target168_gateaudit_price.md §15. One-sided payment on an
arbitrary measurable high chamber. Overlaps are harmless. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)


variable {α : Type} [Fintype α] {H : Set (cube (n+1))} {C : α → FacetCell n}
  {k : ℕ} {D : Set (cube n)}

theorem finite_cover_ae (hD : MeasurableSet D) (hi : FiniteKK k n)
    (P : α → Set (cube n)) (hP : ∀ i, MeasurableSet (P i))
    (hc : ∀ᵐ y : cube n, y ∈ D → densityKK k y ≠ 0 → ∃ i, y ∈ P i) :
    sheet k D ≤ ∑ i, sheet k (P i) := by
  let T := ⋃ i, P i
  have hm : MeasurableSet T := MeasurableSet.iUnion hP
  have hs : sheet k D = sheet k (D ∩ T) := by
    rw [sheet,sheet,←integral_indicator hD,←integral_indicator (hD.inter hm)]
    apply integral_congr_ae
    filter_upwards [hc] with y hy
    by_cases hd : y ∈ D
    · rw [Set.indicator_of_mem hd]
      by_cases hz : densityKK k y = 0
      · simp [hz,Set.indicator]
      have hDT : y ∈ D ∩ T := ⟨hd,Set.mem_iUnion.mpr (hy hd hz)⟩
      rw [Set.indicator_of_mem hDT]
    rw [Set.indicator_of_notMem hd,Set.indicator_of_notMem (fun h => hd h.1)]
  rw [hs]
  apply finite_cover (hD.inter hm) hi univ P (fun i _ => hP i)
  intro y hy _
  obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hy.2
  exact ⟨i,mem_univ _,hi'⟩

theorem sheet_glue (hD : MeasurableSet D) (hi : FiniteKK k n)
    (hg : glued H C) (a : α) (ha : ∀ i, weakRoom H ((C a).v i))
    (hc : ∀ᵐ y : cube n, y ∈ D → densityKK k y ≠ 0 → openRoom H (finish y)) :
    sheet k D ≤ ∑ b, sheet k (shell (C b).v ∩ D) := by
  apply finite_cover_ae hD hi (fun b => shell (C b).v ∩ D)
    (fun b => (shell_compact (C b).v).measurableSet.inter hD)
  filter_upwards [hc,glue_ae hg a ha] with y hy hz
  intro hd hk
  obtain ⟨b,hb⟩ := hz (hy hd hk)
  exact ⟨b,hb,hd⟩

theorem sheet_glue_price (hk : k < 18) (hD : MeasurableSet D) (hi : FiniteKK k n)
    (hg : glued H C) (a : α) (ha : ∀ i, weakRoom H ((C a).v i))
    (hc : ∀ᵐ y : cube n, y ∈ D → densityKK k y ≠ 0 → openRoom H (finish y))
    (h : α → cube (n+1)) (B : α → ℝ)
    (hh : ∀ b, tracks k D (C b).v (h b))
    (hp : ∀ b, Chopped (C b).v (h b) (B b)) :
    sheet k D ≤ ∑ b, jac (C b).v * (normVol n * B b) := by
  refine le_trans (sheet_glue hD hi hg a ha hc) (sum_le_sum ?_)
  exact fun b _ => price_tree hk hi hD (hp b) (C b).norm (hh b)

#print axioms finite_cover_ae
#print axioms sheet_glue
#print axioms sheet_glue_price
end
end PrimeGap37.ExtE

end
