import Target168GateAuditAffine
section


/-! target168_gateaudit_price.md §5. The actual finite tag counts
are invariant under axis permutations. This is the real-coordinate
version of the arithmetic reindexing in SpectrumMap. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)
variable (k : ℕ) (e : PermN n) (z : cube n) (D : SetN n)

theorem perm_powers :
    (D.map e.toEmbedding).powerset =
      D.powerset.map (mapEmbedding e.toEmbedding).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨T,hT,rfl⟩ := mem_map.mp hS
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hT))
  simp only [card_map,card_powerset,le_refl]

theorem perm_total : total z (D.map e.toEmbedding) = total (z ∘ e) D := by
  rw [total,sum_map,total]
  rfl

theorem perm_small : small k z (D.map e.toEmbedding) ↔ small k (z ∘ e) D := by
  rw [small,small,perm_total]

theorem perm_inversion : inversion k z (D.map e.toEmbedding) = inversion k (z ∘ e) D := by
  rw [inversion,inversion,card_map,sum_map]
  rfl

theorem perm_removable : removable k z (D.map e.toEmbedding) ↔ removable k (z ∘ e) D := by
  constructor
  · rintro ⟨p,hp,h₁,h₂⟩
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
    rw [←map_erase,perm_small] at h₂
    exact ⟨i,hi,h₁,h₂⟩
  rintro ⟨i,hi,h₁,h₂⟩
  exact ⟨e.toEmbedding i,mem_map_of_mem _ hi,h₁,by rwa [←map_erase,perm_small]⟩

theorem perm_minimal : minimalThree k z (D.map e.toEmbedding) ↔ minimalThree k (z ∘ e) D := by
  rw [minimalThree,minimalThree,card_map,forall_mem_map]
  simp_rw [←map_erase,perm_small]

theorem perm_mark : mark k z (D.map e.toEmbedding) = mark k (z ∘ e) D := by
  simp only [mark,card_map,perm_minimal,lowCharge,perm_total,perm_removable]

theorem perm_colour (U V Z : SetN n) :
    colour k z (U.map e.toEmbedding) (V.map e.toEmbedding) (Z.map e.toEmbedding) =
      colour k (z ∘ e) U V Z := by
  have h : admissible k z (U.map e.toEmbedding) (V.map e.toEmbedding) (Z.map e.toEmbedding) ↔
      admissible k (z ∘ e) U V Z := by
    simp only [admissible,map_nonempty,perm_small,perm_total]
  rw [colour,colour]
  exact ite_cond_congr (propext h)

theorem perm_three : three k z (D.map e.toEmbedding) = three k (z ∘ e) D := by
  rw [three,three,perm_powers,sum_map]
  apply sum_congr rfl
  intro U _
  change (∑ V ∈ (D.map e.toEmbedding \ U.map e.toEmbedding).powerset,
    colour k z (U.map e.toEmbedding) V ((D.map e.toEmbedding \ U.map e.toEmbedding) \ V)) = _
  rw [←Finset.map_sdiff,perm_powers,sum_map]
  refine sum_congr rfl (fun V _ => ?_)
  change colour k z (U.map e.toEmbedding) (V.map e.toEmbedding)
    ((D \ U).map e.toEmbedding \ V.map e.toEmbedding) = _
  rw [←Finset.map_sdiff,perm_colour]

theorem perm_full : full k z (D.map e.toEmbedding) = full k (z ∘ e) D := by
  rw [full,full,perm_three,perm_powers,sum_map]
  refine congrArg (· + _) (sum_congr rfl (fun U _ => ?_))
  change (if small k z (U.map e.toEmbedding)
    then inversion k z (U.map e.toEmbedding) else mark k z (U.map e.toEmbedding)) = _
  simp only [perm_small,perm_inversion,perm_mark]

theorem perm_support : support k z ↔ support k (z ∘ e) := by
  have h := perm_powers e univ
  rw [univ_map_equiv_to_embedding] at h
  constructor
  · rintro ⟨hp,hs⟩
    refine ⟨fun i => hp (e i),fun S _ => ?_⟩
    simpa only [perm_small,perm_total] using hs (S.map e.toEmbedding)
      (mem_powerset.mpr (subset_univ _))
  rintro ⟨hp,hs⟩
  refine ⟨fun i => by simpa using hp (e.symm i),?_⟩
  intro U hU
  rw [h] at hU
  obtain ⟨S,hS,rfl⟩ := mem_map.mp hU
  change small k z (S.map e.toEmbedding) ∨ 1-a k < total z (S.map e.toEmbedding)
  simpa only [perm_small,perm_total] using hs S hS

theorem perm_label : markA k (z ∘ e) = markA k z := by
  have h := perm_full k e z univ
  rw [univ_map_equiv_to_embedding] at h
  simp only [markA,perm_support k e z,h]

theorem perm_profile (r : Arm) : profile r (z ∘ e) = profile r z := by
  have h := perm_powers e univ
  rw [univ_map_equiv_to_embedding] at h
  unfold profile
  conv_rhs => rw [h,sum_map]
  symm
  apply sum_congr rfl
  intro S _
  change (-1:ℝ)^(S.map e.toEmbedding).card *
    max (1-total z (S.map e.toEmbedding)/radius r) 0 = _
  rw [card_map,perm_total]

theorem perm_diagonal : charge (.inner k k) (z ∘ e) = charge (.inner k k) z := by
  rw [charge_exact,charge_exact,perm_label,perm_profile]

#print axioms perm_powers
#print axioms perm_total
#print axioms perm_small
#print axioms perm_inversion
#print axioms perm_removable
#print axioms perm_minimal
#print axioms perm_mark
#print axioms perm_colour
#print axioms perm_three
#print axioms perm_full
#print axioms perm_support
#print axioms perm_label
#print axioms perm_profile
#print axioms perm_diagonal
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §5. Each axis permutation preserves
the affine volume in the first N-1 coordinates. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

variable (e : PermN (n+1))

def relabel (e : PermN (n+1)) : vertices n :=
  fun i j => if e j = i then 1 else 0

theorem relabel_unit : normalized (relabel e) := by
  intro i
  have h := Equiv.sum_comp e (fun j => if j = i then (1:ℝ) else 0)
  exact h.trans (by simp)

theorem relabel_finish (x : cube n) :
    finish (chart (relabel e) x) = finish x ∘ e := by
  rw [finish_chart (relabel_unit e)]
  funext j
  simp [average,relabel,mul_ite]

theorem relabel_shell : shell (relabel e) = standard n := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [mem_standard,relabel_finish]
    exact fun i => mem_standard.mp hx (e i)
  intro hy
  have h : chart (relabel e.symm) y ∈ standard n := by
    rw [mem_standard,relabel_finish]
    exact fun i => mem_standard.mp hy (e.symm i)
  refine ⟨_,h,?_⟩
  have he : finish (chart (relabel e) (chart (relabel e.symm) y)) = finish y := by
    rw [relabel_finish,relabel_finish]
    funext i
    simp
  funext i
  simpa only [finish,append,Fin.snoc_castSucc] using congrFun he i.castSucc

theorem relabel_jac : jac (relabel e) = 1 := by
  have h := shell_real (relabel e)
  rw [relabel_shell,standard_real] at h
  exact mul_right_cancel₀ (normVol_pos n).ne' (h.symm.trans (one_mul _).symm)

theorem kk_relabel (k : ℕ) (x : cube n) :
    densityKK k (chart (relabel e) x) = densityKK k x := by
  rw [densityKK,densityKK,relabel_finish,perm_diagonal]
  congr 1
  exact Equiv.prod_comp e (finish x)

theorem perm_sheet (k : ℕ) {D : Set (cube n)} (hD : MeasurableSet D) :
    sheet k (standard n ∩ (chart (relabel e)) ⁻¹' D) = sheet k (standard n ∩ D) := by
  have h := shell_integral (relabel e) (D.indicator (densityKK k))
  rw [relabel_shell,relabel_jac,one_mul,setIntegral_indicator hD] at h
  rw [sheet,sheet,h,←setIntegral_indicator (hD.preimage (chart_cont _).measurable)]
  refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
  dsimp only
  by_cases hx : chart (relabel e) x ∈ D
  · rw [Set.indicator_of_mem (show x ∈ chart (relabel e) ⁻¹' D from hx),
      Set.indicator_of_mem hx,kk_relabel]
  rw [Set.indicator_of_notMem (show x ∉ chart (relabel e) ⁻¹' D from hx),
    Set.indicator_of_notMem hx]

#print axioms relabel_unit
#print axioms relabel_finish
#print axioms relabel_shell
#print axioms relabel_jac
#print axioms kk_relabel
#print axioms perm_sheet
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §5. Only an upper bound is needed.
It counts each boundary at least once and uses no determinant or
integrability hypothesis left over from the sorting step. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

def ascending (n : ℕ) : Set (cube n) := {y | Monotone (finish y)}

theorem ascending_measurable (n : ℕ) : MeasurableSet (ascending n) :=
  (isClosed_monotone.preimage (finish_cont n)).measurableSet

theorem orbit_price {k : ℕ} {D : Set (cube n)} (hD : MeasurableSet D)
    (hi : FiniteKK k n) {α : Type} (S : Finset α) (e : α → PermN (n+1))
    (hc : ∀ y ∈ standard n, densityKK k y ≠ 0 → ∃ i ∈ S, chart (relabel (e i)) y ∈ D) :
    sheet k (standard n) ≤ (S.card:ℝ) * sheet k (standard n ∩ D) := by
  let P : α → Set (cube n) := fun i => standard n ∩ (chart (relabel (e i))) ⁻¹' D
  have hm (i : α) (_ : i ∈ S) : MeasurableSet (P i) :=
    (measurableSet_simplex n).inter (hD.preimage (chart_cont _).measurable)
  have h := finite_cover (measurableSet_simplex n) hi S P hm (fun y hy hn => by
    obtain ⟨i,hi',hg⟩ := hc y hy hn
    exact ⟨i,hi',hy,hg⟩)
  simpa only [P,perm_sheet _ _ hD,sum_const,nsmul_eq_mul] using h

theorem sorted_price (k n : ℕ) :
    value n (.inner k k) ≤ sheet k (standard n ∩ ascending n) := by
  by_cases hi : FiniteKK k n
  · have h := orbit_price (ascending_measurable n) hi (univ : Finset (PermN (n+1))) id
      (fun y _ _ => by
        refine ⟨Tuple.sort (finish y),mem_univ _,?_⟩
        change Monotone (finish (chart (relabel (Tuple.sort (finish y))) y))
        rw [relabel_finish]
        exact Tuple.monotone_sort _)
    rw [card_univ,Fintype.card_perm,Fintype.card_fin,mul_comm] at h
    rw [value_sheet]
    exact (div_le_iff₀ (by positivity : 0 < ((n+1).factorial:ℝ))).mpr h
  rw [value_of_not_finite hi]
  exact sheet_nonneg _ _

#print axioms ascending_measurable
#print axioms orbit_price
#print axioms sorted_price
end
end PrimeGap37.GateAuditSpectrum

end
