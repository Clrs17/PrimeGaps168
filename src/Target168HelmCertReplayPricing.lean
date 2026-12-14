import Target168HelmCertReplayDivision

section


/-! target168_helmcert_audit.md §18.1. Read the selected inclusive tail
owner by owner in the genuine 186 harmonic measures. -/
open MeasureTheory Finset PrimeGap186
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Sample (Field World Index draw marks mark)
open Bridge (H rho h h_pos)
open Box (Owner)
open Mass (rho_positive)
open PrimeGap37.Helmert.Partition (values supported)
open PrimeGap174.OuterFibre (tail)
variable {Ω : World} {S : Finset Index} {U : Field} {q : ℝ}

def ownerTail (U : Field) (q : ℝ) (i : Owner) :=
  rho * (U i : Measure ℝ).real (Set.Ici (q/rho))

theorem sum_ownerTail (hs : Sample.valid Ω S) (hq : BandTest.seed < q) :
    ∑ i, ownerTail (draw Ω) q i = tail q (marks Ω S) := by
  have he : Sample.total (draw Ω) (Set.Ici (q/rho)) =
      ∑ v ∈ tails Ω S q, ENNReal.ofReal ((Ω v.1).2 v.2) := by
    rw [←Measure.restrict_eq_self (Sample.total (draw Ω))
      (show Set.Ici (q/rho) ⊆ Set.Ioi (BandTest.seed/rho) from
        fun _ hz => (div_lt_div_of_pos_right hq rho_positive).trans_le hz),
      hs.2,Measure.finsetSum_apply,tails,sum_filter]
    refine sum_congr rfl fun v _ => ?_
    have hm : q/rho ≤ (Ω v.1).2 v.2 ↔ q ≤ mark Ω v := by
      rw [div_le_iff₀ rho_positive,Sample.mark,mul_comm rho]
    by_cases hv : q ≤ mark Ω v <;> simp [Measure.smul_apply,hm,hv]
  have hu : ∑ i, ownerTail (draw Ω) q i =
      rho * (Sample.total (draw Ω)).real (Set.Ici (q/rho)) := by
    rw [Sample.total,Measure.real,Measure.finsetSum_apply,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),mul_sum]
    rfl
  rw [hu,Measure.real,he,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),mul_sum,
    tail_formula]
  refine sum_congr rfl fun v hv => ?_
  have hp := BandTest.seed_pos.trans (hs.1 v (mem_filter.mp hv).1).2.1
  have ht : 0 < (Ω v.1).2 v.2 := pos_of_mul_pos_right hp rho_positive.le
  rw [ENNReal.toReal_ofReal ht.le,Sample.mark]

theorem exceeds (hf : Sample.finite Ω) (hq : 0 < q) (i : Owner) (k : ℤ)
    (j : Fin (Ω (i,k)).1) (hj : q/rho ≤ (Ω (i,k)).2 j.val) :
    q ≤ ownerTail (draw Ω) q i := by
  have he : ENNReal.ofReal ((Ω (i,k)).2 j.val) ≤
      (draw Ω i : Measure ℝ) (Set.Ici (q/rho)) := by
    rw [layer_mass hf,Measure.sum_apply _ measurableSet_Ici]
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [Sample.layer,coe_weightedEmpirical,Measure.finsetSum_apply]
    refine le_trans ?_ (single_le_sum (fun _ _ => bot_le) (mem_univ j))
    simp [Measure.smul_apply,hj]
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) he
  rw [ENNReal.toReal_ofReal ((div_pos hq rho_positive).le.trans hj)] at ht
  unfold ownerTail
  rw [mul_comm rho,←div_le_iff₀ rho_positive]
  exact hj.trans ht

theorem ownerTail_nonzero (hf : Sample.finite Ω) (hq : 0 < q) (i : Owner)
    (hm : ownerTail (draw Ω) q i ≠ 0) : q ≤ ownerTail (draw Ω) q i := by
  by_contra hn
  apply hm
  have hz : (draw Ω i : Measure ℝ) (Set.Ici (q/rho)) = 0 := by
    rw [layer_mass hf,Measure.sum_apply _ measurableSet_Ici]
    refine (tsum_congr (g:=fun _ : ℤ => (0:ℝ≥0∞)) fun k => ?_).trans tsum_zero
    rw [Sample.layer,coe_weightedEmpirical,Measure.finsetSum_apply]
    refine sum_eq_zero fun j _ => ?_
    have h : ¬ q/rho ≤ (Ω (i,k)).2 j.val := fun he => hn (exceeds hf hq i k j he)
    simp [Measure.smul_apply,h]
  rw [ownerTail,Measure.real,hz,ENNReal.toReal_zero,mul_zero]

theorem ownerTail_bounds (U : Field) (q : ℝ) (i : Owner) :
    0 ≤ ownerTail U q i ∧ ownerTail U q i ≤ rho * values U i :=
  ⟨mul_nonneg rho_positive.le measureReal_nonneg,
    mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) rho_positive.le⟩

def ownerUnits (U : Field) (i : Owner) := rho * values U i / H
def tailUnits (U : Field) (q : ℝ) (i : Owner) := ownerTail U q i / H

theorem cell_units {x : Extra.Wide} (he : U ∈ event x) :
    PrimeGap37.HelmHighLoss.Cells x (ownerUnits U) := by
  intro i
  obtain ⟨hl,hu⟩ := he i (Set.mem_univ i)
  have hH : 0 < H := by norm_num [H]
  unfold ownerUnits
  rw [le_div_iff₀ hH,div_le_iff₀ hH,←Bridge.scale_eq]
  constructor
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl rho_positive.le)
  exact (mul_le_mul_of_nonneg_left hu.le rho_positive.le).trans_eq (by ring)

theorem total_tail_units (hs : Sample.valid Ω S) (hq : BandTest.seed < q) :
    ∑ i, tailUnits (draw Ω) q i = tail q (marks Ω S) / H := by
  unfold tailUnits
  rw [←sum_div,sum_ownerTail hs hq]

theorem tail_hit {n : ℕ} (hf : Sample.finite Ω) (hs : Sample.valid Ω S)
    (hq : q ∈ marks Ω S) (ht : n ≤ (tails Ω S q).card)
    (hr : 16384*H < 2*tail q (marks Ω S)+3*q) :
    PrimeGap37.HelmHighLoss.hit (ownerUnits (draw Ω)) (tailUnits (draw Ω) q) (q/H) n := by
  have hq' := (Sample.mark_bounds hs hq).1
  have hp := BandTest.seed_pos.trans hq'
  have hH : 0 < H := by norm_num [H]
  unfold PrimeGap37.HelmHighLoss.hit
  rw [total_tail_units hs hq']
  refine ⟨fun i => ?_,?_,?_⟩
  · obtain ⟨hl,hu⟩ := ownerTail_bounds (draw Ω) q i
    exact ⟨div_nonneg hl hH.le,div_le_div_of_nonneg_right hu hH.le,fun h =>
      div_le_div_of_nonneg_right (ownerTail_nonzero hf hp i
        (fun hz => h (by rw [tailUnits,hz,zero_div]))) hH.le⟩
  · rw [←mul_div_assoc,tail_formula]
    apply div_le_div_of_nonneg_right _ hH.le
    calc
      _ ≤ ((tails Ω S q).card:ℝ)*q := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hp.le
      _ = ∑ _j ∈ tails Ω S q, q := by simp
      _ ≤ _ := sum_le_sum fun j hj => (mem_filter.mp hj).2
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,lt_div_iff₀ hH]
  exact hr

#print axioms sum_ownerTail
#print axioms exceeds
#print axioms ownerTail_nonzero
#print axioms ownerTail_bounds
#print axioms cell_units
#print axioms total_tail_units
#print axioms tail_hit
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §18.3. Every cut below is applied on
the genuine cell and only for the actual class of the failed row. -/
open MeasureTheory Finset
open scoped Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Sample (Field World Index draw marks)
open PrimeGap37.Helmert.Partition (physicalLaw supported)
open Bridge (H)
open Extra (Wide)
open PrimeGap37.HelmHighLoss (box packet box_off)
variable {Ω : World} {S : Finset Index} {x : Wide} {k : Fin 10} {i : Fin 13} {q : ℝ}

def lo (k : Fin 10) : ℕ := ![0,666,833,1000,1166,1333,1416,1500,1583,1666] k
def hi (k : Fin 10) : ℕ := ![32000,40000,48000,56000,64000,68000,72000,76000,80000,82790] k
def remove (i : Fin 13) (j : Tag) : Prop :=
  if h : i.val < 10 then Cuts.excluded (lo ⟨i.val,h⟩) (hi ⟨i.val,h⟩) j
  else box j 1724 4681
def packetSet (i : Fin 13) (A : Finset Tag) := A.filter (remove i)

theorem edges (k : Fin 10) :
    (lo k:ℝ)*H ≤ lower k ∧ upper k = ((hi k:ℝ)/48)*H := by
  fin_cases k <;> norm_num [lo,hi,lower,upper,H,fine]

theorem edge_scale (hl : lower k < q) (hu : q ≤ upper k) :
    (lo k:ℝ) < q/H ∧ q/H ≤ (hi k:ℝ)/48 := by
  have hH : 0 < H := by norm_num [H]
  rw [lt_div_iff₀ hH,div_le_iff₀ hH]
  exact ⟨(edges k).1.trans_lt hl,hu.trans_eq (edges k).2⟩

theorem low_remove {j : Tag} (h : remove (lowId k) j) : Cuts.excluded (lo k) (hi k) j := by
  rw [remove,dite_eq_left (show (lowId k).val < 10 from k.isLt)] at h
  exact h

theorem low_packet (hf : Sample.finite Ω) (hs : Sample.valid Ω S) (hu : supported (draw Ω))
    (he : draw Ω ∈ area (lowId k) x) (A : Finset Tag) (c : Tag → ℝ) :
    packet (packetSet (lowId k) A) c x = 0 := by
  obtain ⟨q,hq,hl,hr,hv⟩ := low_witness hs (k:=k) he.2.2
  obtain ⟨_,hg,_,ht⟩ := failed_geometry hs hu he.2.1.1 hq hv
  have hit := tail_hit hf hs hq (ht (hr.trans (upper_valid k).2)) hg
  obtain ⟨hp,hb⟩ := edge_scale hl hr
  exact Cuts.packet_off (cell_units he.1) hit hp hb
    (fun _ hj => low_remove (mem_filter.mp hj).2) c

theorem triple_packet (hf : Sample.finite Ω) (hs : Sample.valid Ω S) (hu : supported (draw Ω))
    (he : draw Ω ∈ area 10 x) (A : Finset Tag) (c : Tag → ℝ) :
    packet (packetSet 10 A) c x = 0 := by
  have hc : classify (draw Ω) = 10 := he.2.2
  obtain ⟨q,hq,hl,hv⟩ := high_witness hs hu he.2.1 (le_of_eq hc.symm)
  obtain ⟨_,hg,ht,_⟩ := failed_geometry hs hu he.2.1.1 hq hv
  have hit := tail_hit hf hs hq ht hg
  have hp : ((1724:ℕ):ℝ) < q/H := by
    rw [lt_div_iff₀ (by norm_num [H] : 0 < H)]
    exact lt_of_le_of_lt (by norm_num [pivot,fine,H]) hl
  refine box_off (r:=4681) c (cell_units he.1) hit hp (Or.inr ⟨rfl,rfl⟩) ?_
  intro j hj
  have h := (mem_filter.mp hj).2
  rw [remove,dite_eq_right (by decide : ¬ (10:Fin 13).val < 10)] at h
  exact h

theorem positive_sample (h : physicalLaw (area i x) ≠ 0) :
    ∃ Ω : World, ∃ S, Sample.finite Ω ∧ Sample.valid Ω S ∧
      supported (draw Ω) ∧ draw Ω ∈ area i x := by
  by_contra! hn
  apply h
  rw [measure_eq_zero_iff_ae_notMem]
  refine physical_ae (area_meas _ _).compl ?_
  filter_upwards [Sample.sample_law.2.2,Sample.finite_ae,Partition.draw_ae Partition.supported_ae]
    with Ω hf hs hu
  obtain ⟨S,hs⟩ := hs
  exact hn Ω S hf hs hu

theorem clipped_packet (hi : i ≤ 10) (A : Finset Tag) (c : Tag → ℝ) (x : Wide) :
    clipped i x * packet (packetSet i A) c x = 0 := by
  by_cases h : physicalLaw (area i x) = 0
  · simp [clipped,piece,setIntegral_measure_zero F h]
  obtain ⟨Ω,S,hf,hs,hu,he⟩ := positive_sample h
  refine mul_eq_zero_of_right _ ?_
  rcases hi.eq_or_lt with h|h
  · subst i
    exact triple_packet hf hs hu he A c
  let k : Fin 10 := ⟨i.val,h⟩
  have h' : i = lowId k := rfl
  rw [h'] at he ⊢
  exact low_packet hf hs hu he A c

#print axioms edges
#print axioms edge_scale
#print axioms low_remove
#print axioms low_packet
#print axioms triple_packet
#print axioms positive_sample
#print axioms clipped_packet
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §18.3. Actual class masses and
charges for the frozen 240-row high direction, before and after cutting. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Bridge (Tables)
open Extra (Wide)
open PrimeGap37.HelmHighLoss (mass probability)
open Witness (cost rankBoxes indices)
variable {i : Fin 13} {t : Tables}

def ranked (i : Fin 13) := decide (i = 12)
def rate (i : Fin 13) (x : Wide) :=
  if i ≤ 10 then probability i else cost (rankBoxes (ranked i)) (indices x)

def HighProb : Prop := ∀ i : Fin 13, i ≠ 0 → ∀ x : Wide, usable x → portion i x ≤ rate i x

structure HighSquares (t : Tables) : Prop where
  removed : ∀ i : Fin 13, i ≠ 0 → i ≤ 10 →
    Cuts21.retained i + 0.000000376^2 ≤
      ∑ j ∈ packetSet i Extra.base, (Bridge.upper t j)^2
  rank : ∀ i : Fin 13, 10 < i →
    ∑ j ∈ Extra.base, cost (rankBoxes (ranked i)) j * (Bridge.upper t j)^2 ≤
      Witness21.cellCharge i

theorem rate_nonneg (i : Fin 13) (x : Wide) : 0 ≤ rate i x := by
  rw [rate]
  split
  · fin_cases i <;> norm_num [probability]
  exact Witness.cost_nonneg _ _

theorem rate_bound (hp : HighProb) (i : Fin 13) (x : Wide) :
    clipped i x ^ 2 ≤ rate i x * pieceSq i x := by
  refine clipped_bound i x (rate_nonneg i x) ?_
  by_cases h : i = 0
  · subst i
    intro _
    have h₀ : rate 0 x = 1 := by norm_num [rate,probability]
    rw [h₀,portion,div_le_iff₀ (pow_pos Bridge.h_pos _),one_mul,←event_real x]
    exact MeasureTheory.measureReal_mono Set.inter_subset_left
  exact hp i h x

private theorem projected_le (A B : Finset Tag) (ha : B ⊆ A) (i : Fin 13) (c : Tag → ℝ) :
    (∑ j ∈ packetSet i A, (c j)^2) - (∑ j ∈ packetSet i B, (c j)^2) ≤
      ∑ j ∈ A \ B, (c j)^2 := by
  have hs : packetSet i B ⊆ packetSet i A := filter_subset_filter _ ha
  rw [←sum_sdiff_eq_sub hs]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => sq_nonneg _
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
  obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
  exact mem_sdiff.mpr ⟨h₃,fun h => h₂ (mem_filter.mpr ⟨h,h₄⟩)⟩

theorem cut_retained (h : Numbers t) (hg : HighSquares t) (hi : i ≤ 10) :
    Cuts21.retained i ≤ ∑ j ∈ packetSet i Extra.kept, (Bridge.upper t j)^2 := by
  by_cases hz : i = 0
  · rw [hz,show Cuts21.retained 0 = 0 from rfl]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have he := high_error t h.rows
  rw [removed_high] at he
  have hm := (projected_le _ _ high_subset i (Bridge.upper t)).trans he
  linarith only [hm,hg.removed i hz hi]

theorem ordinary_charge (hi : i ≤ 10) :
    Witness21.cellCharge i = probability i * (0.00043673553 - Cuts21.retained i) := by
  have h₁ : i ≠ 11 := by omega
  have h₂ : i ≠ 12 := by omega
  rw [Witness21.cellCharge,ite_eq_right h₁,ite_eq_right h₂]

theorem ordinary_cross (h : Numbers t) (hg : HighSquares t) (hm : NodeBound)
    (hp : HighProb) (hi : i ≤ 10) :
    (signed t i)^2 ≤ mass i * Witness21.cellCharge i := by
  have hn : 0 ≤ probability i := by fin_cases i <;> norm_num [probability]
  have hz (x : Wide) : clipped i x ^ 2 ≤ probability i * pieceSq i x := by
    simpa only [rate,ite_eq_left hi] using rate_bound hp i x
  have hu := high_norm t h
  rw [energyX_eq] at hu
  have he := Cuts.cost (c:=Bridge.upper t) Extra.kept_valid
    (filter_subset (remove i) Extra.kept) hn hz (upper_nodes hm i)
    (clipped_packet hi Extra.kept (Bridge.upper t)) hu (cut_retained h hg hi)
  rw [ordinary_charge hi,←mul_assoc,mul_comm (mass i)]
  exact he

theorem ranked_cross (t : Tables) (hg : HighSquares t) (hm : NodeBound)
    (hp : HighProb) (hi : 10 < i) :
    (signed t i)^2 ≤ mass i * Witness21.cellCharge i := by
  have hz (x : Wide) : clipped i x ^ 2 ≤
      pieceSq i x * cost (rankBoxes (ranked i)) (indices x) := by
    rw [mul_comm]
    simpa only [rate,ite_eq_right hi.not_ge] using rate_bound hp i x
  exact Witness.rank_square (ranked i) (Bridge.upper t) (clipped i) (pieceSq i)
    (piece_nonneg i) hz (upper_nodes hm i) (hg.rank i hi)

theorem high_paid (h : Numbers t) (hg : HighSquares t) (hm : NodeBound) (hp : HighProb) :
    |lostX t| ≤ 0.000034474654372 := by
  rw [lostX_sum]
  refine Witness21.cross (signed t) fun i => ?_
  rcases le_or_gt i 10 with hi|hi
  · exact ordinary_cross h hg hm hp hi
  exact ranked_cross t hg hm hp hi

theorem paid (t : Tables) (h : Numbers t) (hg : HighSquares t) (hm : NodeBound)
    (hl : LowProb) (hp : HighProb) :
    0.00150268419220953254 < after - Partition.integral t :=
  gain t h (low_paid t h hm hl) ((le_abs_self _).trans (high_paid h hg hm hp))

#print axioms rate_nonneg
#print axioms rate_bound
#print axioms cut_retained
#print axioms ordinary_charge
#print axioms ordinary_cross
#print axioms ranked_cross
#print axioms high_paid
#print axioms paid
end
end PrimeGap37.Helmert.Receipt

end
