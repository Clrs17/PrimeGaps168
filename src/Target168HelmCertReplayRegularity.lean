import Target168HelmCertReplayMeasurable

section


/-! target168_helmcert_audit.md §§13.2–13.3. At one fixed resolution
the only tail comparisons that require strictness are nonempty tails. -/
open MeasureTheory Filter
open scoped Classical Topology
namespace PrimeGap37.Helmert.Partition
noncomputable section
open Bridge (h)
open F3 (outer)
open BandTest (left seed edge above mass)
open Sample (draw marks avoids raw)
variable {n : ℕ}

def regular (Y : Grid n) : Prop :=
  (∀ i, 0 ≤ totals Y i ∧ ∀ k : ℕ, totals Y i ≠ k*h) ∧
  (∀ i, mass (totals Y) ≠ (outer i).a) ∧
  ∀ j, seed ≤ left j →
    (suffix Y j ≠ left j / 2) ∧ (left j / 2 < suffix Y j →
      ∀ b i, suffix Y j + (outer i).penalty (edge j b) ≠ (outer i).A)

theorem half_ne (v : List ℝ) {y : ℝ} (hy : 0 < y) : above y v ≠ y/2 := by
  by_cases he : ∃ p ∈ v, y < p
  · obtain ⟨p,hp,h⟩ := he
    exact (BandTest.lower hy h hp).ne'
  have hz : v.filter (fun q => decide (y < q)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    exact fun h => he ⟨q,hq,of_decide_eq_true h⟩
  rw [above,hz,List.sum_nil]
  exact (half_pos hy).ne

theorem nonempty_ne {Ω : Sample.World} {S : Finset Sample.Index}
    (hv : Sample.valid Ω S) {y v b : ℝ} (hy : 0 < y)
    (ha : avoids Ω 0 (b - v)) (hh : y/2 < above y (marks Ω S)) :
    above y (marks Ω S) + v ≠ b := by
  obtain ⟨p,hp,_,he⟩ := BandTest.least_tail hy hh
  intro e
  apply Sample.distinct_tail hv hp ha
  rw [zero_mul,add_zero,←he,eq_sub_iff_add_eq]
  exact e

attribute [local irreducible] F3.outer
theorem regular_ae (n : ℕ) : ∀ᵐ Ω ∂Sample.raw, regular (bands n (draw Ω)) := by
  have hv : ∀ᵐ X ∂Sample.law, ∀ i k, values X i ≠ (k:ℕ)*h :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun _ => values_ne i _
  have hm : ∀ᵐ X ∂Sample.law, ∀ i, mass (values X) ≠ (outer i).a :=
    ae_all_iff.mpr fun _ => mass_ne _
  have ha : ∀ᵐ Ω ∂Sample.raw, ∀ (j : Fin (n+1)) (b : Bool) (i : Fin 98),
      avoids Ω 0 ((outer i).A - (outer i).penalty (edge j b)) :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ =>
      Sample.avoids_ae 0 _ le_rfl
  filter_upwards [Sample.finite_ae,draw_ae supported_ae,draw_ae hv,draw_ae hm,ha]
    with Ω hΩ hs hu ht hz
  obtain ⟨S,hS⟩ := hΩ
  rw [regular,read_totals n hs]
  refine ⟨fun i => ⟨(draw Ω i).mass.coe_nonneg,hu i⟩,ht,?_⟩
  intro j hj
  rw [read_suffix hs j,Sample.high_eq hS hj]
  have hp := BandTest.seed_pos.trans_le hj
  exact ⟨half_ne _ hp,fun hn b i => nonempty_ne hS hp (hz j b i) hn⟩

#print axioms half_ne
#print axioms nonempty_ne
#print axioms regular_ae
end
end PrimeGap37.Helmert.Partition

end

section


/-! target168_helmcert_audit.md §13.3. All grid decisions are locally
constant on the full-measure set. This includes both signed cross terms
and all five caps at the original physical thresholds. -/
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace PrimeGap37.Helmert.Partition
noncomputable section
open Box (Owner)
open Bridge (Tables h h_pos)
open F3 (outer)
open RealCell (Totals cell box lifted Slot)
open BandTest (judge left edge seed ok Test mass cells)
variable {n : ℕ} {Y : Grid n}

theorem cell_iff {q : Totals} (i : Owner) (hq : 0 ≤ q i) (a : Slot) :
    q i ∈ cell a ↔ cells q i = a.val := by
  rw [cell,Set.mem_Ico,cells,Nat.floor_eq_iff (div_nonneg hq h_pos.le),
    le_div_iff₀ h_pos,div_lt_iff₀ h_pos]

theorem lifted_congr (t : Tables) {q q' : Totals}
    (he : ∀ i, 0 ≤ q i ∧ 0 ≤ q' i ∧ cells q i = cells q' i) :
    lifted t q = lifted t q' := by
  unfold lifted
  apply Finset.sum_congr rfl
  intro x _
  have hb : q ∈ box x ↔ q' ∈ box x := by
    refine forall_congr' fun i => forall_congr' fun _ => ?_
    rw [cell_iff i (he i).1,cell_iff i (he i).2.1,(he i).2.2]
  by_cases hx : q ∈ box x
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (hb.mp hx)]
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt hb.mpr hx)]

theorem cells_near (hr : regular Y) :
    ∀ᶠ Z in 𝓝 Y, ∀ i, 0 ≤ totals Z i ∧ 0 ≤ totals Y i ∧
      cells (totals Z) i = cells (totals Y) i := by
  refine eventually_all.mpr fun i => ?_
  let k := cells (totals Y) i
  have hh : (k:ℝ)*h < totals Y i := lt_of_le_of_ne
    ((le_div_iff₀ h_pos).mp (Nat.floor_le (div_nonneg (hr.1 i).1 h_pos.le)))
    ((hr.1 i).2 k).symm
  have hu : totals Y i < ((k:ℝ)+1)*h :=
    (div_lt_iff₀ h_pos).mp (Nat.lt_floor_add_one (totals Y i/h))
  have hc : Continuous (fun Z : Grid n => totals Z i) :=
    (continuous_apply i).comp (totals_cont n)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hh),
    hc.continuousAt.eventually (gt_mem_nhds hu)] with Z hl ht
  have hz : 0 ≤ totals Z i := (mul_nonneg (Nat.cast_nonneg _) h_pos.le).trans hl.le
  exact ⟨hz,(hr.1 i).1,(Nat.floor_eq_iff (div_nonneg hz h_pos.le)).mpr
    ⟨(le_div_iff₀ h_pos).mpr hl.le,(div_lt_iff₀ h_pos).mpr ht⟩⟩

theorem le_near {f : Grid n → ℝ} (hf : Continuous f) {a : ℝ} (ha : f Y ≠ a) :
    ∀ᶠ Z in 𝓝 Y, f Z ≤ a ↔ f Y ≤ a := by
  rcases ha.lt_or_gt with h|h
  · filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with Z hZ
    exact iff_of_true (le_of_lt hZ) h.le
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with Z hZ
  exact iff_of_false (not_le.mpr hZ) (not_le.mpr h)

attribute [local irreducible] F3.outer
theorem gate_near (hr : regular Y) (j : Fin (n+1)) (b : Bool) (r : Test) :
    ∀ᶠ Z in 𝓝 Y, (seed ≤ left j → left j / 2 < suffix Z j →
      ok (mass (totals Z)) (edge j b) (suffix Z j) r) ↔
      (seed ≤ left j → left j / 2 < suffix Y j →
      ok (mass (totals Y)) (edge j b) (suffix Y j) r) := by
  by_cases hj : seed ≤ left j
  · have hc : Continuous (fun Z : Grid n => suffix Z j) :=
      (continuous_apply j).comp (suffix_cont n)
    rcases (hr.2.2 j hj).1.lt_or_gt with h|h
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with Z hZ
      exact iff_of_true (fun _ hh => (not_lt.mpr (le_of_lt hZ) hh).elim)
        (fun _ hh => (not_lt.mpr h.le hh).elim)
    rcases r with i|i
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h),
        le_near (mass_cont.comp (totals_cont n)) (hr.2.1 i),
        le_near (hc.add (continuous_const (y:=(outer i).penalty (edge j b))))
          ((hr.2.2 j hj).2 h b i)] with Z hZ hm ht
      change left j / 2 < suffix Z j at hZ
      simp only [Function.comp_apply] at hm
      simp only [Pi.add_apply] at ht
      simp only [hZ,h,true_implies,ok,hm,ht]
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with Z hZ
    change left j / 2 < suffix Z j at hZ
    simp only [hZ,h,true_implies,ok]
  exact .of_forall fun _ => iff_of_true (fun h => (hj h).elim) (fun h => (hj h).elim)

theorem judge_near (hr : regular Y) (b : Bool) :
    ∀ᶠ Z in 𝓝 Y, judge (mass (totals Z)) (suffix Z) b =
      judge (mass (totals Y)) (suffix Y) b := by
  have hall := eventually_all.mpr fun r => eventually_all.mpr fun j => gate_near hr j b r
  filter_upwards [hall] with Z hZ
  exact funext fun r => propext (forall_congr' (hZ r))

attribute [local irreducible] BandTest.projected RealCell.lifted BandTest.judge

theorem bracket_regular (t : Tables) (b : Bool) (hr : regular Y) :
    ContinuousAt (bracket t b) Y := by
  have he : bracket t b =ᶠ[𝓝 Y] fun _ => bracket t b Y := by
    filter_upwards [cells_near hr,judge_near hr false,judge_near hr true] with Z hc hl hu
    have hk : cells (totals Z) = cells (totals Y) := funext fun i => (hc i).2.2
    simp only [bracket,BandTest.bracket,BandTest.fullSquare,hl,hu,hk,lifted_congr t hc]
  exact continuousAt_const.congr he.symm

theorem bracket_ae (t : Tables) (n : ℕ) (b : Bool) :
    ∀ᵐ Y ∂bandLaw n, ContinuousAt (bracket t b) Y := by
  have hm := measurableSet_of_continuousAt (bracket t b (n:=n))
  rw [←bands_law,physical_law,Measure.map_smul _ (bands_meas n).aemeasurable]
  apply Measure.ae_smul_measure
  rw [←Sample.sample_law.2.1,Measure.map_map (bands_meas n) Sample.sample_law.1,
    ae_map_iff ((bands_meas n).comp Sample.sample_law.1).aemeasurable hm]
  filter_upwards [regular_ae n] with Ω h
  exact bracket_regular t b h

#print axioms cell_iff
#print axioms lifted_congr
#print axioms cells_near
#print axioms le_near
#print axioms gate_near
#print axioms judge_near
#print axioms bracket_regular
#print axioms bracket_ae
end
end PrimeGap37.Helmert.Partition

end

section


/-! target168_helmcert_audit.md §§11,13.3. The limited harmonic law
of 186:184040 applied to the actual 37-owner envelopes, followed by
the ordinary squared interval asymptotic in its original units. -/
open Finset Filter MeasureTheory PrimeGap186
open scoped Classical Topology
namespace PrimeGap37.Helmert.Partition
noncomputable section
open Bridge (Tables rho)
open Mass (cap cap_positive rho_positive W R)
open BandTest (step seed)
open Harmonic (Dscale)

theorem fixed_grid (t : Tables) (K : Finset ℕ) (n : ℕ) (b : Bool) :
    Tendsto (fun x : ℕ => rootForm t n b x (W K x)) atTop (𝓝 (price t n b)) := by
  have hl := tendsto_restricted_harmonic_pi_sum (m:=n) (n:=37)
    K rho cap (cuts n) rho_positive cap_positive (cuts_strict n) (cuts_first n) (cuts_last n)
    (fun r => Squarefree (∏ i, r i)) exists_shared_prime_of_not_squarefree_prod
    (bracket t b) (bracket_meas t n b) (bracket_bounded t n b) (bracket_ae t n b)
  have he := hl.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  change Tendsto (fun x : ℕ => ((fragmentNormalization (W K x) (R x))^37)⁻¹ *
    ∑ r ∈ Fintype.piFinset (fun _ : Box.Owner => Mass.Q x (W K x)),
      boundTerm t n b x r) atTop (𝓝 (price t n b)) at he
  simpa only [Mass.real_normalizer,rootForm] using he

theorem fixed_bandwidth : ∀ᶠ n in atTop, step n ≤ seed :=
  (BandTest.step_zero.eventually (gt_mem_nhds BandTest.seed_pos)).mono fun _ h => le_of_lt h

theorem ordinary_diagonal (t : Tables) (K : Finset ℕ) :
    Tendsto (fun x : ℕ => Ordinary.diagonal t x (W K x)) atTop (𝓝 (integral t)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n,hd,hn⟩ := (fixed_bandwidth.and
      ((price_limit t false).eventually (lt_mem_nhds ha))).exists
    filter_upwards [eventually_gt_atTop 1,
      (fixed_grid t K n false).eventually (lt_mem_nhds hn)] with x hx he
    exact lt_of_lt_of_le he (sandwich_sum t hx (Mass.W_positive K x) hd).1
  · intro b hb
    obtain ⟨n,hd,hn⟩ := (fixed_bandwidth.and
      ((price_limit t true).eventually (gt_mem_nhds hb))).exists
    filter_upwards [eventually_gt_atTop 1,
      (fixed_grid t K n true).eventually (gt_mem_nhds hn)] with x hx he
    exact lt_of_le_of_lt (sandwich_sum t hx (Mass.W_positive K x) hd).2 he

theorem ordinary_limit (t : Tables) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => Ordinary.square t x (W K x) (b x) / Dscale x (W K x))
      atTop (𝓝 (integral t)) := by
  simpa only [zero_add,sub_add_cancel] using
    (Ordinary.compare t K b).add (ordinary_diagonal t K)

#print axioms PrimeGap186.exists_shared_prime_of_not_squarefree_prod
#print axioms PrimeGap186.tendsto_restricted_harmonic_pi_sum
#print axioms fixed_grid
#print axioms fixed_bandwidth
#print axioms ordinary_diagonal
#print axioms ordinary_limit
end
end PrimeGap37.Helmert.Partition

end
