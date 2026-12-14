import Target168HelmCertReplayRows
section
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
set_option maxHeartbeats 2000000
noncomputable section
namespace PrimeGap186
theorem ae_sum_add_mul_eval_ne_pi
    {ι : Type} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (j : ι) [NullSingletonClass (ν j)]
    (a b : ℝ) (ha : 0 ≤ a) :
    ∀ᵐ x ∂Measure.pi ν, (∑ i : ι, x i) + a * x j ≠ b := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i = j)
  have he := measurePreserving_piEquivPiSubtypeProd ν (fun i => i = j)
  have hP : MeasurableSet {x : ι → ℝ | (∑ i : ι, x i) + a * x j ≠ b} :=
    (measurableSet_eq_fun
      ((Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i).add
        (measurable_const.mul (measurable_pi_apply j))) measurable_const).compl
  rw [← he.symm.map_eq, ae_map_iff e.symm.measurable.aemeasurable hP]
  have hpair := hP.preimage e.symm.measurable
  rw [Set.preimage_ofPred_eq] at hpair
  apply (Measure.ae_prod_iff_ae_ae hpair).2
  apply (Measure.ae_ae_comm
    (p := fun z y => (∑ i : ι, e.symm (z, y) i) + a * e.symm (z, y) j ≠ b)
    hpair).2
  filter_upwards [] with y
  let : Fintype {i : ι // i = j} := Subtype.fintype (fun i => i = j)
  have hz : ∀ᵐ z ∂Measure.pi (fun i : {i : ι // i = j} => ν i),
      z ⟨j, rfl⟩ ≠ (b - ∑ i : {i : ι // ¬ i = j}, y i) / (1 + a) :=
    Measure.ae_eval_ne (fun i : {i : ι // i = j} => ν i) ⟨j, rfl⟩ _
  refine hz.mono ?_
  intro z hz
  have hj : e.symm (z, y) j = z ⟨j, rfl⟩ := by
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  have hsum : (∑ i : ι, e.symm (z, y) i) =
      z ⟨j, rfl⟩ + ∑ i : {i : ι // ¬ i = j}, y i := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i : ι => i = j)
      (fun i => e.symm (z, y) i)]
    congr 1
    · calc
        (∑ i : {i : ι // i = j}, e.symm (z, y) i) = ∑ i : {i : ι // i = j}, z i := by
          apply Finset.sum_congr rfl
          intro i _
          have hi : (⟨j, rfl⟩ : {i : ι // i = j}) = i := Subtype.ext i.property.symm
          simpa [e, MeasurableEquiv.piEquivPiSubtypeProd,
            Equiv.piEquivPiSubtypeProd, i.property] using congrArg z hi
        _ = z ⟨j, rfl⟩ := Fintype.sum_subsingleton _ _
    · apply Finset.sum_congr rfl
      intro i _
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd, i.property]
  intro h
  apply hz
  apply (eq_div_iff (by linarith : (1 : ℝ) + a ≠ 0)).2
  rw [hsum, hj] at h
  linarith only [h]

theorem ae_finset_sum_add_mul_eval_ne_infinitePi
    {ι : Type} (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (S : Finset ι) (j : ι) (hj : j ∈ S) [NullSingletonClass (ν j)]
    (a b : ℝ) (ha : 0 ≤ a) :
    ∀ᵐ x ∂Measure.infinitePi ν, (∑ i ∈ S, x i) + a * x j ≠ b := by
  classical
  have h := ae_sum_add_mul_eval_ne_pi (fun i : S => ν i) ⟨j, hj⟩ a b ha
  have hrestrict : MeasurePreserving S.restrict (Measure.infinitePi ν)
      (Measure.pi fun i : S => ν i) :=
    ⟨S.measurable_restrict, Measure.infinitePi_map_restrict ν⟩
  simpa only [Finset.restrict, Finset.sum_coe_sort] using
    hrestrict.quasiMeasurePreserving.ae h

theorem cappedDyadicIntensity_ae_marks_mem_bands_and_affine_ne
    (κ : ℝ) (d : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    let μ : ℤ → FiniteMeasure ℝ := cappedDyadicIntensity κ
    let ν : ℤ → Measure (ℕ × (ℕ → ℝ)) := fun k =>
      (ProbabilityTheory.poissonMeasure (μ k).mass).prod
        (Measure.infinitePi (fun _ : ℕ => ((μ k).normalize : Measure ℝ)))
    let ρ := Measure.infinitePi (fun u : Fin d × ℤ => ν u.2)
    ∀ᵐ Ω ∂ρ,
      (∀ (u : Fin d × ℤ) (n : ℕ), n < (Ω u).1 →
        (2 : ℝ) ^ u.2 < (Ω u).2 n ∧ (Ω u).2 n ≤ κ ∧
          (Ω u).2 n ≤ (2 : ℝ) ^ (u.2 + 1)) ∧
      ∀ (S : Finset ((Fin d × ℤ) × ℕ)) (j : (Fin d × ℤ) × ℕ),
        j ∈ S → j.2 < (Ω j.1).1 →
        (∑ v ∈ S, (Ω v.1).2 v.2) + a * (Ω j.1).2 j.2 ≠ b := by
  classical
  intro μ ν ρ
  let : ∀ k : ℤ, IsProbabilityMeasure (ν k) := fun k => by
    dsimp only [ν]
    infer_instance
  have hzero (k : ℤ) (hz : μ k = 0) : ∀ᵐ p ∂ν k, p.1 = 0 := by
    have hm : (μ k).mass = 0 := congrArg FiniteMeasure.mass hz
    have hc : ∀ᵐ n ∂ProbabilityTheory.poissonMeasure (μ k).mass, n = 0 := by
      rw [ae_iff]
      change ProbabilityTheory.poissonMeasure (μ k).mass ({0} : Set ℕ)ᶜ = 0
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ]
      simp [hm, ProbabilityTheory.poissonMeasure_singleton]
    exact measurePreserving_fst.quasiMeasurePreserving.ae hc
  have hused : ∀ᵐ Ω ∂ρ,
      ∀ (u : Fin d × ℤ) (n : ℕ), n < (Ω u).1 →
        (2 : ℝ) ^ u.2 < (Ω u).2 n ∧ (Ω u).2 n ≤ κ ∧
          (Ω u).2 n ≤ (2 : ℝ) ^ (u.2 + 1) := by
    rw [ae_all_iff]
    intro u
    have hu : ∀ᵐ p ∂ν u.2, ∀ n : ℕ, n < p.1 →
        (2 : ℝ) ^ u.2 < p.2 n ∧ p.2 n ≤ κ ∧
          p.2 n ≤ (2 : ℝ) ^ (u.2 + 1) := by
      by_cases hz : μ u.2 = 0
      · filter_upwards [hzero u.2 hz] with p hp n hn
        omega
      · let B := Set.Ioc ((2 : ℝ) ^ u.2) (min κ ((2 : ℝ) ^ (u.2 + 1)))
        have hcap : (μ u.2 : Measure ℝ) Bᶜ = 0 :=
          (cappedDyadicIntensity_measure κ u.2).2
        have hm : ∀ᵐ t ∂((μ u.2).normalize : Measure ℝ), t ∈ B := by
          rw [ae_iff]
          change ((μ u.2).normalize : Measure ℝ) Bᶜ = 0
          rw [(μ u.2).toMeasure_normalize_eq_of_nonzero hz,
            Measure.smul_apply, hcap, smul_zero]
        have hs : ∀ᵐ z ∂Measure.infinitePi
            (fun _ : ℕ => ((μ u.2).normalize : Measure ℝ)), ∀ n : ℕ, z n ∈ B := by
          rw [ae_all_iff]
          intro n
          exact (measurePreserving_eval_infinitePi
            (fun _ : ℕ => ((μ u.2).normalize : Measure ℝ)) n).quasiMeasurePreserving.ae hm
        have hp : ∀ᵐ p ∂ν u.2, ∀ n : ℕ, p.2 n ∈ B :=
          measurePreserving_snd.quasiMeasurePreserving.ae hs
        filter_upwards [hp] with p hp n _
        exact ⟨(hp n).1, (le_min_iff.mp (hp n).2).1, (le_min_iff.mp (hp n).2).2⟩
    exact (measurePreserving_eval_infinitePi (fun u : Fin d × ℤ => ν u.2)
      u).quasiMeasurePreserving.ae hu
  let mark : ((Fin d × ℤ) → ℕ × (ℕ → ℝ)) → ((Fin d × ℤ) × ℕ) → ℝ :=
    fun Ω v => (Ω v.1).2 v.2
  have hm : Measurable mark :=
    Measurable.of_eval fun v =>
      (measurable_pi_apply v.2).comp (measurable_snd.comp (measurable_pi_apply v.1))
  have hmarks : ρ.map (fun Ω u => (Ω u).2) =
      Measure.infinitePi (fun u : Fin d × ℤ =>
        Measure.infinitePi (fun _ : ℕ => ((μ u.2).normalize : Measure ℝ))) := by
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_snd)]
    simp only [ν, Measure.map_snd_prod, measure_univ, one_smul]
  have hsecond : Measurable
      (fun Ω : (Fin d × ℤ) → ℕ × (ℕ → ℝ) => fun u => (Ω u).2) :=
    Measurable.of_eval fun u => measurable_snd.comp (measurable_pi_apply u)
  have hmarklaw : ρ.map mark =
      Measure.infinitePi
        (fun v : (Fin d × ℤ) × ℕ => ((μ v.1.2).normalize : Measure ℝ)) := by
    calc
      ρ.map mark = (ρ.map (fun Ω u => (Ω u).2)).map
          (MeasurableEquiv.curry (Fin d × ℤ) ℕ ℝ).symm :=
        (Measure.map_map (MeasurableEquiv.curry (Fin d × ℤ) ℕ ℝ).symm.measurable
          hsecond).symm
      _ = _ := by
        rw [hmarks, Measure.infinitePi_map_curry_symm]
  have hgeneral : ∀ᵐ Ω ∂ρ,
      ∀ (S : Finset ((Fin d × ℤ) × ℕ)) (j : (Fin d × ℤ) × ℕ),
        j ∈ S → j.2 < (Ω j.1).1 →
        (∑ v ∈ S, (Ω v.1).2 v.2) + a * (Ω j.1).2 j.2 ≠ b := by
    rw [ae_all_iff]
    intro S
    rw [ae_all_iff]
    intro j
    by_cases hj : j ∈ S
    · by_cases hz : μ j.1.2 = 0
      · have hc := (measurePreserving_eval_infinitePi
          (fun u : Fin d × ℤ => ν u.2) j.1).quasiMeasurePreserving.ae
            (hzero j.1.2 hz)
        filter_upwards [hc] with Ω hΩ _ hused
        have hzcount : (Ω j.1).1 = 0 := hΩ
        exact (Nat.not_lt_zero _ (hzcount ▸ hused)).elim
      · let : NullSingletonClass ((μ j.1.2).normalize : Measure ℝ) := by
          refine ⟨fun x => ?_⟩
          rw [(μ j.1.2).toMeasure_normalize_eq_of_nonzero hz,
            (cappedDyadicIntensity_measure κ j.1.2).1]
          simp [Measure.smul_apply]
        have h := ae_finset_sum_add_mul_eval_ne_infinitePi
          (fun v : (Fin d × ℤ) × ℕ => ((μ v.1.2).normalize : Measure ℝ)) S j hj a b ha
        have hmap : ∀ᵐ z ∂ρ.map mark, (∑ v ∈ S, z v) + a * z j ≠ b := by
          rw [hmarklaw]
          exact h
        filter_upwards [ae_of_ae_map hm.aemeasurable hmap] with Ω hΩ _ _
        exact hΩ
    · exact ae_of_all _ fun _ h => (hj h).elim
  filter_upwards [hused, hgeneral] with Ω hΩ hG
  exact ⟨hΩ, hG⟩

theorem exists_finset_sum_finiteFragments_restrict_Ioi_eq_sum_dirac
    (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) (d : ℕ)
    (Ω : (Fin d × ℤ) → ℕ × (ℕ → ℝ))
    (hΩ : ∀ (u : Fin d × ℤ) (n : ℕ), n < (Ω u).1 →
      (2 : ℝ) ^ u.2 < (Ω u).2 n ∧ (Ω u).2 n ≤ κ ∧
        (Ω u).2 n ≤ (2 : ℝ) ^ (u.2 + 1))
    (hfinite : ∀ i : Fin d, IsFiniteMeasure
      (Measure.sum (fun k : ℤ =>
        (weightedEmpirical (Ω (i, k)).1 (fun n => (Ω (i, k)).2 n.val) : Measure ℝ)))) :
    let X : Fin d → FiniteMeasure ℝ := fun i =>
      finiteFragments (fun k =>
        weightedEmpirical (Ω (i, k)).1 (fun n => (Ω (i, k)).2 n.val))
    ∃ S : Finset ((Fin d × ℤ) × ℕ),
      (∀ v ∈ S, v.2 < (Ω v.1).1 ∧ δ < (Ω v.1).2 v.2) ∧
      (∑ i : Fin d, (X i : Measure ℝ)).restrict (Set.Ioi δ) =
        ∑ v ∈ S, ENNReal.ofReal ((Ω v.1).2 v.2) • Measure.dirac ((Ω v.1).2 v.2) := by
  classical
  intro X
  let ξ (i : Fin d) (k : ℤ) :=
    weightedEmpirical (Ω (i, k)).1 (fun n => (Ω (i, k)).2 n.val)
  let M (i : Fin d) := Measure.sum (fun k : ℤ => (ξ i k : Measure ℝ))
  let mark (v : (Fin d × ℤ) × ℕ) := (Ω v.1).2 v.2
  let atom (u : ℝ) : Measure ℝ := ENNReal.ofReal u • Measure.dirac u
  have hX (i : Fin d) : (X i : Measure ℝ) = M i := by
    have hi : X i = (⟨M i, hfinite i⟩ : FiniteMeasure ℝ) := dite_eq_left (hfinite i)
    exact congrArg (fun Z : FiniteMeasure ℝ => (Z : Measure ℝ)) hi
  obtain ⟨lo, hlo⟩ := exists_mem_Ioc_zpow hδ (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hi, hhi⟩ := exists_mem_Ioc_zpow hκ (by norm_num : (1 : ℝ) < 2)
  let W : Finset ℤ := Finset.Icc lo hi
  let A : Finset (Fin d × ℤ) := Finset.univ ×ˢ W
  let indices (u : Fin d × ℤ) : Finset ((Fin d × ℤ) × ℕ) :=
    (Finset.range (Ω u).1).image (fun n => (u, n))
  let R := A.biUnion indices
  let S := R.filter (fun v => δ < mark v)
  have hband (u : Fin d × ℤ) (n : ℕ) (hn : n < (Ω u).1)
      (hδn : δ < (Ω u).2 n) : u.2 ∈ W := by
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra hlow
      have hle : u.2 + 1 ≤ lo := by omega
      have hupper : (Ω u).2 n ≤ (2 : ℝ) ^ lo :=
        (hΩ u n hn).2.2.trans (zpow_le_zpow_right₀ (by norm_num) hle)
      exact (lt_trans hlo.1 hδn).not_ge hupper
    · by_contra hhigh
      have hle : hi + 1 ≤ u.2 := by omega
      have hupper : κ ≤ (2 : ℝ) ^ u.2 :=
        hhi.2.trans (zpow_le_zpow_right₀ (by norm_num) hle)
      exact (lt_of_le_of_lt hupper (hΩ u n hn).1).not_ge (hΩ u n hn).2.1
  have hrestrict (u : Fin d × ℤ) :
      (ξ u.1 u.2 : Measure ℝ).restrict (Set.Ioi δ) =
        ∑ n ∈ Finset.range (Ω u).1,
          if δ < mark (u, n) then atom (mark (u, n)) else 0 := by
    rw [coe_weightedEmpirical]
    conv_lhs =>
      rw [← Measure.sum_fintype, Measure.restrict_sum _ measurableSet_Ioi,
        Measure.sum_fintype]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Measure.restrict_smul, restrict_dirac, Set.mem_Ioi, atom, mark,
      smul_ite, smul_zero]
  have houtside (i : Fin d) (k : ℤ) (hk : k ∉ W) :
      (ξ i k : Measure ℝ).restrict (Set.Ioi δ) = 0 := by
    rw [hrestrict (i, k)]
    apply Finset.sum_eq_zero
    intro n hn
    have hz : ¬ δ < mark ((i, k), n) :=
      fun h => hk (hband (i, k) n (Finset.mem_range.mp hn) h)
    exact ite_eq_right hz
  have hcut (i : Fin d) :
      (M i).restrict (Set.Ioi δ) =
        ∑ k ∈ W, (ξ i k : Measure ℝ).restrict (Set.Ioi δ) := by
    apply Measure.ext
    intro s hs
    change (Measure.sum (fun k : ℤ => (ξ i k : Measure ℝ))).restrict (Set.Ioi δ) s = _
    rw [Measure.restrict_sum _ measurableSet_Ioi, Measure.sum_apply _ hs,
      Measure.finsetSum_apply]
    exact tsum_eq_sum (s := W) fun k hk => by simp [houtside i k hk]
  have hdis : Set.PairwiseDisjoint (A : Set (Fin d × ℤ)) indices := by
    intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    intro z hzu hzv
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hzu
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hzv
    exact huv (congrArg Prod.fst hm).symm
  have hused (v : (Fin d × ℤ) × ℕ) (hv : v ∈ R) :
      v.2 < (Ω v.1).1 := by
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mp hn
  refine ⟨S, ?_, ?_⟩
  · intro v hv
    exact ⟨hused v (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
  · calc
      (∑ i : Fin d, (X i : Measure ℝ)).restrict (Set.Ioi δ) =
          ∑ i : Fin d, (M i).restrict (Set.Ioi δ) := by
        simp_rw [hX]
        rw [← Measure.sum_fintype, Measure.restrict_sum _ measurableSet_Ioi,
          Measure.sum_fintype]
      _ = ∑ i : Fin d, ∑ k ∈ W, (ξ i k : Measure ℝ).restrict (Set.Ioi δ) :=
        Finset.sum_congr rfl fun i _ => hcut i
      _ = ∑ u ∈ A, (ξ u.1 u.2 : Measure ℝ).restrict (Set.Ioi δ) :=
        (Finset.sum_product Finset.univ W
          (fun u : Fin d × ℤ => (ξ u.1 u.2 : Measure ℝ).restrict (Set.Ioi δ))).symm
      _ = ∑ u ∈ A, ∑ n ∈ Finset.range (Ω u).1,
          if δ < mark (u, n) then atom (mark (u, n)) else 0 :=
        Finset.sum_congr rfl fun u _ => hrestrict u
      _ = ∑ v ∈ R, if δ < mark v then atom (mark v) else 0 := by
        rw [Finset.sum_biUnion hdis]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_image]
        intro n _ m _ hnm
        exact (Prod.mk.inj hnm).2
      _ = ∑ v ∈ S, atom (mark v) :=
        (Finset.sum_filter (s := R) (fun v => δ < mark v) (fun v => atom (mark v))).symm
end PrimeGap186
end
end

section


/-! target168_helmcert_audit.md §12. The strict tail at a lower band
endpoint is the inclusive tail of the least larger occurrence. -/
open Finset Filter
open scoped Topology
namespace PrimeGap37.Helmert.BandTest
noncomputable section
open PrimeGap174.OuterFibre (tail)
variable {s y p : ℝ} {v : List ℝ}

def above (y : ℝ) (v : List ℝ) : ℝ := (v.filter fun t => y < t).sum

theorem lower (hy : 0 < y) (hp : y < p) (hv : p ∈ v) : y/2 < above y v := by
  have hm : p ∈ v.filter (fun t => decide (y < t)) := List.mem_filter.mpr ⟨hv,by simpa⟩
  have hn : ∀ t ∈ v.filter (fun z => decide (y < z)), 0 ≤ t := by
    intro t ht
    exact hy.le.trans (le_of_lt (of_decide_eq_true (List.mem_filter.mp ht).2))
  exact lt_of_lt_of_le (by linarith : y/2 < p) (List.single_le_sum hn p hm)

theorem tail_bound (hy : 0 < y) (hp : y < p) (v : List ℝ) : tail p v ≤ above y v := by
  induction v with
  | nil => simp [above,tail]
  | cons a v ih =>
    by_cases ha : p ≤ a
    · simpa [above,tail,ha,hp.trans_le ha] using add_le_add_right ih a
    by_cases h : y < a
    · simpa [above,tail,ha,h] using
        (show tail p v ≤ a + above y v by linarith)
    · simpa [above,tail,ha,h] using ih

theorem least_tail (hy : 0 < y) (hv : y/2 < above y v) :
    ∃ p ∈ v, y < p ∧ above y v = tail p v := by
  let s := v.toFinset.filter (fun t => y < t)
  have hn : s.Nonempty := by
    by_contra! he
    have hz : v.filter (fun t => decide (y < t)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      have h : ¬ y < a := fun h => (Finset.notMem_empty a)
        (he ▸ (mem_filter.mpr ⟨List.mem_toFinset.mpr ha,h⟩ : a ∈ s))
      simp [h]
    simp only [above,hz,List.sum_nil] at hv
    linarith
  let p := s.min' hn
  have hp : p ∈ s := min'_mem _ _
  obtain ⟨hm,hlt⟩ := mem_filter.mp hp
  refine ⟨p,List.mem_toFinset.mp hm,hlt,?_⟩
  unfold above tail
  congr 1
  apply List.filter_congr
  intro a ha
  exact decide_eq_decide.mpr ⟨fun h => min'_le _ _ (mem_filter.mpr
    ⟨List.mem_toFinset.mpr ha,h⟩),fun h => hlt.trans_le h⟩

def step (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
def left {n : ℕ} (j : Fin (n+1)) : ℝ := (j.val:ℝ)*step n
def edge {n : ℕ} (j : Fin (n+1)) (right : Bool) : ℝ :=
  if right then left j + step n else left j
def judge (s : ℝ) {n : ℕ} (τ : Fin (n+1) → ℝ) (right : Bool) (r : Test) : Prop :=
  ∀ j, seed ≤ left j → left j / 2 < τ j → ok s (edge j right) (τ j) r

def response (v : List ℝ) (n : ℕ) (j : Fin (n+1)) : ℝ := above (left j) v

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
theorem step_zero : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem grid_hit (n : ℕ) (hp : 0 < p) (hu : p ≤ 1) :
    ∃ j : Fin (n+1), left j < p ∧ p ≤ left j + step n := by
  let z := p / step n
  have hd := step_pos n
  have hz : 0 < z := div_pos hp hd
  have h₀ : 0 < ⌈z⌉₊ := Nat.pos_of_ne_zero
    (fun h => hz.not_ge (Nat.ceil_eq_zero.mp h))
  have h₁ : ⌈z⌉₊ ≤ n+1 := by
    apply Nat.ceil_le.mpr
    unfold z step
    push_cast
    rw [div_div_eq_mul_div,div_one]
    exact mul_le_of_le_one_left (by positivity) hu
  let j : Fin (n+1) := ⟨⌈z⌉₊-1,by omega⟩
  have he : (j.val:ℝ) + 1 = ⌈z⌉₊ := by exact_mod_cast (show j.val+1 = ⌈z⌉₊ by dsimp [j]; omega)
  have ha : (j.val:ℝ) < z := by linarith [Nat.ceil_lt_add_one hz.le]
  have hb : z ≤ (j.val:ℝ) + 1 := he.symm ▸ Nat.le_ceil z
  refine ⟨j,(lt_div_iff₀ hd).mp ha,?_⟩
  simpa only [left,add_mul,one_mul] using (div_le_iff₀ hd).mp hb

variable {n : ℕ} {r : Test}
theorem judge_weaker (h : judge s (response v n) true r) :
    judge s (response v n) false r := by
  intro j hj he
  exact down (h j hj he) (le_add_of_nonneg_right (step_pos n).le) le_rfl

theorem necessary (n : ℕ) (h : passes s v r) :
    judge s (response v n) false r := by
  intro j hj he
  obtain ⟨a,ha,hl,ht⟩ := least_tail (seed_pos.trans_le hj) he
  exact down (h a ha) hl.le ht.le

theorem sufficient (hd : step n ≤ seed) (hu : ∀ q ∈ v, q ≤ 1)
    (h : judge s (response v n) true r) : passes s v r := by
  intro q hq
  rcases le_or_gt q (2*seed) with h₀|h₀
  · exact seed_ok r h₀
  obtain ⟨j,hj,hk⟩ := grid_hit n (by linarith [seed_pos] : 0 < q) (hu q hq)
  have hl : seed ≤ left j := by linarith
  have hm := seed_pos.trans_le hl
  exact down (h j hl (lower hm hj hq)) hk (tail_bound hm hj v)

theorem eventually_no (hu : ∀ q ∈ v, q ≤ 1) (h : ¬ passes s v r) :
    ∀ᶠ n : ℕ in atTop, ¬ judge s (response v n) false r := by
  obtain ⟨p,hp,he⟩ : ∃ p ∈ v, ¬ ok s p (tail p v) r := by
    simpa only [passes,not_forall,exists_prop] using h
  have hp' : 2*seed < p := lt_of_not_ge (fun hz => he (seed_ok r hz))
  have h₀ : 0 < p := by linarith [seed_pos]
  have ht : Tendsto (fun n : ℕ => p - step n) atTop (𝓝 p) := by
    simpa only [sub_zero] using (step_zero.const_sub p)
  filter_upwards [step_zero.eventually_le_const seed_pos,ht.eventually (failed_near he)]
    with n hn hf
  obtain ⟨j,hj,hk⟩ := grid_hit n h₀ (hu p hp)
  have hl : seed ≤ left j := by linarith
  have hm := seed_pos.trans_le hl
  exact fun g => hf (down (g j hl (lower hm hj hp)) (by change p - step n ≤ left j; linarith)
    (tail_bound hm hj v))

theorem eventually_yes (h : ∀ p ∈ v, strict s p (tail p v) r) :
    ∀ᶠ n : ℕ in atTop, judge s (response v n) true r := by
  have h₁ : ∀ᶠ n : ℕ in atTop, ∀ p ∈ v.toFinset, ok s (p + step n) (tail p v) r := by
    refine (eventually_all_finset _).mpr fun p hp => ?_
    have h₂ : Tendsto (fun n : ℕ => p + step n) atTop (𝓝 p) := by
      simpa only [add_zero] using step_zero.const_add p
    exact h₂.eventually (strict_near (h p (List.mem_toFinset.mp hp)))
  filter_upwards [h₁] with n hn
  intro j hj he
  obtain ⟨p,hp,hl,ht⟩ := least_tail (seed_pos.trans_le hj) he
  exact down (hn p (List.mem_toFinset.mpr hp)) (add_le_add_left hl.le _) ht.le

#print axioms lower
#print axioms tail_bound
#print axioms least_tail
#print axioms step_pos
#print axioms step_zero
#print axioms grid_hit
#print axioms judge_weaker
#print axioms necessary
#print axioms sufficient
#print axioms eventually_no
#print axioms eventually_yes
end
end PrimeGap37.Helmert.BandTest

end

section


/-! target168_helmcert_audit.md §12. Only the 98 original rows and
the five cap indicators may be bracketed. When the two answers differ,
bound the entire signed square and never its individual cross terms. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.Helmert.BandTest
noncomputable section
open Box (Owner)
open Bridge (Tables h rho)
open RealCell (Totals lifted)
open Harmonic (Roots permitted totals)
abbrev Mask := Test → Prop

def mass (q : Totals) := rho * ∑ i, q i
def cells (q : Totals) : Owner → ℕ := fun i => ⌊q i / h⌋₊
def accept (m : Mask) : Prop := ∀ i, m (.inl i)
def projected (a : Owner → ℕ) (m : Mask) : ℝ :=
  if accept m then
    if (∑ i, a i) < 8155 then
      F3.factor a * ∑ j : Fin 3,
        if m (.inr (capIndex j (∑ i, a i))) then F3.polynomial j a else 0
    else 0
  else 0
def fullSquare (t : Tables) (q : Totals) (m : Mask) : ℝ :=
  (projected (cells q) m - lifted t q)^2

def bound (t : Tables) : ℝ := (Ordinary.oldBound + (Period.value_bound t).choose)^2

theorem bound_nonneg (t : Tables) : 0 ≤ bound t := sq_nonneg _

attribute [local irreducible] F3.factor F3.polynomial F3.fragments
theorem projected_bound (a : Owner → ℕ) (m : Mask) :
    |projected a m| ≤ Ordinary.oldBound := by
  rw [projected]
  split_ifs with g h
  · let b : Ordinary.Cell := fun k => ⟨a k,
      (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans_lt h⟩
    refine le_trans ?_ (Ordinary.cell_bound b)
    rw [abs_mul,Ordinary.cellWeight]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun j _ => ?_)) (abs_nonneg _)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  all_goals rw [abs_zero]; exact Ordinary.old_nonneg

theorem full_bound (t : Tables) (q : Totals) (m : Mask) :
    0 ≤ fullSquare t q m ∧ fullSquare t q m ≤ bound t := by
  refine ⟨sq_nonneg _,?_⟩
  rw [fullSquare,←sq_abs,bound]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
    (projected_bound _ _) ((Period.value_bound t).choose_spec.2 q))) _

theorem projected_eq {x w : ℕ} (r : Roots x) (hr : permitted w r) :
    projected (cells (totals r)) (passes (mass (totals r)) (F3.fragments r)) =
      F3.projected w r := by
  have he : mass (totals r) = (F3.fragments r).sum := (F3.physical_sum r hr).symm
  have hm (j : Fin 3) :
      passes (F3.fragments r).sum (F3.fragments r) (.inr (capIndex j (∑ i, F3.labels r i))) ↔
        F3.within r j := by rw [passes_cap,capIndex_eq]; rfl
  rw [projected,F3.projected,he]
  have ha : cells (totals r) = F3.labels r := rfl
  rw [ha]
  have hh : accept (passes (F3.fragments r).sum (F3.fragments r)) ↔ F3.projection r :=
    forall_congr' (passes_face _)
  simp only [hh,hr,true_and,hm,F3.raw]

theorem full_eq (t : Tables) {x w : ℕ} (r : Roots x) (hr : permitted w r) :
    fullSquare t (totals r) (passes (mass (totals r)) (F3.fragments r)) =
      (F3.candidate t w r)^2 := by
  rw [fullSquare,projected_eq r hr,F3.candidate,Harmonic.value,ite_eq_left hr]

def bracket (t : Tables) (q : Totals) {n : ℕ} (τ : Fin (n+1) → ℝ) (upper : Bool) : ℝ :=
  if judge (mass q) τ false = judge (mass q) τ true then
    fullSquare t q (judge (mass q) τ false)
  else if upper then bound t else 0

theorem bracket_bound (t : Tables) (q : Totals) {n : ℕ} (τ : Fin (n+1) → ℝ) (b : Bool) :
    0 ≤ bracket t q τ b ∧ bracket t q τ b ≤ bound t := by
  rw [bracket]
  split_ifs
  · exact full_bound _ _ _
  · exact ⟨bound_nonneg _,le_rfl⟩
  · exact ⟨le_rfl,bound_nonneg _⟩

theorem sandwich (t : Tables) (q : Totals) (v : List ℝ) {n : ℕ} (hd : step n ≤ seed)
    (hu : ∀ p ∈ v, p ≤ 1) :
    bracket t q (response v n) false ≤ fullSquare t q (passes (mass q) v) ∧
      fullSquare t q (passes (mass q) v) ≤ bracket t q (response v n) true := by
  simp only [bracket,Bool.false_eq_true,ite_false,ite_true]
  split_ifs with e
  · have hm : passes (mass q) v = judge (mass q) (response v n) false := by
      funext r
      exact propext ⟨necessary n,fun h => sufficient hd hu (e ▸ h)⟩
    rw [hm]
    exact ⟨le_rfl,le_rfl⟩
  · exact full_bound _ _ _

theorem eventual_exact (t : Tables) (q : Totals) (v : List ℝ) (b : Bool)
    (hu : ∀ p ∈ v, p ≤ 1)
    (h : ∀ r, passes (mass q) v r → ∀ p ∈ v, strict (mass q) p (PrimeGap174.OuterFibre.tail p v) r) :
    ∀ᶠ n : ℕ in atTop, bracket t q (response v n) b = fullSquare t q (passes (mass q) v) := by
  have eg : ∀ᶠ n : ℕ in atTop, ∀ r,
      (judge (mass q) (response v n) false r ↔ passes (mass q) v r) ∧
      (judge (mass q) (response v n) true r ↔ passes (mass q) v r) := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : passes (mass q) v r
    · filter_upwards [eventually_yes (h r hr)] with n hn
      exact ⟨iff_of_true (judge_weaker hn) hr,iff_of_true hn hr⟩
    · filter_upwards [eventually_no hu hr] with n hn
      exact ⟨iff_of_false hn hr,iff_of_false (fun ht => hn (judge_weaker ht)) hr⟩
  filter_upwards [eg] with n hn
  have h₁ : judge (mass q) (response v n) false = passes (mass q) v :=
    funext fun r => propext (hn r).1
  have h₂ : judge (mass q) (response v n) true = passes (mass q) v :=
    funext fun r => propext (hn r).2
  rw [bracket,h₁,h₂,ite_eq_left rfl]

#print axioms bound_nonneg
#print axioms projected_bound
#print axioms full_bound
#print axioms projected_eq
#print axioms full_eq
#print axioms bracket_bound
#print axioms sandwich
#print axioms eventual_exact
end
end PrimeGap37.Helmert.BandTest

end

section


/-! target168_helmcert_audit.md §13. Use PrimeGaps186:203715–203774
on its original independent dyadic samples, with d=37 and κ=ρ⁻¹.
PrimeGaps186:62928–63221 gives the affine avoidance and finite tails. -/
open MeasureTheory Filter PrimeGap186
open scoped ENNReal Topology
namespace PrimeGap37.Helmert.Sample
noncomputable section
open Box (Owner)
open Bridge (rho)
open BandTest (seed seed_pos)
open Mass (cap cap_positive rho_positive)

abbrev Index := (Owner × ℤ) × ℕ
abbrev Layer := ℕ × (ℕ → ℝ)
abbrev World := (Owner × ℤ) → Layer
abbrev Field := Owner → FiniteMeasure ℝ

def intensity (k : ℤ) := cappedDyadicIntensity cap k
def poisson (k : ℤ) : Measure Layer :=
  (ProbabilityTheory.poissonMeasure (intensity k).mass).prod
    (Measure.infinitePi (fun _ : ℕ => ((intensity k).normalize : Measure ℝ)))
instance prob_poisson (k : ℤ) : IsProbabilityMeasure (poisson k) := by
  unfold poisson
  infer_instance
def raw := Measure.infinitePi (fun u : Owner × ℤ => poisson u.2)
instance prob_raw : IsProbabilityMeasure raw := by unfold raw; infer_instance
def layer (p : Layer) := weightedEmpirical p.1 (fun n => p.2 n.val)
def axis (ω : ℤ → Layer) := finiteFragments (fun k => layer (ω k))
def draw (Ω : World) : Field := fun i => axis (fun k => Ω (i,k))
def law : Measure Field := Measure.pi (fun _ : Owner => fragmentLaw cap)
instance prob_law : IsProbabilityMeasure law := by
  let : IsProbabilityMeasure (fragmentLaw cap) := fragmentLaw_isProbabilityMeasure cap
  unfold law
  infer_instance
def finite (Ω : World) : Prop := ∀ i : Owner,
    IsFiniteMeasure (Measure.sum (fun k : ℤ => (layer (Ω (i,k)) : Measure ℝ)))

theorem sample_law : Measurable draw ∧ raw.map draw = law ∧ ∀ᵐ Ω ∂raw, finite Ω := by
  let rawOne := Measure.infinitePi poisson
  have hs : Measurable layer := measurable_weightedEmpirical_sample
  have hsamples : Measurable (fun ω : ℤ → Layer => fun k => layer (ω k)) :=
    Measurable.of_eval fun k => hs.comp (measurable_pi_apply k)
  have hf : Measurable axis := measurable_finiteFragments.comp hsamples
  have hsamplelaw : rawOne.map (fun ω k => layer (ω k)) =
      Measure.infinitePi (fun k => finitePoissonLaw (intensity k)) :=
    Measure.infinitePi_map_pi poisson (fun _ => hs)
  have hflaw : rawOne.map axis = fragmentLaw cap := by
    change rawOne.map (finiteFragments ∘ (fun ω k => layer (ω k))) = _
    rw [←Measure.map_map measurable_finiteFragments hsamples,hsamplelaw]
    rfl
  let curry := MeasurableEquiv.curry Owner ℤ Layer
  have hcurry : MeasurePreserving curry raw (Measure.pi (fun _ : Owner => rawOne)) := by
    refine ⟨curry.measurable, ?_⟩
    change (Measure.infinitePi (fun u : Owner × ℤ => poisson u.2)).map
      (MeasurableEquiv.curry Owner ℤ Layer) =
        Measure.pi (fun _ : Owner => Measure.infinitePi poisson)
    rw [Measure.infinitePi_map_curry (fun _ : Owner => poisson), Measure.infinitePi_eq_pi]
  have hF : Measurable draw := Measurable.of_eval fun i =>
    hf.comp (Measurable.of_eval fun k => measurable_pi_apply (i, k))
  have hfamily : Measurable (fun ω : Owner → (ℤ → Layer) => fun i => axis (ω i)) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hFlaw : raw.map draw = law := by
    change raw.map ((fun ω i => axis (ω i)) ∘ curry) = _
    rw [←Measure.map_map hfamily curry.measurable,hcurry.map_eq,
      Measure.pi_map_pi (fun _ => hf.aemeasurable)]
    simp only [hflaw,law]
  have hfiniteOne : ∀ᵐ ω ∂rawOne,
      IsFiniteMeasure (Measure.sum (fun k : ℤ => (layer (ω k) : Measure ℝ))) := by
    have h : ∀ᵐ ξ ∂rawOne.map (fun ω k => layer (ω k)),
        IsFiniteMeasure (Measure.sum (fun k : ℤ => (ξ k : Measure ℝ))) := by
      rw [hsamplelaw]
      exact ae_isFiniteMeasure_fragment_sum cap
    exact ae_of_ae_map hsamples.aemeasurable h
  refine ⟨hF,hFlaw,ae_all_iff.mpr fun i => ?_⟩
  have heval := (measurePreserving_eval (fun _ : Owner => rawOne) i).comp hcurry
  exact heval.quasiMeasurePreserving.ae hfiniteOne

def mark (Ω : World) (v : Index) : ℝ := rho * (Ω v.1).2 v.2
def used (Ω : World) (v : Index) : Prop := v.2 < (Ω v.1).1
def avoids (Ω : World) (a b : ℝ) : Prop :=
  ∀ (S : Finset Index) (j : Index), j ∈ S → used Ω j →
    (∑ v ∈ S, mark Ω v) + a * mark Ω j ≠ b

theorem avoids_ae (a b : ℝ) (ha : 0 ≤ a) : ∀ᵐ Ω ∂raw, avoids Ω a b := by
  filter_upwards [cappedDyadicIntensity_ae_marks_mem_bands_and_affine_ne
    cap 37 a (b/rho) ha] with Ω h
  intro S j hj hu he
  apply h.2 S j hj hu
  apply (eq_div_iff rho_positive.ne').mpr
  unfold mark at he
  rw [←Finset.mul_sum] at he
  rw [←he]
  ring

def total (X : Field) := ∑ i : Owner, (X i : Measure ℝ)
def valid (Ω : World) (S : Finset Index) : Prop :=
  (∀ v ∈ S, used Ω v ∧ seed < mark Ω v ∧ mark Ω v ≤ 1) ∧
  (total (draw Ω)).restrict (Set.Ioi (seed/rho)) =
     ∑ v ∈ S, ENNReal.ofReal ((Ω v.1).2 v.2) • Measure.dirac ((Ω v.1).2 v.2)

theorem finite_ae : ∀ᵐ Ω ∂raw, ∃ S, valid Ω S := by
  have hδ := div_pos seed_pos rho_positive
  filter_upwards [cappedDyadicIntensity_ae_marks_mem_bands_and_affine_ne
    cap 37 0 0 le_rfl,sample_law.2.2] with Ω h hf
  obtain ⟨S,hS,hT⟩ := exists_finset_sum_finiteFragments_restrict_Ioi_eq_sum_dirac
    cap (seed/rho) cap_positive hδ 37 Ω h.1 hf
  refine ⟨S,fun v hv => ?_,hT⟩
  obtain ⟨hu,hl⟩ := hS v hv
  have hq := (h.1 v.1 v.2 hu).2.1
  refine ⟨hu,?_,?_⟩
  · rw [mark,mul_comm]
    exact (div_lt_iff₀ rho_positive).mp hl
  · exact (mul_le_mul_of_nonneg_left hq rho_positive.le).trans_eq
      (mul_inv_cancel₀ rho_positive.ne')

#print axioms PrimeGap186.ae_sum_add_mul_eval_ne_pi
#print axioms PrimeGap186.ae_finset_sum_add_mul_eval_ne_infinitePi
#print axioms PrimeGap186.cappedDyadicIntensity_ae_marks_mem_bands_and_affine_ne
#print axioms PrimeGap186.exists_finset_sum_finiteFragments_restrict_Ioi_eq_sum_dirac
#print axioms sample_law
#print axioms avoids_ae
#print axioms finite_ae
end
end PrimeGap37.Helmert.Sample

end

section


/-! target168_helmcert_audit.md §13. The complete finite physical tail
from the same 186 sample, including multiplicities and both third-order sides. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal Classical
namespace PrimeGap37.Helmert.Sample
noncomputable section
open PrimeGap37.UpperCostFibre (OuterRow)
open PrimeGap174.OuterFibre (tail)
open Bridge (rho)
open Mass (rho_positive)
open BandTest (seed seed_pos above side ok strict Test)
open F3 (outer)

variable {Ω : World} {S : Finset Index} {p y a b : ℝ}

def marks (Ω : World) (S : Finset Index) : List ℝ := S.toList.map (mark Ω)

theorem mark_mem : p ∈ marks Ω S ↔ ∃ v ∈ S, mark Ω v = p := by
  simp only [marks,List.mem_map,mem_toList]

theorem mark_bounds (h : valid Ω S) (hp : p ∈ marks Ω S) : seed < p ∧ p ≤ 1 := by
  obtain ⟨i,hi,rfl⟩ := mark_mem.mp hp
  exact (h.1 i hi).2

theorem filtered_sum {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (P : ℝ → Prop) [DecidablePred P] :
    ((s.toList.map f).filter fun t => decide (P t)).sum =
      ∑ v ∈ s.filter (fun i => P (f i)), f v := by
  rw [sum_filter,←Finset.sum_map_toList]
  generalize s.toList = u
  induction u with
  | nil => simp
  | cons a u ih =>
    by_cases h : P (f a) <;> simp [h,ih]

def high (X : Field) (y : ℝ) := rho * (total X).real (Set.Ioi (y/rho))
theorem high_eq (h : valid Ω S) (hy : seed ≤ y) :
    high (draw Ω) y = above y (marks Ω S) := by
  have he : total (draw Ω) (Set.Ioi (y/rho)) =
      ∑ v ∈ S.filter (fun v => y < mark Ω v), ENNReal.ofReal ((Ω v.1).2 v.2) := by
    rw [← Measure.restrict_eq_self (total (draw Ω))
      (show Set.Ioi (y/rho) ⊆ Set.Ioi (seed/rho) from
        fun _ hz => (div_le_div_of_nonneg_right hy rho_positive.le).trans_lt hz),
      h.2,Measure.finsetSum_apply,sum_filter]
    refine sum_congr rfl fun v _ => ?_
    have he : y/rho < (Ω v.1).2 v.2 ↔ y < mark Ω v := by
      rw [div_lt_iff₀ rho_positive,mark,mul_comm rho]
    by_cases hv : y < mark Ω v <;>
      simp [Measure.smul_apply,he,hv]
  unfold high Measure.real above marks
  rw [he,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),mul_sum,filtered_sum _ _
    (fun p => y < p)]
  refine sum_congr rfl fun v hv => ?_
  have hl := seed_pos.trans (h.1 v (mem_filter.mp hv).1).2.1
  have hpos : 0 < (Ω v.1).2 v.2 := pos_of_mul_pos_right hl rho_positive.le
  rw [ENNReal.toReal_ofReal hpos.le,mark]

theorem distinct_mark (h : valid Ω S) (hp : p ∈ marks Ω S)
    (ha : avoids Ω 0 b) : p ≠ b := by
  obtain ⟨j,hj,rfl⟩ := mark_mem.mp hp
  simpa only [sum_singleton,zero_mul,add_zero] using
    ha {j} j (mem_singleton_self j) (h.1 j hj).1

theorem distinct_tail (h : valid Ω S) (hp : p ∈ marks Ω S)
    (ha : avoids Ω a b) : tail p (marks Ω S) + a*p ≠ b := by
  obtain ⟨j,hj,rfl⟩ := mark_mem.mp hp
  unfold tail marks
  rw [filtered_sum _ _ (fun q => mark Ω j ≤ q)]
  exact ha _ j (mem_filter.mpr ⟨hj,le_rfl⟩) (h.1 j hj).1

def transverse (Ω : World) : Prop :=
  (∀ j, avoids Ω 0 (BandTest.cap j)) ∧
  ∀ i, avoids Ω 0 (outer i).xi ∧
    avoids Ω 0 ((outer i).C / 1.5) ∧ avoids Ω 0 (((outer i).C + (outer i).L)/3) ∧
    avoids Ω 1 (outer i).A ∧ avoids Ω 1.5 (outer i).A ∧ avoids Ω 0 ((outer i).A - (outer i).L)

theorem transverse_ae : ∀ᵐ Ω ∂raw, transverse Ω := by
  refine (ae_all_iff.mpr fun j => avoids_ae 0 (BandTest.cap j) le_rfl).and ?_
  exact ae_all_iff.mpr fun _ => (avoids_ae 0 _ le_rfl).and
    ((avoids_ae 0 _ le_rfl).and ((avoids_ae 0 _ le_rfl).and ((avoids_ae 1 _ zero_le_one).and
      ((avoids_ae 1.5 _ (by norm_num)).and (avoids_ae 0 _ le_rfl)))))

theorem clean (h : valid Ω S) (hg : transverse Ω) (s : ℝ) (r : Test)
    (hp : p ∈ marks Ω S) (he : ok s p (tail p (marks Ω S)) r) :
    strict s p (tail p (marks Ω S)) r := by
  rcases r with i|j
  · obtain ⟨hx,hc,hc',ha,hb,hl⟩ := hg.2 i
    rcases he with hs|hz|⟨ht,hu⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inl (lt_of_le_of_ne hz (distinct_mark h hp hx)))
    refine Or.inr (Or.inr ⟨lt_of_le_of_ne ht ?_,fun hh => lt_of_le_of_ne (hu hh) ?_⟩)
    · rw [OuterRow.penalty]
      split_ifs with hh
      · rcases le_total (1.5*p) (outer i).L with hq|hq
        · rw [min_eq_left hq]
          exact distinct_tail h hp hb
        · rw [min_eq_right hq]
          have hg' := distinct_tail h hp hl
          intro e
          exact hg' (by linarith)
      · simpa only [one_mul] using distinct_tail h hp ha
    · rw [side,OuterRow.penalty,ite_eq_left hh]
      rcases le_total (1.5*p) (outer i).L with hq|hq
      · rw [min_eq_left hq]
        intro e
        exact distinct_mark h hp hc (by rw [eq_div_iff (by norm_num : (1.5:ℝ) ≠ 0)]; linarith)
      · rw [min_eq_right hq]
        intro e
        exact distinct_mark h hp hc' (by linarith)
  · exact lt_of_le_of_ne he (distinct_mark h hp (hg.1 j))

#print axioms mark_mem
#print axioms mark_bounds
#print axioms filtered_sum
#print axioms high_eq
#print axioms distinct_mark
#print axioms distinct_tail
#print axioms transverse_ae
#print axioms clean
end
end PrimeGap37.Helmert.Sample

end
