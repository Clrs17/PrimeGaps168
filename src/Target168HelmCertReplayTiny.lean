import Target168HelmCertReplayAtoms

section


/-! target168_helmcert_smalltail.md §1. Exact transfer of the original
186:184040 harmonic sum, including every prime dividing the same roots. -/
open MeasureTheory Finset PrimeGap186
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config)
open Bridge (rho)
open Mass (rho_positive)
abbrev Bands := Fin 2 → ℝ
abbrev Table (n : ℕ) := Fin n → Bands
def cut (b c : ℝ) : Fin 3 → ℝ := ![0,b,c]
def sites (c x : ℝ) (W : ℕ) := (∏ p ∈ fragmentPrimes W x c, p).divisors
def sizes (b c x : ℝ) (r : ℕ) :=
  fragmentBandMasses (m:=1) (cut b c) (primeLogConfiguration x r)
def scaled (b c s x : ℝ) (r : ℕ) : Bands :=
  fun j => s * sizes (b/s) (c/s) (x^s) r j

variable {b c s x : ℝ} {n : ℕ}

theorem cut_strict (hb : 0 < b) (hc : b < c) : StrictMono (cut b c) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · exact hb
  · exact hc

theorem sites_eq (hx : 1 < x) (hs : 0 < s) (c : ℝ) (W : ℕ) :
    sites (c/s) (x^s) W = sites c x W := by
  have hp : (x^s)^(c/s) = x^c := by
    rw [←Real.rpow_mul (zero_le_one.trans hx.le),mul_div_cancel₀ _ hs.ne']
  rw [sites,sites,fragmentPrimes,fragmentPrimes,hp]

theorem scale_norm (hx : 1 < x) (s : ℝ) (W : ℕ) :
    fragmentNormalization W (x^s) = s * fragmentNormalization W x := by
  rw [fragmentNormalization,fragmentNormalization,Real.log_rpow (zero_lt_one.trans hx)]
  ring

theorem single_eq (hx : 1 < x) (hs : 0 < s) (l u : ℝ) (r : ℕ) :
    s * (((primeLogConfiguration (x^s) r).restrict (Set.Ioc (l/s) (u/s))).mass : ℝ) =
      (((primeLogConfiguration x r).restrict (Set.Ioc l u)).mass : ℝ) := by
  have he := restricted_configuration_mass (x^s) r (Real.one_lt_rpow hx hs)
    (Set.Ioc (l/s) (u/s)) measurableSet_Ioc
  have hd := restricted_configuration_mass x r hx (Set.Ioc l u) measurableSet_Ioc
  rw [he,hd,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Real.log_rpow (zero_lt_one.trans hx),div_mul_eq_div_div_swap]
  simp only [Set.mem_Ioc,div_lt_div_iff_of_pos_right hs,div_le_div_iff_of_pos_right hs,
    mul_ite,mul_zero,mul_div_cancel₀ _ hs.ne']

theorem sizes_eq (hx : 1 < x) (hs : 0 < s) (b c : ℝ) (r : ℕ) :
    scaled b c s x r = sizes b c x r := by
  funext j
  fin_cases j
  · have h := single_eq hx hs 0 b r
    rw [zero_div] at h
    exact h
  exact single_eq hx hs b c r

def harmonic (b c s x : ℝ) (W : ℕ) (K : Table n → ℝ) :=
  (fragmentNormalization W (x^s) ^ n)⁻¹ *
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => sites (c/s) (x^s) W),
      (∏ i, (Nat.totient (r i) : ℝ)⁻¹) *
       (if Squarefree (∏ i, r i) then K (fun i => scaled b c s x (r i)) else 0)
def original (b c x : ℝ) (W : ℕ) (K : Table n → ℝ) :=
  (fragmentNormalization W x ^ n)⁻¹ *
    ∑ r ∈ Fintype.piFinset (fun _ : Fin n => sites c x W),
      (∏ i, (Nat.totient (r i) : ℝ)⁻¹) *
       (if Squarefree (∏ i, r i) then K (fun i => sizes b c x (r i)) else 0)

theorem harmonic_eq (hx : 1 < x) (hs : 0 < s) (b c : ℝ) (W : ℕ) (K : Table n → ℝ) :
    harmonic b c s x W K = (s ^ n)⁻¹ * original b c x W K := by
  unfold harmonic original
  simp_rw [sites_eq hx hs,sizes_eq hx hs,scale_norm hx,mul_pow,mul_inv_rev]
  ring

theorem rho_eq (hx : 1 < x) (b c : ℝ) (W : ℕ) (K : Table n → ℝ) :
    harmonic b c rho x W K = (rho ^ n)⁻¹ * original b c x W K :=
  harmonic_eq hx rho_positive b c W K

#print axioms PrimeGap186.restricted_configuration_mass
#print axioms cut_strict
#print axioms sites_eq
#print axioms scale_norm
#print axioms single_eq
#print axioms sizes_eq
#print axioms harmonic_eq
#print axioms rho_eq
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §2. The occurrence count uses the
actual weighted configuration. The total and small masses are measured on
the same sample, including its zero-count stratum. -/
open MeasureTheory PrimeGap186
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config added added_coe added_mass)

def law (c : ℝ) : Measure Config :=
  ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * c) • fragmentLaw c
def small (b : ℝ) (X : Config) := (X : Measure ℝ).real (Set.Iic b)
def length (X : Config) := (X.mass : ℝ)
def count (b : ℝ) (X : Config) :=
  ∫⁻ u in Set.Ioi b, ENNReal.ofReal (1/u) ∂(X : Measure ℝ)
def level (b : ℝ) (k : ℕ) := {X : Config | count b X = k}
def read (b : ℝ) (X : Config) : ℝ × ℝ := (length X,small b X)
variable {b c u : ℝ}

instance (c : ℝ) : IsFiniteMeasure (law c) := by
  have : IsProbabilityMeasure (fragmentLaw c) := fragmentLaw_isProbabilityMeasure c
  exact (fragmentLaw c).smul_finite ENNReal.ofReal_ne_top

theorem small_meas (b : ℝ) : Measurable (small b) :=
  ((Measure.measurable_coe measurableSet_Iic).comp measurable_subtype_coe).ennreal_toReal
theorem length_meas : Measurable length := Partition.axisMass_meas
theorem read_meas (b : ℝ) : Measurable (read b) :=
  length_meas.prodMk (small_meas b)

theorem count_meas (b : ℝ) : Measurable (count b) := by
  let f : Insertion.Test := fun z =>
    (Set.Ioi b).indicator (fun u => ENNReal.ofReal (1/u)) z.2
  have hf : Measurable f :=
    ((measurable_const.div measurable_id).ennreal_ofReal.indicator measurableSet_Ioi).comp
      measurable_snd
  have he : count b = Insertion.weighted f := by
    funext X
    exact (lintegral_indicator measurableSet_Ioi _).symm
  rw [he]
  exact Insertion.weighted_meas hf

theorem level_meas (b : ℝ) (k : ℕ) : MeasurableSet (level b k) :=
  measurableSet_eq_fun (count_meas b) measurable_const

theorem zero_iff (hb : 0 < b) (X : Config) :
    X ∈ level b 0 ↔ (X : Measure ℝ) (Set.Ioi b) = 0 := by
  change count b X = ((0 : ℕ) : ℝ≥0∞) ↔ _
  rw [count,Nat.cast_zero,setLIntegral_eq_zero_iff (f:=fun u : ℝ => ENNReal.ofReal (1/u)) measurableSet_Ioi
    (measurable_const.div measurable_id).ennreal_ofReal,measure_eq_zero_iff_ae_notMem]
  constructor
  · intro h
    filter_upwards [h] with u hu
    exact fun he => (ENNReal.ofReal_ne_zero_iff.mpr (one_div_pos.mpr (hb.trans he))) (hu he)
  intro h
  filter_upwards [h] with _ hu
  exact fun h => (hu h).elim

theorem level_zero (hb : 0 < b) (hc : b ≤ c) :
    (law c).restrict (level b 0) = law b := by
  have he : level b 0 = {X : Config | (X : Measure ℝ) (Set.Ioi b) = 0} :=
    Set.ext (zero_iff hb)
  rw [he]
  exact (fragmentLaw_full_configuration_cap_restriction c b hb hc).2

theorem small_insert (X : Config) (hu : b < u) : small b (added X u) = small b X := by
  rw [small,small,Measure.real,Measure.real,added_coe,Measure.add_apply,
    Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Iic,
      Set.indicator_of_notMem (show u ∉ Set.Iic b from not_le_of_gt hu),smul_zero,add_zero]

theorem read_insert (X : Config) (hb : 0 < b) (hu : b < u) :
    read b (added X u) = (length X + u,small b X) := by
  rw [read,small_insert X hu,length,length,added_mass X (hb.trans hu).le]

theorem count_insert (X : Config) (hb : 0 < b) (hu : b < u) :
    count b (added X u) = count b X + 1 := by
  have hp := hb.trans hu
  rw [count,count,added_coe,Measure.restrict_add,lintegral_add_measure,Measure.restrict_smul,
    restrict_dirac,ite_eq_left (show u ∈ Set.Ioi b from hu),lintegral_smul_measure,
    lintegral_dirac,smul_eq_mul,←ENNReal.ofReal_mul hp.le,mul_one_div_cancel hp.ne',
    ENNReal.ofReal_one]

theorem level_insert (X : Config) (k : ℕ) (hb : 0 < b) (hu : b < u) :
    added X u ∈ level b (k+1) ↔ X ∈ level b k := by
  simp only [level,Set.mem_ofPred_eq,count_insert X hb hu,Nat.cast_add,Nat.cast_one]
  exact ENNReal.add_left_inj ENNReal.one_ne_top

#print axioms PrimeGap186.fragmentLaw_full_configuration_cap_restriction
#print axioms small_meas
#print axioms length_meas
#print axioms read_meas
#print axioms count_meas
#print axioms level_meas
#print axioms zero_iff
#print axioms level_zero
#print axioms small_insert
#print axioms read_insert
#print axioms count_insert
#print axioms level_insert
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §2. Insert a point from the actual
physical band (b,c], then integrate over all unchanged configurations. -/
open MeasureTheory PrimeGap186
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config Test weighted fresh added added_meas weighted_insert)

def price (u : ℝ) := ENNReal.ofReal (1/u)
def test (b : ℝ) (G : Config → ℝ≥0∞) : Test :=
  fun z => (Set.Ioi b).indicator price z.2 * G z.1
variable {b c : ℝ} {G : Config → ℝ≥0∞}

theorem price_meas : Measurable price :=
  (measurable_const.div measurable_id).ennreal_ofReal
theorem test_meas (b : ℝ) (hg : Measurable G) : Measurable (test b G) :=
  ((price_meas.indicator measurableSet_Ioi).comp measurable_snd).mul (hg.comp measurable_fst)

theorem read_count (b : ℝ) (G : Config → ℝ≥0∞) (X : Config) :
    weighted (test b G) X = count b X * G X := by
  change (∫⁻ u, (Set.Ioi b).indicator price u * G X ∂(X : Measure ℝ)) = _
  rw [lintegral_mul_const (G X) (price_meas.indicator measurableSet_Ioi),
    lintegral_indicator measurableSet_Ioi]
  rfl

theorem fresh_count (hb : 0 < b) (c : ℝ) (G : Config → ℝ≥0∞) (X : Config) :
    fresh c (test b G) X =
      ∫⁻ u in Set.Ioc b c, price u * G (added X u) ∂volume := by
  have he : Set.Ioi b ∩ Set.Ioc 0 c = Set.Ioc b c := by
    ext u
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hb.trans h.1,h.2⟩⟩
  have h (u : ℝ) : test b G (added X u,u) =
      (Set.Ioi b).indicator (fun q => price q * G (added X q)) u := by
    by_cases h : u ∈ Set.Ioi b <;> simp [test,h]
  unfold fresh
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,he]

theorem insert_law (c : ℝ) {f : Test} (hf : Measurable f) :
    (∫⁻ X, weighted f X ∂law c) = ∫⁻ X, fresh c f X ∂law c := by
  rw [law,lintegral_smul_measure,lintegral_smul_measure,weighted_insert c hf]

theorem count_integral (hb : 0 < b) (c : ℝ) (hg : Measurable G) :
    (∫⁻ X, count b X * G X ∂law c) =
    ∫⁻ u in Set.Ioc b c, price u * (∫⁻ X, G (added X u) ∂law c) ∂volume := by
  have he := insert_law c (test_meas b hg)
  simp_rw [read_count,fresh_count hb] at he
  have hm : Measurable (fun z : Config × ℝ => price z.2 * G (added z.1 z.2)) :=
    (price_meas.comp measurable_snd).mul (hg.comp (added_meas measurable_fst measurable_snd))
  rw [he,lintegral_lintegral_swap (f:=fun X u => price u * G (added X u)) hm.aemeasurable]
  apply lintegral_congr
  intro u
  exact lintegral_const_mul _ (hg.comp (added_meas measurable_id measurable_const))

theorem no_fixed_atom (c q : ℝ) : ∀ᵐ X : Config ∂law c, (X : Measure ℝ) {q} = 0 := by
  let f : Test := fun z => ({q} : Set ℝ).indicator 1 z.2
  have hf : Measurable f :=
    (measurable_const.indicator (measurableSet_singleton q)).comp measurable_snd
  have h₀ (X : Config) : weighted f X = (X : Measure ℝ) {q} :=
    lintegral_indicator_one (measurableSet_singleton q)
  have h₁ (X : Config) : fresh c f X = 0 := by
    unfold fresh f
    rw [lintegral_indicator_one (measurableSet_singleton q),measure_singleton]
  have he := insert_law c hf
  simp_rw [h₀,h₁,lintegral_zero] at he
  exact (lintegral_eq_zero_iff
    ((Measure.measurable_coe (measurableSet_singleton q)).comp measurable_subtype_coe)).mp he

#print axioms price_meas
#print axioms test_meas
#print axioms read_count
#print axioms fresh_count
#print axioms insert_law
#print axioms count_integral
#print axioms no_fixed_atom
end
end PrimeGap37.Helmert.SmallTail

end

section


/-! target168_helmcert_smalltail.md §3. Exact zero-count Dickman density
and recursion for the same total and the same unmarked remainder. -/
open MeasureTheory PrimeGap186
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallTail
noncomputable section
open Insertion (Config added)
abbrev Response := ℝ × ℝ → ℝ≥0∞
def shift (u : ℝ) (f : Response) : Response := fun z => f (z.1 + u,z.2)
def slice (b c : ℝ) (k : ℕ) (f : Response) :=
  ∫⁻ X in level b k, f (read b X) ∂law c
def profile (b r : ℝ) := ENNReal.ofReal (dickmanRho (r/b))
variable {b c : ℝ} {f : Response}

theorem shift_meas (u : ℝ) (hf : Measurable f) : Measurable (shift u f) :=
  hf.comp ((measurable_fst.add_const _).prodMk measurable_snd)
theorem profile_meas (b : ℝ) : Measurable (profile b) :=
  (dickmanRho_analytic.2.2.2.1.comp (measurable_id.div_const _)).ennreal_ofReal

theorem small_zero (hb : 0 < b) {X : Config} (hx : X ∈ level b 0) :
    small b X = length X := by
  have he := measure_add_measure_compl (μ:=(X : Measure ℝ)) (measurableSet_Iic (a:=b))
  rw [Set.compl_Iic,(zero_iff hb X).mp hx,add_zero] at he
  exact congrArg ENNReal.toReal he

theorem cap_mass (hb : 0 < b) :
    (law b).map length = (volume.restrict (Set.Ici 0)).withDensity (profile b) := by
  rw [law,Measure.map_smul _ length_meas.aemeasurable]
  exact normalized_fragmentLaw_mass_eq_dickman b hb

theorem slice_zero (hb : 0 < b) (hc : b ≤ c) (hf : Measurable f) :
    slice b c 0 f = ∫⁻ r in Set.Ici (0:ℝ), profile b r * f (r,r) ∂volume := by
  have hm : Measurable (fun r : ℝ => f (r,r)) := hf.comp (measurable_id.prodMk measurable_id)
  have he : slice b c 0 f = ∫⁻ X in level b 0, f (length X,length X) ∂law c := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (level_meas b 0)] with X hX
    rw [read,small_zero hb hX]
  rw [he,level_zero hb hc,←lintegral_map hm length_meas,cap_mass hb,
    lintegral_withDensity_eq_lintegral_mul _ (profile_meas b) hm]
  rfl

theorem slice_mul (b c : ℝ) (k : ℕ) (f : Response) :
    (k : ℝ≥0∞) * slice b c k f =
      ∫⁻ X, count b X * (level b k).indicator (f ∘ read b) X ∂law c := by
  rw [slice,←lintegral_indicator (level_meas b k),
    ←lintegral_const_mul' _ _ (ENNReal.natCast_ne_top k)]
  apply lintegral_congr
  intro X
  by_cases he : X ∈ level b k
  · rw [show count b X = k from he]
    rfl
  simp [he]

theorem slice_shift (hb : 0 < b) (c : ℝ) (k : ℕ) (f : Response) {u : ℝ} (hu : b < u) :
    (∫⁻ X, (level b (k+1)).indicator (f ∘ read b) (added X u) ∂law c) =
      slice b c k (shift u f) := by
  rw [slice,←lintegral_indicator (level_meas b k)]
  apply lintegral_congr
  intro X
  by_cases he : X ∈ level b k
  · rw [Set.indicator_of_mem ((level_insert X k hb hu).mpr he),Set.indicator_of_mem he,
      Function.comp_apply,read_insert X hb hu]
    rfl
  rw [Set.indicator_of_notMem (mt (level_insert X k hb hu).mp he),
    Set.indicator_of_notMem he]

theorem slice_succ (hb : 0 < b) (c : ℝ) (k : ℕ) (hf : Measurable f) :
    ((k : ℝ≥0∞)+1) * slice b c (k+1) f =
      ∫⁻ u in Set.Ioc b c, price u * slice b c k (shift u f) ∂volume := by
  have he := slice_mul b c (k+1) f
  rw [Nat.cast_add,Nat.cast_one,count_integral hb c
    ((hf.comp (read_meas b)).indicator (level_meas b (k+1)))] at he
  refine he.trans (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [slice_shift hb c k f hu.1]

#print axioms PrimeGap186.normalized_fragmentLaw_mass_eq_dickman
#print axioms shift_meas
#print axioms profile_meas
#print axioms small_zero
#print axioms cap_mass
#print axioms slice_zero
#print axioms slice_mul
#print axioms slice_shift
#print axioms slice_succ
end
end PrimeGap37.Helmert.SmallTail

end
