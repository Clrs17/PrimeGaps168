import Target168GateAuditMeasure
section


/-! target168_gateaudit_spectrum.md §2. Last prime in the closed
integer interval, and the distance of its exponent from the simplex. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

def tight (n : ℕ) : Set (cube n) := Set.Icc (fun _ => delta) (fun _ => 2)
def snocN (p : listN n) (q : ℕ) : listN (n+1) := Fin.snoc p q

theorem tight_compact (n : ℕ) : IsCompact (tight n) := isCompact_Icc

theorem as_prod (p : listN n) (q : ℕ) : d (snocN p q) = d p * q := by
  rw [d,Fin.prod_univ_castSucc]
  simp only [snocN,Fin.snoc_castSucc,Fin.snoc_last,d]

theorem as_logs (x : ℝ) (p : listN n) (q : ℕ) :
    logs x (snocN p q) = append (logs x p) (Real.logb x (q:ℝ)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp only [logs,snocN,append,Fin.snoc_castSucc,Fin.snoc_last]

theorem final_iff (hx : 1 < x) {p : listN n} (_hp : p ∈ tuples n x) (q : ℕ) :
    q ∈ finals x p ↔ delta ≤ residual (logs x p) ∧ q.Prime ∧
      x / (d p:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ 2*x/(d p:ℝ) := by
  have hx' := zero_lt_one.trans hx
  rw [finals]
  split_ifs with h
  · rw [closed,Finset.mem_filter,Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff (by positivity)]
    tauto
  simp [h]

theorem final_exponent (hx : 1 < x) {p : listN n} (hp : p ∈ tuples n x) {q : ℕ}
    (hq : q ∈ finals x p) :
    residual (logs x p) ≤ Real.logb x (q:ℝ) ∧
      Real.logb x (q:ℝ) ≤ residual (logs x p) + Real.logb x 2 := by
  have hx' := zero_lt_one.trans hx
  have hd := d_pos hx hp
  obtain ⟨_,hqp,hL,hU⟩ := (final_iff hx hp q).mp hq
  have h₁ := Real.logb_le_logb_of_le hx (div_pos hx' hd) hL
  have h₂ := Real.logb_le_logb_of_le hx (Nat.cast_pos.mpr hqp.pos) hU
  rw [Real.logb_div hx'.ne' hd.ne',Real.logb_self_eq_one hx] at h₁
  rw [Real.logb_div (mul_pos (by norm_num) hx').ne' hd.ne',
    Real.logb_mul (by norm_num) hx'.ne',Real.logb_self_eq_one hx] at h₂
  rw [residual_eq hx hp]
  exact ⟨h₁,by linarith⟩

theorem tight_snoc (hx : 1 < x) {p : listN n} (hp : p ∈ tuples n x)
    {u : ℝ} (hl : delta ≤ u) (hu : u ≤ 2) : append (logs x p) u ∈ tight (n+1) := by
  have h (i : Fin (n+1)) :
      delta ≤ append (logs x p) u i ∧ append (logs x p) u i ≤ 2 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [append,Fin.snoc_last]
      exact ⟨hl,hu⟩
    rw [append,Fin.snoc_castSucc]
    have hh := (tuple_entries hx hp j).2
    exact ⟨le_trans (by norm_num [delta,eta]) hh.1,hh.2.le⟩
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem pair_tight (hx : 1 < x) (hb : Real.logb x 2 ≤ 1)
    {p : listN n} (hp : p ∈ tuples n x) {q : ℕ} (hq : q ∈ finals x p) :
    logs x (snocN p q) ∈ tight (n+1) ∧ finish (logs x p) ∈ tight (n+1) := by
  have hu := ((final_iff hx hp q).mp hq).1
  have hu' : residual (logs x p) ≤ 1 :=
    sub_le_self _ (Finset.sum_nonneg fun i _ => eta_pos.le.trans (tuple_entries hx hp i).2.1)
  obtain ⟨hl,hr⟩ := final_exponent hx hp hq
  rw [as_logs]
  exact ⟨tight_snoc hx hp (hu.trans hl) (by linarith),
    tight_snoc hx hp hu (by linarith)⟩

theorem pair_distance (hx : 1 < x) {p : listN n} (hp : p ∈ tuples n x)
    {q : ℕ} (hq : q ∈ finals x p) :
    dist (logs x (snocN p q)) (finish (logs x p)) ≤ Real.logb x 2 := by
  obtain ⟨hl,hr⟩ := final_exponent hx hp hq
  have hb : 0 ≤ Real.logb x 2 := by linarith
  rw [as_logs,dist_pi_le_iff hb]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [finish,append,Fin.snoc_last,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  simp only [finish,append,Fin.snoc_castSucc,dist_self,hb]

theorem last_uniform (g : Probe n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ p ∈ tuples n x, ∀ q ∈ finals x p,
      |g (logs x (snocN p q)) - g (finish (logs x p))| ≤ ε := by
  obtain ⟨r,hr,hg⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((tight_compact (n+1)).uniformContinuousOn_of_continuous g.continuous.continuousOn) ε hε
  have h : Tendsto (fun x => Real.logb x 2) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),h.eventually_le_const hr,
    h.eventually_le_const zero_lt_one] with x hx hr' hu
  intro p hp q hq
  obtain ⟨h₁,h₂⟩ := pair_tight hx hu hp hq
  rw [←Real.dist_eq]
  exact hg _ h₁ _ h₂ ((pair_distance hx hp hq).trans hr')

#print axioms tight_compact
#print axioms as_prod
#print axioms as_logs
#print axioms final_iff
#print axioms final_exponent
#print axioms tight_snoc
#print axioms pair_tight
#print axioms pair_distance
#print axioms last_uniform
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §§2–3. Exact ordered tuples,
including the full closed final-prime interval. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

def join (n : ℕ) : (Σ _ : listN n, ℕ) ↪ listN (n+1) where
  toFun v := snocN v.1 v.2
  inj' := by
    rintro ⟨p,q⟩ ⟨r,s⟩ h
    obtain ⟨rfl,rfl⟩ := Fin.snoc_injective2 (show snocN p q = snocN r s from h)
    rfl
def ordered (n : ℕ) (x : ℝ) : Finset (listN (n+1)) :=
  ((tuples n x).sigma (fun p => finals x p)).map (join n)

theorem ordered_iff (x : ℝ) (v : listN (n+1)) :
    v ∈ ordered n x ↔ ∃ p ∈ tuples n x, ∃ q ∈ finals x p, snocN p q = v := by
  rw [ordered,Finset.mem_map]
  constructor
  · rintro ⟨⟨p,q⟩,hpq,hv⟩
    exact ⟨p,(Finset.mem_sigma.mp hpq).1,q,(Finset.mem_sigma.mp hpq).2,hv⟩
  rintro ⟨p,hp,q,hq,hv⟩
  exact ⟨⟨p,q⟩,Finset.mem_sigma.mpr ⟨hp,hq⟩,hv⟩

theorem ordered_sum (x : ℝ) (g : listN (n+1) → ℝ) :
    (∑ v ∈ ordered n x, g v) = ∑ p ∈ tuples n x, ∑ q ∈ finals x p, g (snocN p q) := by
  rw [ordered,Finset.sum_map,Finset.sum_sigma]
  rfl

theorem ordered_prime (hx : 1 < x) {v : listN (n+1)} (hv : v ∈ ordered n x)
    (i : Fin (n+1)) : (v i).Prime := by
  obtain ⟨p,hp,q,hq,rfl⟩ := (ordered_iff x v).mp hv
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [snocN,Fin.snoc_last]
    exact ((final_iff hx hp q).mp hq).2.1
  rw [snocN,Fin.snoc_castSucc]
  exact (tuple_entries hx hp j).1

theorem ordered_prod (hx : 1 < x) {v : listN (n+1)} (hv : v ∈ ordered n x) :
    (d v : ℝ) ∈ Set.Icc x (2*x) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := (ordered_iff x v).mp hv
  obtain ⟨_,_,hl,hr⟩ := (final_iff hx hp q).mp hq
  have hd := d_pos hx hp
  rw [as_prod,Nat.cast_mul,mul_comm (d p:ℝ)]
  exact ⟨(div_le_iff₀ hd).mp hl,(le_div_iff₀ hd).mp hr⟩

def orderAtom (x : ℝ) (v : listN n) : FiniteMeasure (cube n) :=
  ⟨Measure.dirac (logs x v),by infer_instance⟩
def orderMeasure (n : ℕ) (x : ℝ) : FiniteMeasure (cube (n+1)) :=
  (Real.log x/x).toNNReal • ∑ v ∈ ordered n x, orderAtom x v

theorem order_integral (hx : 1 < x) (g : cube (n+1) → ℝ) :
    (∫ z, g z ∂(orderMeasure n x : Measure (cube (n+1)))) =
      Real.log x/x * ∑ v ∈ ordered n x, g (logs x v) := by
  rw [orderMeasure,FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,
    NNReal.smul_def,Real.coe_toNNReal _ (div_nonneg (Real.log_nonneg hx.le)
      (zero_lt_one.trans hx).le),smul_eq_mul,FiniteMeasure.toMeasure_sum,
    integral_finsetSum_measure]
  · refine congrArg (Real.log x/x * ·) (Finset.sum_congr rfl (fun v _ => ?_))
    exact integral_dirac g (logs x v)
  intro v _
  exact integrable_dirac (a:=logs x v) (by finiteness)

#print axioms ordered_iff
#print axioms ordered_sum
#print axioms ordered_prime
#print axioms ordered_prod
#print axioms order_integral
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §2. Uniform transport of the last
coordinate for continuous tests, then weak convergence of the actual
prime-tuple measure. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

theorem change_last (hx : 1 < x) (g : Probe n) (ε : ℝ)
    (hu : ∀ p ∈ tuples n x, ∀ q ∈ finals x p,
      |g (logs x (snocN p q)) - g (finish (logs x p))| ≤ ε) :
    |(∫ z, g z ∂(orderMeasure n x : Measure (cube (n+1)))) - settled x g| ≤
      (∑ p ∈ tuples n x, endMass x p) * ε := by
  rw [order_integral hx,ordered_sum,Finset.mul_sum,settled,
    ←Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
  have h0 : 0 ≤ Real.log x/x := div_nonneg (Real.log_nonneg hx.le) (zero_lt_one.trans hx).le
  rw [endMass,mul_assoc,mul_assoc,←mul_sub,abs_mul,abs_of_nonneg h0]
  apply mul_le_mul_of_nonneg_left _ h0
  have hc (a : ℝ) : ((finals x p).card : ℝ)*a = ∑ _ ∈ finals x p, a := by
    simp only [Finset.sum_const,nsmul_eq_mul]
  rw [hc,hc,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (hu p hp))

theorem change_zero (hn : 0 < n) (g : Probe n) :
    Tendsto (fun x : ℝ =>
      (∫ z, g z ∂(orderMeasure n x : Measure (cube (n+1)))) - settled x g) atTop (𝓝 0) := by
  obtain ⟨M,hM,hm⟩ := endMass_bounded hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := div_pos (half_pos hε) hM
  filter_upwards [eventually_gt_atTop (1:ℝ),hm,last_uniform g h] with x hx hxM hu
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt (change_last hx g _ hu)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxM h.le) ?_)
  rw [mul_div_cancel₀ _ hM.ne']
  exact half_lt_self hε

theorem order_weak (hn : 0 < n) :
    Tendsto (orderMeasure n) atTop (𝓝 (simplex n)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simpa only [sub_add_cancel,zero_add] using (change_zero hn g).add (settled_limit hn g)

theorem normalized_integral (μ : FiniteMeasure (cube n)) (g : cube n → ℝ) :
    (μ.mass : ℝ) * (∫ z, g z ∂(μ.normalize : Measure (cube n))) =
      ∫ z, g z ∂(μ : Measure (cube n)) := by
  have h : μ.mass • (μ.normalize : Measure (cube n)) = (μ : Measure (cube n)) := by
    have h' := congrArg (fun ν : FiniteMeasure (cube n) => (ν : Measure (cube n)))
      μ.self_eq_mass_smul_normalize
    simpa only [FiniteMeasure.toMeasure_smul,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using h'.symm
  rw [←h,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]

theorem order_tests (hn : 0 < n) (g : cube (n+1) → ℝ) (hg : Measurable g)
    (hb : Bornology.IsBounded (Set.range g))
    (hc : ∀ᵐ z ∂(simplex n : Measure (cube (n+1))), ContinuousAt g z) :
    Tendsto (fun x : ℝ => ∫ z, g z ∂(orderMeasure n x : Measure (cube (n+1)))) atTop
      (𝓝 (∫ z, g z ∂(simplex n : Measure (cube (n+1))))) := by
  have h := order_weak hn
  have hm : Tendsto (fun x => ((orderMeasure n x).mass : ℝ)) atTop (𝓝 ((simplex n).mass:ℝ)) :=
    NNReal.tendsto_coe.mpr h.mass
  by_cases h0 : simplex n = 0
  · rw [h0] at hm ⊢
    simp only [FiniteMeasure.zero_mass,NNReal.coe_zero] at hm
    simp only [FiniteMeasure.toMeasure_zero,integral_zero_measure]
    obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hb
    have hb' := hm.const_mul C
    rw [mul_zero] at hb'
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hb'
    refine .of_forall (fun x => ?_)
    rw [FiniteMeasure.mass,←FiniteMeasure.measureReal_eq_coe_coeFn]
    exact norm_integral_le_of_norm_le_const (.of_forall fun z => hC _ ⟨z,rfl⟩)
  have hcn : ∀ᵐ z ∂((simplex n).normalize : Measure (cube (n+1))), ContinuousAt g z := by
    rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ h0]
    exact Measure.ae_smul_measure hc _
  have ht := PrimeGap186.tendsto_integral_of_weak_convergence
    (FiniteMeasure.tendsto_normalize_of_tendsto h h0) g hg hb hcn
  simpa only [normalized_integral] using hm.mul ht

theorem ordered_limit (hn : 0 < n) (g : cube (n+1) → ℝ) (hg : Measurable g)
    (hb : Bornology.IsBounded (Set.range g))
    (hc : ∀ᵐ t ∂multi n, ContinuousAt g (finish t)) :
    Tendsto (fun x : ℝ => Real.log x/x * ∑ v ∈ ordered n x, g (logs x v)) atTop
      (𝓝 (∫ t in box n, density t * (tail t * g (finish t)))) := by
  have h := order_tests hn g hg hb (simplex_ae (IsGδ.setOfPred_continuousAt g).measurableSet hc)
  rw [simplex_integral _ hg,multi_integral] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  exact order_integral hx g

#print axioms change_last
#print axioms change_zero
#print axioms order_weak
#print axioms normalized_integral
#print axioms order_tests
#print axioms ordered_limit
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §3. For an ordered tuple the
zero-diagonal condition agrees exactly with squarefreeness. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

open Finset
variable {v : listN n}

theorem prod_pos (hv : ∀ i, (v i).Prime) : 0 < d v :=
  Finset.prod_pos (fun i _ => (hv i).pos)

theorem entry_dvd (v : listN n) (i : Fin n) : v i ∣ d v :=
  dvd_prod_of_mem _ (mem_univ i)

theorem entry_mem (hv : ∀ i, (v i).Prime) (i : Fin n) : v i ∈ (d v).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hv i,entry_dvd v i,(prod_pos hv).ne'⟩

theorem sf_inj (hv : ∀ i, (v i).Prime) (hs : Squarefree (d v)) :
    Function.Injective v := by
  intro i j he
  by_contra hij
  have h := Finset.prod_dvd_prod_of_subset ({i,j} : Finset (Fin n)) univ v (subset_univ _)
  rw [prod_insert (by simpa using hij),prod_singleton,he] at h
  exact (hv j).not_isUnit (hs _ h)

theorem inj_sf (hv : ∀ i, (v i).Prime) (hi : Function.Injective v) :
    Squarefree (d v) := by
  apply squarefree_prod_of_pairwise_isCoprime _ (fun i _ => (hv i).squarefree)
  intro i _ j _ h
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hv i) (hv j)).mpr (hi.ne h))

theorem entries (hv : ∀ i, (v i).Prime) (hi : Function.Injective v) :
    (d v).primeFactors = univ.map ⟨v,hi⟩ := by
  let e : Fin n ↪ ℕ := ⟨v,hi⟩
  have hp : ∀ a ∈ univ.map e, a.Prime := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    exact hv i
  have h := Nat.primeFactors_prod hp
  rw [prod_map] at h
  exact h

theorem card_entries (hv : ∀ i, (v i).Prime) (hs : Squarefree (d v)) :
    (d v).primeFactors.card = n := by
  rw [entries hv (sf_inj hv hs),card_map,card_univ,Fintype.card_fin]

theorem prime_excluded (hn : 2 ≤ n) (hv : ∀ i, (v i).Prime) : ¬(d v).Prime := by
  intro hp
  have h := card_entries hv hp.squarefree
  rw [hp.primeFactors,card_singleton] at h
  omega

theorem logs_inj (hx : 1 < x) (hv : ∀ i, (v i).Prime) :
    Function.Injective (logs x v) ↔ Function.Injective v := by
  constructor
  · exact fun h i j h' => h (by simp only [logs,h'])
  intro hi i j h
  have eq : x ^ logs x v i = x ^ logs x v j := congrArg (fun t => x ^ t) h
  have hr (k : Fin n) : x ^ logs x v k = (v k : ℝ) :=
    Real.rpow_logb (zero_lt_one.trans hx) hx.ne' (Nat.cast_pos.mpr (hv k).pos)
  rw [hr,hr] at eq
  exact hi (Nat.cast_injective (R:=ℝ) eq)

theorem ordered_nat {x : ℕ} (hx : 1 < x) {v : listN (n+1)}
    (hv : v ∈ ordered n x) : d v ∈ Icc x (2*x) := by
  have h := ordered_prod (x:=(x:ℝ)) (by exact_mod_cast hx) hv
  rw [Set.mem_Icc] at h
  exact mem_Icc.mpr (by exact_mod_cast h)

#print axioms prod_pos
#print axioms entry_dvd
#print axioms entry_mem
#print axioms sf_inj
#print axioms inj_sf
#print axioms entries
#print axioms card_entries
#print axioms prime_excluded
#print axioms logs_inj
#print axioms ordered_nat
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §§2–3. Every ordering of each
nonzero actual composite label passes the auxiliary prefix test. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

open Finset
open GateAuditOrdinary (cut)
open RoughHilbert (rough)
variable {X m : ℕ}

theorem above_eta {p : ℕ} (hp : cut X .small < p) : (X:ℝ)^eta < p :=
  (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg X) eta)).mp hp

theorem band_exact (hx : 2 < X) {p : ℕ} (hp : p.Prime)
    (hL : cut X .small < p) (hU : p ≤ 2*X) : p ∈ primes X := by
  have h : (2:ℝ) < X := by exact_mod_cast hx
  rw [primes,band,mem_filter,Nat.mem_primesBelow,Nat.lt_ceil]
  refine ⟨⟨?_,hp⟩,(above_eta hL).le⟩
  have hu : (p:ℝ) ≤ 2*X := by exact_mod_cast hU
  rw [Real.rpow_two]
  nlinarith

theorem prefix_cut (hx : 1 < x) (hδ : 2 ≤ x ^ delta) {p : listN n}
    (hp : p ∈ tuples n x) {q : ℕ} (hL : x^eta < (q:ℝ))
    (hU : (q:ℝ) ≤ 2*x/(d p:ℝ)) : delta ≤ residual (logs x p) := by
  have hx' := zero_lt_one.trans hx
  have hd := d_pos hx hp
  have hQ : 2 * x^delta ≤ (q:ℝ) := by
    calc
      _ ≤ x^delta * x^delta := mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg hx'.le _)
      _ = x^eta := by rw [←Real.rpow_add hx',delta_twice]
      _ ≤ _ := hL.le
  have hD : x^delta ≤ x/(d p:ℝ) := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
    rw [←mul_div_assoc]
    exact hQ.trans hU
  have h := (Real.le_logb_iff_rpow_le hx (div_pos hx' hd)).mpr hD
  rw [Real.logb_div hx'.ne' hd.ne',Real.logb_self_eq_one hx] at h
  rwa [residual_eq hx hp]

theorem complete_snoc (hx : 2 < X) (hδ : 2 ≤ (X:ℝ)^delta) (p : listN n) (q : ℕ)
    (hp : ∀ i, (snocN p q i).Prime)
    (hL : ∀ i, cut X .small < snocN p q i)
    (hm : d (snocN p q) ∈ Icc X (2*X)) : snocN p q ∈ ordered n X := by
  have h : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hi (i : Fin (n+1)) : snocN p q i ∈ primes X :=
    band_exact hx (hp i) (hL i)
      ((Nat.le_of_dvd (prod_pos hp) (entry_dvd _ i)).trans (mem_Icc.mp hm).2)
  have hP : p ∈ tuples n X := by
    apply Fintype.mem_piFinset.mpr
    intro i
    simpa only [snocN,Fin.snoc_castSucc] using hi i.castSucc
  have hd := d_pos h hP
  have hQ : q.Prime := by simpa only [snocN,Fin.snoc_last] using hp (Fin.last n)
  have hl : (X:ℝ)^eta < q :=
    above_eta (by simpa only [snocN,Fin.snoc_last] using hL (Fin.last n))
  rw [as_prod,mul_comm (d p),mem_Icc] at hm
  have hc : (X:ℝ) ≤ q*(d p:ℝ) ∧ (q:ℝ)*(d p:ℝ) ≤ 2*X := by exact_mod_cast hm
  have hu := (le_div_iff₀ hd).mpr hc.2
  exact (ordered_iff _ _).mpr ⟨p,hP,q,(final_iff h hP q).mpr
    ⟨prefix_cut h hδ hP hl hu,hQ,(div_le_iff₀ hd).mpr hc.1,hu⟩,rfl⟩

theorem complete (hx : 2 < X) (hδ : 2 ≤ (X:ℝ)^delta) (v : listN (n+1))
    (hv : ∀ i, (v i).Prime) (hr : rough (cut X .small) (d v))
    (hm : d v ∈ Icc X (2*X)) : v ∈ ordered n X := by
  have hL (i : Fin (n+1)) := hr _ (entry_mem hv i)
  have h := complete_snoc hx hδ (n:=n) (Fin.init v) (v (Fin.last n))
  simpa only [snocN,Fin.snoc_init_self] using h (by simpa only [snocN,Fin.snoc_init_self] using hv)
    (by simpa only [snocN,Fin.snoc_init_self] using hL)
    (by simpa only [snocN,Fin.snoc_init_self] using hm)

#print axioms above_eta
#print axioms band_exact
#print axioms prefix_cut
#print axioms complete_snoc
#print axioms complete
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §3. Exact multiplicity of a
squarefree product, accounting for all permutations and equal labels. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}

open Finset
open GateAuditOrdinary (cut)
open RoughHilbert (rough)
open GateAuditCenter (Test label)
variable {X m : ℕ}

abbrev Orders (k m : ℕ) := Fin k ≃ ↥m.primeFactors
def read (e : Orders n m) : listN n := fun i => (e i).val
def fibre (n X m : ℕ) := (ordered n X).filter (fun v => d v = m)

theorem read_prod (h : Squarefree m) (e : Orders n m) : d (read e) = m := by
  calc
    _ = ∏ z : ↥m.primeFactors, z.val := e.prod_comp (fun z => z.val)
    _ = ∏ p ∈ m.primeFactors, p := prod_attach _ (fun p => p)
    _ = m := Nat.prod_primeFactors_of_squarefree h

theorem as_order (hm : m.primeFactors.card = n) (h : Squarefree m)
    {v : listN n} (hv : ∀ i, (v i).Prime) (hd : d v = m) :
    ∃ e : Orders n m, read e = v := by
  let f : Fin n → ↥m.primeFactors := fun i => ⟨v i,by rw [←hd]; exact entry_mem hv i⟩
  have hi := sf_inj hv (by rw [hd]; exact h)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ he => hi (congrArg Subtype.val he),by simp [hm]⟩
  exact ⟨Equiv.ofBijective f hf,rfl⟩

theorem fibre_card (hx : 2 < X) (hδ : 2 ≤ (X:ℝ)^delta)
    (hm : m ∈ Icc X (2*X)) (hs : Squarefree m) (hr : rough (cut X .small) m)
    (hk : m.primeFactors.card = n+1) : (fibre n X m).card = (n+1).factorial := by
  have hx' : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  let e : Orders (n+1) m := Fintype.equivOfCardEq (by simp [hk])
  have h : (univ : Finset (Orders (n+1) m)).card = (n+1).factorial := by
    rw [card_univ,Fintype.card_equiv e,Fintype.card_fin]
  rw [←h]
  symm
  apply card_bij (fun e _ => read e)
  · intro f _
    have hd := read_prod hs f
    refine mem_filter.mpr ⟨complete hx hδ _
      (fun i => Nat.prime_of_mem_primeFactors (f i).property) ?_ ?_,hd⟩
    · rwa [hd]
    rwa [hd]
  · intro f _ g _ he
    exact Equiv.ext (fun i => Subtype.ext (congrFun he i))
  intro v hv
  obtain ⟨ho,hd⟩ := mem_filter.mp hv
  obtain ⟨f,hf⟩ := as_order hk hs (ordered_prime hx' ho) hd
  exact ⟨f,mem_univ _,hf⟩

theorem actual_fibre (hx : 2 < X) (hδ : 2 ≤ (X:ℝ)^delta)
    (n : ℕ) (q : Test) (hm : m ∈ Icc X (2*X)) :
    ((fibre n X m).card:ℝ) * label q X m =
      ((n+1).factorial:ℝ) * (if m.primeFactors.card = n+1 then label q X m else 0) := by
  by_cases hz : label q X m = 0
  · simp [hz]
  have hs : Squarefree m := by
    by_contra h
    exact hz (GateAuditCenter.off_sf q 1 h).2
  have hr : rough (cut X .small) m := by
    by_contra h
    exact hz (GateAuditCenter.off_rough q 1 (by omega) (mem_Icc.mp hm).1 h).2
  by_cases hk : m.primeFactors.card = n+1
  · rw [ite_eq_left hk,fibre_card hx hδ hm hs hr hk]
  have he : fibre n X m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨ho,hd⟩ := mem_filter.mp hv
    have hx' : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    apply hk
    rw [←hd]
    exact card_entries (ordered_prime hx' ho) (by rwa [hd])
  rw [ite_eq_right hk,he,card_empty,Nat.cast_zero,zero_mul,mul_zero]

def segment (n X : ℕ) (q : Test) : ℝ :=
  ∑ m ∈ Icc X (2*X), if m.primeFactors.card = n+1 then label q X m else 0

theorem factorial_sum (hx : 2 < X) (hδ : 2 ≤ (X:ℝ)^delta)
    (n : ℕ) (q : Test) :
    (∑ v ∈ ordered n X, label q X (d v)) = ((n+1).factorial:ℝ) * segment n X q := by
  have h : ∀ v ∈ ordered n X, d v ∈ Icc X (2*X) := fun _ hv => ordered_nat (by omega) hv
  rw [←sum_fiberwise_of_maps_to' h (label q X),segment,mul_sum]
  refine sum_congr rfl (fun m hm => ?_)
  rw [sum_const,nsmul_eq_mul]
  exact actual_fibre hx hδ n q hm

#print axioms read_prod
#print axioms as_order
#print axioms fibre_card
#print axioms actual_fibre
#print axioms factorial_sum
end
end PrimeGap37.GateAuditSpectrum

end
