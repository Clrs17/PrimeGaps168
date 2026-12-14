import Target168GateAuditOrdered
section


/-! target168_gateaudit_spectrum.md §3. Pull the actual RoughLabel and
GateAuditCenter.label functions back along ordered prime coordinates.
The indexing and coefficient tables are shared with RoughLabel. -/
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

abbrev SetN (n : ℕ) := Finset (Fin n)
def total (t : cube n) (D : SetN n) := ∑ i ∈ D, t i
def small (k : ℕ) (t : cube n) (D : SetN n) : Prop := total t D < a k
def inversion (k : ℕ) (t : cube n) (D : SetN n) : ℝ :=
  (-1:ℝ)^D.card * (1-∑ i ∈ D, RoughLabel.single k (t i))
def removable (k : ℕ) (t : cube n) (D : SetN n) : Prop :=
  ∃ i ∈ D, t i < zeta k ∧ small k t (D.erase i)
def minimalThree (k : ℕ) (t : cube n) (D : SetN n) : Prop :=
  D.card = 3 ∧ ∀ i ∈ D, small k t (D.erase i)
def lowCharge (k : ℕ) (t : cube n) (D : SetN n) : ℝ :=
  (alphaBeta[k-1]!).1 / (100:ℝ) +
    (alphaBeta[k-1]!).2 / (100:ℝ) / (5*a k-2)*(total t D-3/5) - 6
def mark (k : ℕ) (t : cube n) (D : SetN n) : ℝ :=
  if k ≤ 5 then if minimalThree k t D then lowCharge k t D else 0
  else if 2 ≤ D.card ∧ D.card ≤ 5 ∧ removable k t D then coeff k (D.card+3) else 0
def admissible (k : ℕ) (t : cube n) (U V Z : SetN n) : Prop :=
  U.Nonempty ∧ V.Nonempty ∧ Z.Nonempty ∧ small k t U ∧ small k t V ∧ small k t Z ∧
  (k ≤ 5 ∨ min (total t U) (min (total t V) (total t Z)) < edge k)
def colour (k : ℕ) (t : cube n) (U V Z : SetN n) : ℝ :=
  if admissible k t U V Z then (if k ≤ 5 then 2 else coeff k 4)/6 else 0
def three (k : ℕ) (t : cube n) (F : SetN n) : ℝ :=
  ∑ U ∈ F.powerset, ∑ V ∈ (F \ U).powerset, colour k t U V ((F \ U) \ V)
def full (k : ℕ) (t : cube n) (F : SetN n) : ℝ :=
  (∑ D ∈ F.powerset, if small k t D then inversion k t D else mark k t D) + three k t F
def support (k : ℕ) (t : cube n) : Prop :=
  (∀ i, lam k ≤ t i) ∧
    (∀ D ∈ (univ : SetN n).powerset, small k t D ∨ 1-a k < total t D)
def markA (k : ℕ) (t : cube n) : ℝ :=
  if 1 ≤ k ∧ k < 18 ∧ support k t then full k t univ else 0
def profile (r : Arm) (t : cube n) : ℝ :=
  ∑ D ∈ (univ : SetN n).powerset, (-1:ℝ)^D.card * max (1-total t D/radius r) 0
def analyticPair (t : cube n) := (profile .wide t,profile .terminal t)
def charge (q : Test) (t : cube n) : ℝ :=
  match q with
  | .single k => markA k t
  | .inner j k => markA j t * markA k t * (kernels (analyticPair t)).1
  | .last j => markA j t * (kernels (analyticPair t)).2
def test (q : Test) (t : cube n) : ℝ := if Function.Injective t then charge q t else 0

theorem total_cont (D : SetN n) : Continuous (fun t => total t D) := by
  unfold total
  fun_prop

theorem profile_cont (r : Arm) (n : ℕ) : Continuous (profile (n:=n) r) := by
  unfold profile total
  fun_prop

theorem pair_cont (n : ℕ) : Continuous (analyticPair (n:=n)) :=
  (profile_cont _ _).prodMk (profile_cont _ _)

#print axioms total_cont
#print axioms profile_cont
#print axioms pair_cont
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §3. Exact comparison of all
singletons, marked subsets and ordered tricolour partitions. -/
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

variable (k X : ℕ) (e : Fin n ↪ ℕ) (D : SetN n)
def sample (X : ℕ) (e : Fin n ↪ ℕ) : cube n := logs X e

theorem powers_map :
    (D.map e).powerset = D.powerset.map (mapEmbedding e).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨T,hT,rfl⟩ := mem_map.mp hS
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hT))
  simp only [card_map,card_powerset,le_refl]

theorem mass_map : RoughInner.mass X (D.map e) = total (sample X e) D := by
  rw [RoughInner.mass,sum_map]
  rfl

theorem small_map : RoughLabel.small k X (D.map e) ↔ small k (sample X e) D := by
  rw [RoughLabel.small,small,mass_map]

theorem inversion_map :
    RoughLabel.inversion k X (D.map e) = inversion k (sample X e) D := by
  rw [RoughLabel.inversion,inversion,card_map,sum_map]
  rfl

theorem removable_map :
    RoughLabel.removable k X (D.map e) ↔ removable k (sample X e) D := by
  constructor
  · rintro ⟨p,hp,h₁,h₂⟩
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hp
    rw [←map_erase,small_map] at h₂
    exact ⟨i,hi,h₁,h₂⟩
  rintro ⟨i,hi,h₁,h₂⟩
  exact ⟨e i,mem_map_of_mem _ hi,h₁,by rwa [←map_erase,small_map]⟩

theorem minimal_map :
    RoughLabel.minimalThree k X (D.map e) ↔ minimalThree k (sample X e) D := by
  rw [RoughLabel.minimalThree,minimalThree,card_map,forall_mem_map]
  simp_rw [←map_erase,small_map]

theorem charge_map :
    RoughLabel.lowCharge k X (D.map e) = lowCharge k (sample X e) D := by
  rw [RoughLabel.lowCharge,lowCharge,mass_map]

theorem mark_map :
    RoughLabel.mark k X (D.map e) = mark k (sample X e) D := by
  simp only [RoughLabel.mark,mark,card_map,minimal_map,charge_map,removable_map]

theorem colour_map (U V Z : SetN n) :
    RoughLabel.colour k X (U.map e) (V.map e) (Z.map e) = colour k (sample X e) U V Z := by
  have h : RoughLabel.admissible k X (U.map e) (V.map e) (Z.map e) ↔
      admissible k (sample X e) U V Z := by
    simp only [RoughLabel.admissible,admissible,map_nonempty,small_map,mass_map]
  rw [RoughLabel.colour,colour]
  exact ite_cond_congr (propext h)

theorem three_map :
    RoughLabel.three k X (D.map e) = three k (sample X e) D := by
  rw [RoughLabel.three,three,powers_map,sum_map]
  apply sum_congr rfl
  intro U _
  change (∑ V ∈ (D.map e \ U.map e).powerset,
    RoughLabel.colour k X (U.map e) V ((D.map e \ U.map e) \ V)) = _
  rw [←Finset.map_sdiff,powers_map,sum_map]
  refine sum_congr rfl (fun V _ => ?_)
  change RoughLabel.colour k X (U.map e) (V.map e) ((D \ U).map e \ V.map e) = _
  rw [←Finset.map_sdiff,colour_map]

theorem full_map :
    RoughLabel.full k X (D.map e) = full k (sample X e) D := by
  rw [RoughLabel.full,full,three_map,powers_map,sum_map]
  refine congrArg (· + _) (sum_congr rfl (fun U _ => ?_))
  change (if RoughLabel.small k X (U.map e)
    then RoughLabel.inversion k X (U.map e) else RoughLabel.mark k X (U.map e)) = _
  simp only [small_map,inversion_map,mark_map]

theorem all_map (P : Finset ℕ → Prop) :
    (∀ U ⊆ D.map e, P U) ↔ ∀ U ∈ D.powerset, P (U.map e) := by
  have h : (∀ U ⊆ D.map e, P U) ↔ ∀ U ∈ (D.map e).powerset, P U := by
    simp only [mem_powerset]
  rw [h,powers_map,forall_mem_map]
  rfl

#print axioms powers_map
#print axioms mass_map
#print axioms small_map
#print axioms inversion_map
#print axioms removable_map
#print axioms minimal_map
#print axioms charge_map
#print axioms mark_map
#print axioms colour_map
#print axioms three_map
#print axioms full_map
#print axioms all_map
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §3. Composite label equality on
all ordered tuples including the repeated-prime diagonal. -/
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

variable {X m : ℕ} {v : listN n}

theorem support_map (k X : ℕ) (e : Fin n ↪ ℕ)
    (hs : Squarefree m) (he : m.primeFactors = univ.map e) :
    RoughLabel.support k X m ↔ support k (sample X e) := by
  rw [RoughLabel.support,he,and_iff_right hs,forall_mem_map,all_map,support]
  simp only [mem_univ,forall_true_left,small_map,mass_map]
  rfl

theorem actual_map (k X : ℕ) (e : Fin n ↪ ℕ)
    (hn : ¬m.Prime) (hs : Squarefree m) (he : m.primeFactors = univ.map e) :
    A k X m = markA k (sample X e) := by
  rw [A,ite_eq_right hn,markA]
  simp only [support_map k X e hs he,he,full_map]

theorem profile_map (r : Arm) (X : ℕ) (e : Fin n ↪ ℕ)
    (he : m.primeFactors = univ.map e) :
    GateAuditSel.profile r X m = profile r (sample X e) := by
  rw [GateAuditSel.profile,he,powers_map,sum_map,profile]
  apply sum_congr rfl
  intro D _
  change (-1:ℝ)^(D.map e).card * max
    (1-(∑ p ∈ D.map e, GateAuditOrdinary.physical X p)/radius r) 0 = _
  rw [card_map,sum_map]
  rfl

theorem model_map (X : ℕ) (e : Fin n ↪ ℕ)
    (he : m.primeFactors = univ.map e) :
    model X m = analyticPair (sample X e) := by
  rw [model,analyticPair,profile_map _ X e he,profile_map _ X e he]

theorem label_map (q : Test) (X : ℕ) (e : Fin n ↪ ℕ)
    (hn : ¬m.Prime) (hs : Squarefree m) (he : m.primeFactors = univ.map e) :
    label q X m = charge q (sample X e) := by
  cases q <;> simp only [label,charge,actual_map _ X e hn hs he,model_map X e he]

theorem test_exact (q : Test) (hn : 2 ≤ n) (hx : 1 < X)
    (hv : ∀ i, (v i).Prime) : test q (logs X v) = label q X (d v) := by
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  rw [test]
  by_cases h : Function.Injective v
  · rw [ite_eq_left ((logs_inj hx' hv).mpr h)]
    exact (label_map q X ⟨v,h⟩ (prime_excluded hn hv) (inj_sf hv h) (entries hv h)).symm
  rw [ite_eq_right (mt (logs_inj hx' hv).mp h)]
  exact (GateAuditCenter.off_sf q 1 (mt (sf_inj hv) h)).2.symm

theorem raw_segment (q : Test) (hn : 0 < n) (hx : 2 < X) (hδ : 2 ≤ (X:ℝ)^delta) :
    (∑ v ∈ ordered n X, test q (logs X v)) = ((n+1).factorial:ℝ) * segment n X q := by
  rw [←factorial_sum hx hδ]
  refine sum_congr rfl (fun v hv => ?_)
  exact test_exact q (by omega) (by omega)
    (ordered_prime (by exact_mod_cast (show 1 < X by omega)) hv)

#print axioms support_map
#print axioms actual_map
#print axioms profile_map
#print axioms model_map
#print axioms label_map
#print axioms test_exact
#print axioms raw_segment
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §3. Almost sure local constancy
of the exact Boolean cuts, including erased subsets and the diagonal. -/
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

abbrev cond (n : ℕ) := cube (n+1) → Prop
def Stable (P : cond n) : Prop :=
  MeasurableSet {z | P z} ∧
    ∀ᵐ t ∂multi n, ∀ᶠ z in 𝓝 (finish t), P z ↔ P (finish t)

variable {P Q : cond n}

theorem Stable.fixed (p : Prop) : Stable (n:=n) (fun _ => p) := by
  refine ⟨?_,.of_forall (fun _ => .of_forall (fun _ => Iff.rfl))⟩
  by_cases h : p <;> simp [h]

theorem Stable.both (hP : Stable P) (hQ : Stable Q) : Stable (fun z => P z ∧ Q z) := by
  refine ⟨hP.1.inter hQ.1,?_⟩
  filter_upwards [hP.2,hQ.2] with t ht hu
  filter_upwards [ht,hu] with z h1 h2
  exact and_congr h1 h2

theorem Stable.either (hP : Stable P) (hQ : Stable Q) : Stable (fun z => P z ∨ Q z) := by
  refine ⟨hP.1.union hQ.1,?_⟩
  filter_upwards [hP.2,hQ.2] with t ht hu
  filter_upwards [ht,hu] with z h1 h2
  exact or_congr h1 h2

theorem Stable.neg (hP : Stable P) : Stable (fun z => ¬P z) := by
  refine ⟨hP.1.compl,?_⟩
  filter_upwards [hP.2] with t ht
  filter_upwards [ht] with z h
  exact not_congr h

theorem Stable.all {ι : Type} [Finite ι] {R : ι → cond n}
    (h : ∀ i, Stable (R i)) : Stable (fun z => ∀ i, R i z) := by
  constructor
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => (h i).1)
  filter_upwards [eventually_all.mpr (fun i => (h i).2)] with t ht
  filter_upwards [eventually_all.mpr ht] with z hz
  exact forall_congr' hz

theorem Stable.some {ι : Type} [Finite ι] {R : ι → cond n}
    (h : ∀ i, Stable (R i)) : Stable (fun z => ∃ i, R i z) := by
  constructor
  · rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun i => (h i).1)
  filter_upwards [eventually_all.mpr (fun i => (h i).2)] with t ht
  filter_upwards [eventually_all.mpr ht] with z hz
  exact exists_congr hz

theorem Stable.every {ι : Type} [Finite ι] (D : Finset ι) {R : ι → cond n}
    (h : ∀ i, Stable (R i)) : Stable (fun z => ∀ i ∈ D, R i z) := by
  simp only [imp_iff_not_or]
  exact Stable.all (fun i => (Stable.fixed (i ∉ D)).either (h i))

theorem Stable.less {f g : cube (n+1) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hne : ∀ᵐ t ∂multi n, f (finish t) ≠ g (finish t)) :
    Stable (fun z => f z < g z) := by
  refine ⟨measurableSet_lt hf.measurable hg.measurable,?_⟩
  filter_upwards [hne] with t ht
  rcases lt_or_gt_of_ne ht with h|h
  · filter_upwards [hf.continuousAt.eventually_lt hg.continuousAt h] with z hz
    exact iff_of_true hz h
  filter_upwards [hg.continuousAt.eventually_lt hf.continuousAt h] with z hz
  exact iff_of_false (not_lt.mpr hz.le) (not_lt.mpr h.le)

theorem stable_slice (D : SetN (n+1)) {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    Stable (fun z => total z D < b) :=
  Stable.less (total_cont D) continuous_const (ae_subset D b hb.1 hb.2)

theorem stable_above (D : SetN (n+1)) {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    Stable (fun z => b < total z D) :=
  Stable.less continuous_const (total_cont D) ((ae_subset D b hb.1 hb.2).mono fun _ h => h.symm)

theorem stable_point (i : Fin (n+1)) {b : ℝ} (hb : b ∈ Set.Ioo (0:ℝ) 1) :
    Stable (fun z => z i < b) := by
  simpa only [total,sum_singleton] using stable_slice {i} hb

theorem stable_inj (n : ℕ) : Stable (n:=n) Function.Injective := by
  have ho : IsOpen {z : cube (n+1) | Function.Injective z} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hz' : Function.Injective z := hz
    have h (i j : Fin (n+1)) : ∀ᶠ y : cube (n+1) in 𝓝 z, y i = y j → i = j := by
      by_cases he : i = j
      · exact .of_forall fun _ _ => he
      have hi : ContinuousAt (fun y : cube (n+1) => y i) z := (continuous_apply i).continuousAt
      have hj : ContinuousAt (fun y : cube (n+1) => y j) z := (continuous_apply j).continuousAt
      have ht := (hi.ne_iff_eventually_ne hj).mp (hz'.ne he)
      exact ht.mono fun _ h' e => (h' e).elim
    exact (eventually_all.mpr (fun i => eventually_all.mpr (h i))).mono
      (fun _ h' i j => h' i j)
  refine ⟨ho.measurableSet,?_⟩
  filter_upwards [ae_injective n] with t ht
  filter_upwards [ho.mem_nhds ht] with z hz
  exact iff_of_true hz ht

#print axioms Stable.fixed
#print axioms Stable.both
#print axioms Stable.either
#print axioms Stable.neg
#print axioms Stable.all
#print axioms Stable.some
#print axioms Stable.every
#print axioms Stable.less
#print axioms stable_slice
#print axioms stable_above
#print axioms stable_point
#print axioms stable_inj
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §3. All active thresholds strictly
between 0 and 1, using the frozen RoughSchedule grid. -/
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

structure Margins (k : ℕ) : Prop where
  a0 : a k ∈ Set.Ioo (0:ℝ) 1
  comp : 1-a k ∈ Set.Ioo (0:ℝ) 1
  low : lam k ∈ Set.Ioo (0:ℝ) 1
  removable : zeta k ∈ Set.Ioo (0:ℝ) 1
  jump : edge k ∈ Set.Ioo (0:ℝ) 1

variable {k : ℕ}

theorem margins (hk : k < 18) : Margins k := by
  have h := RoughLabel.index_valid hk
  have hu : 0 ≤ u k ∧ u k ≤ 0.13 := by
    have ht : ∀ r ∈ RoughSchedule.grid, r.2.2.1 ≤ 130000 := by decide
    have he : k < RoughSchedule.grid.length := by
      rw [show RoughSchedule.grid.length = 18 by rfl]
      exact hk
    rw [u,getElem!_pos RoughSchedule.grid k he,RoughSchedule.read]
    have hp := ht _ (List.getElem_mem he)
    constructor
    · positivity
    have hp' : ((RoughSchedule.grid[k]).2.2.1:ℝ) ≤ 130000 := by exact_mod_cast hp
    linarith
  change RoughSchedule.ok _ (a k) (u k) (RoughLabel.I k) at h
  obtain ⟨_,_,h₁,h₂,_,_,_,h₃,h₄,_⟩ := h
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_,?_,?_⟩
  · unfold lam
    exact ⟨by linarith,by linarith⟩
  · unfold zeta
    exact ⟨by linarith,by linarith⟩
  unfold edge lam
  exact ⟨by linarith,by linarith⟩

theorem stable_small (hk : k < 18) (D : SetN (n+1)) :
    Stable (fun z => small k z D) := stable_slice D (margins hk).a0

theorem stable_minimal (hk : k < 18) (D : SetN (n+1)) :
    Stable (fun z => minimalThree k z D) :=
  (Stable.fixed _).both (Stable.every D (fun i => stable_small hk (D.erase i)))

theorem stable_removable (hk : k < 18) (D : SetN (n+1)) :
    Stable (fun z => removable k z D) :=
  Stable.some (fun i => (Stable.fixed (i ∈ D)).both
    ((stable_point i (margins hk).removable).both (stable_small hk (D.erase i))))

theorem stable_admissible (hk : k < 18) (U V Z : SetN (n+1)) :
    Stable (fun z => admissible k z U V Z) := by
  have hj := (margins hk).jump
  have h : Stable (fun z => min (total z U) (min (total z V) (total z Z)) < edge k) := by
    simp only [min_lt_iff]
    exact (stable_slice U hj).either ((stable_slice V hj).either (stable_slice Z hj))
  exact (Stable.fixed U.Nonempty).both ((Stable.fixed V.Nonempty).both
    ((Stable.fixed Z.Nonempty).both ((stable_small hk U).both
      ((stable_small hk V).both ((stable_small hk Z).both
        ((Stable.fixed (k ≤ 5)).either h))))))

theorem stable_support (hk : k < 18) (n : ℕ) :
    Stable (n:=n) (fun z => support k z) := by
  have h (i : Fin (n+1)) : Stable (fun z => lam k ≤ z i) := by
    simpa only [not_lt] using (stable_point i (margins hk).low).neg
  exact (Stable.all h).both (Stable.every (univ : SetN (n+1)).powerset
    (fun D => (stable_small hk D).either (stable_above D (margins hk).comp)))

#print axioms margins
#print axioms stable_small
#print axioms stable_minimal
#print axioms stable_removable
#print axioms stable_admissible
#print axioms stable_support
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §3. Measurability and a.e.
continuity on the simplex of all three kinds of actual probes. -/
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

def Regular (f : cube (n+1) → ℝ) : Prop :=
  Measurable f ∧ ∀ᵐ t ∂multi n, ContinuousAt f (finish t)
variable {f g : cube (n+1) → ℝ} {k : ℕ}

theorem Regular.of_cont (hf : Continuous f) : Regular f :=
  ⟨hf.measurable,.of_forall fun _ => hf.continuousAt⟩

theorem Regular.fixed (c : ℝ) : Regular (n:=n) (fun _ => c) :=
  .of_cont continuous_const

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular (fun z => f z + g z) :=
  ⟨hf.1.add hg.1,(hf.2.and hg.2).mono (fun _ h => h.1.add h.2)⟩

theorem Regular.sub (hf : Regular f) (hg : Regular g) : Regular (fun z => f z - g z) :=
  ⟨hf.1.sub hg.1,(hf.2.and hg.2).mono (fun _ h => h.1.sub h.2)⟩

theorem Regular.mul (hf : Regular f) (hg : Regular g) : Regular (fun z => f z * g z) :=
  ⟨hf.1.mul hg.1,(hf.2.and hg.2).mono (fun _ h => h.1.mul h.2)⟩

theorem Regular.comp (hf : Regular f) {b : ℝ → ℝ} (hb : Continuous b) :
    Regular (fun z => b (f z)) :=
  ⟨hb.measurable.comp hf.1,hf.2.mono (fun _ h => hb.continuousAt.comp h)⟩

theorem Regular.sum {ι : Type} (D : Finset ι) (w : ι → cube (n+1) → ℝ)
    (h : ∀ i, Regular (w i)) : Regular (fun z => ∑ i ∈ D, w i z) := by
  induction D using Finset.induction_on with
  | empty => simpa only [sum_empty] using Regular.fixed (n:=n) 0
  | @insert i D hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem Regular.split {P : cond n} [DecidablePred P] (hP : Stable P)
    (hf : Regular f) (hg : Regular g) :
    Regular (fun z => if P z then f z else g z) := by
  refine ⟨Measurable.ite hP.1 hf.1 hg.1,?_⟩
  filter_upwards [hP.2,hf.2,hg.2] with t ht h₁ h₂
  by_cases h : P (finish t)
  · apply h₁.congr
    filter_upwards [ht] with z hz
    rw [ite_eq_left (hz.mpr h)]
  apply h₂.congr
  filter_upwards [ht] with z hz
  rw [ite_eq_right (mt hz.mp h)]

theorem regular_single (hk : k < 18) (i : Fin (n+1)) :
    Regular (fun t => RoughLabel.single k (t i)) := by
  unfold RoughLabel.single
  by_cases h : k ≤ 5
  · simp only [ite_eq_left h]
    exact Regular.fixed _
  simp only [ite_eq_right h]
  refine Regular.add (Regular.of_cont (by fun_prop)) ?_
  exact Regular.split (stable_point i (margins hk).jump) (Regular.fixed _) (Regular.fixed _)

theorem regular_inversion (hk : k < 18) (D : SetN (n+1)) :
    Regular (fun t => inversion k t D) :=
  (Regular.fixed _).mul ((Regular.fixed _).sub
    (Regular.sum D (fun i t => RoughLabel.single k (t i)) (regular_single hk)))

theorem regular_mark (hk : k < 18) (D : SetN (n+1)) :
    Regular (fun t => mark k t D) := by
  by_cases h : k ≤ 5
  · simp only [mark,ite_eq_left h]
    exact Regular.split (stable_minimal hk D)
      (Regular.of_cont (by unfold lowCharge total; fun_prop)) (Regular.fixed _)
  simp only [mark,ite_eq_right h]
  exact Regular.split ((Stable.fixed _).both ((Stable.fixed _).both
    (stable_removable hk D))) (Regular.fixed _) (Regular.fixed _)

theorem regular_three (hk : k < 18) (F : SetN (n+1)) :
    Regular (fun t => three k t F) := by
  refine Regular.sum F.powerset (fun U t =>
    ∑ V ∈ (F \ U).powerset, colour k t U V ((F \ U) \ V)) (fun U => ?_)
  refine Regular.sum _ (fun V t => colour k t U V ((F \ U) \ V)) (fun V => ?_)
  exact Regular.split (stable_admissible hk U V _) (Regular.fixed _) (Regular.fixed _)

theorem regular_full (hk : k < 18) (F : SetN (n+1)) :
    Regular (fun t => full k t F) := by
  refine Regular.add (Regular.sum F.powerset (fun D t =>
    if small k t D then inversion k t D else mark k t D) (fun D => ?_)) (regular_three hk F)
  exact Regular.split (stable_small hk D) (regular_inversion hk D) (regular_mark hk D)

theorem regular_markA (n k : ℕ) : Regular (markA (n:=n+1) k) := by
  by_cases h : k < 18
  · exact Regular.split ((Stable.fixed _).both ((Stable.fixed _).both (stable_support h n)))
      (regular_full h univ) (Regular.fixed _)
  unfold markA
  simp only [h,false_and,and_false,ite_false]
  exact Regular.fixed _

theorem regular_charge (n : ℕ) (q : Test) : Regular (charge (n:=n+1) q) := by
  have hc := GateAuditSel.kernels_cont.comp (pair_cont (n+1))
  cases q with
  | single k => exact regular_markA n k
  | inner j k => exact ((regular_markA n j).mul (regular_markA n k)).mul (Regular.of_cont hc.fst)
  | last j => exact (regular_markA n j).mul (Regular.of_cont hc.snd)

theorem regular_test (n : ℕ) (q : Test) : Regular (test (n:=n+1) q) :=
  Regular.split (stable_inj n) (regular_charge n q) (Regular.fixed 0)

#print axioms Regular.of_cont
#print axioms Regular.fixed
#print axioms Regular.add
#print axioms Regular.sub
#print axioms Regular.mul
#print axioms Regular.comp
#print axioms Regular.sum
#print axioms Regular.split
#print axioms regular_single
#print axioms regular_inversion
#print axioms regular_mark
#print axioms regular_three
#print axioms regular_full
#print axioms regular_markA
#print axioms regular_charge
#print axioms regular_test
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §3. Transfer the existing bound
on actual integer labels to the limiting simplex, using a nonnegative
bounded test that vanishes on the entire arithmetic support. -/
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

def leak (C y : ℝ) := min 1 (max 0 (|y|-C))
def trim (C y : ℝ) := max (-C) (min C y)

theorem leak_zero (C y : ℝ) : leak C y = 0 ↔ |y| ≤ C := by
  constructor
  · intro h
    by_contra! hy
    have h' : 0 < leak C y := lt_min zero_lt_one
      (lt_max_of_lt_right (sub_pos.mpr hy))
    exact h'.ne' h
  intro h
  rw [leak,max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one]

theorem trim_eq {C y : ℝ} (h : |y| ≤ C) : trim C y = y := by
  rw [trim,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem trim_bound {C : ℝ} (hC : 0 < C) (y : ℝ) : ‖trim C y‖ ≤ C := by
  rw [Real.norm_eq_abs,abs_le,trim]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem leak_bound (C y : ℝ) : 0 ≤ leak C y ∧ ‖leak C y‖ ≤ 1 := by
  have h : 0 ≤ leak C y := le_min zero_le_one (le_max_left _ _)
  rw [Real.norm_of_nonneg h]
  exact ⟨h,min_le_left _ _⟩

theorem order_nat_tests (hn : 0 < n) {f : cube (n+1) → ℝ} (hf : Regular f) (C : ℝ)
    (hb : ∀ z, ‖f z‖ ≤ C) :
    Tendsto (fun X : ℕ => Real.log X/X * ∑ v ∈ ordered n X, f (logs X v)) atTop
      (𝓝 (∫ z, f z ∂(simplex n : Measure (cube (n+1))))) := by
  have h := order_tests hn f hf.1
    (isBounded_iff_forall_norm_le.mpr ⟨C,Set.forall_mem_range.mpr hb⟩)
    (simplex_ae (IsGδ.setOfPred_continuousAt f).measurableSet hf.2)
  refine (h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with X hx
  exact order_integral (by exact_mod_cast hx) f

theorem all_bounded (q : Test) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ m ∈ Icc X (2*X), |label q X m| ≤ C := by
  obtain ⟨C,hC,h⟩ := GateAuditCenter.bounded q
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop 1,h] with X hx hb
  intro m hm
  by_cases hr : RoughHilbert.rough (GateAuditOrdinary.cut X .small) m
  · exact hb _ (mem_filter.mpr ⟨hm,hr⟩)
  rw [(GateAuditCenter.off_rough q 1 hx (mem_Icc.mp hm).1 hr).2,abs_zero]
  exact hC.le

theorem test_bounded (q : Test) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ v ∈ ordered n X, |test q (logs X v)| ≤ C := by
  obtain ⟨C,hC,h⟩ := all_bounded q
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop 1,h] with X hx hb
  intro v hv
  rw [test_exact q (by omega) hx (ordered_prime (by exact_mod_cast hx) hv)]
  exact hb _ (ordered_nat hx hv)

theorem bounded_at_limit (q : Test) (hn : 0 < n) {C : ℝ}
    (hb : ∀ᶠ X : ℕ in atTop, ∀ v ∈ ordered n X, |test q (logs X v)| ≤ C) :
    ∀ᵐ z ∂(simplex n : Measure (cube (n+1))), |test q z| ≤ C := by
  let f : cube (n+1) → ℝ := fun z => leak C (test q z)
  have hf : Regular f := (regular_test n q).comp (b:=leak C) (by unfold leak; fun_prop)
  have h := order_nat_tests hn hf 1 (fun _ => (leak_bound _ _).2)
  have h0 : Tendsto (fun X : ℕ => Real.log X/X * ∑ v ∈ ordered n X, f (logs X v))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb] with X hX
    rw [sum_eq_zero (fun v hv => (leak_zero C _).mpr (hX v hv)),mul_zero]
  have hi : Integrable f (simplex n : Measure (cube (n+1))) :=
    Integrable.of_bound hf.1.aestronglyMeasurable 1
      (.of_forall fun _ => (leak_bound _ _).2)
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => (leak_bound _ _).1) hi).mp
    (tendsto_nhds_unique h h0)
  exact hz.mono fun _ hu => (leak_zero _ _).mp hu

theorem test_limit (q : Test) (hn : 0 < n) :
    Tendsto (fun X : ℕ => Real.log X/X * ∑ v ∈ ordered n X, test q (logs X v)) atTop
      (𝓝 (∫ z, test q z ∂(simplex n : Measure (cube (n+1))))) := by
  obtain ⟨C,hC,h⟩ := test_bounded q hn
  have ht := order_nat_tests hn
    ((regular_test n q).comp (b:=trim C) (by unfold trim; fun_prop)) C
    (fun _ => trim_bound hC _)
  have he : (fun z => trim C (test q z)) =ᵐ[(simplex n : Measure (cube (n+1)))] test q :=
    (bounded_at_limit q hn h).mono fun _ hz => trim_eq hz
  rw [integral_congr_ae he] at ht
  refine ht.congr' ?_
  filter_upwards [h] with X hx
  exact congrArg (Real.log X/X * ·) (sum_congr rfl (fun v hv => trim_eq (hx v hv)))

#print axioms leak_zero
#print axioms trim_eq
#print axioms trim_bound
#print axioms leak_bound
#print axioms order_nat_tests
#print axioms all_bounded
#print axioms test_bounded
#print axioms bounded_at_limit
#print axioms test_limit
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §§2–3. Remove the auxiliary gate
and repeated-prime diagonal, and restore the genuine continuous density. -/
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

def region (n : ℕ) := {t : cube n | (∀ i, eta ≤ t i) ∧ eta ≤ residual t}
def value (n : ℕ) (q : Test) : ℝ :=
  (∫ t in region n, charge q (finish t) / (∏ i, finish t i)) / (n+1).factorial

theorem mark_below (k : ℕ) {t : cube n} (i : Fin n) (h : t i ≤ eta) : markA k t = 0 := by
  rw [markA,ite_eq_right]
  intro H
  exact not_lt.mpr h ((RoughLabel.lambda_large H.2.1).trans_le (H.2.2.1 i))

theorem charge_below (q : Test) {t : cube n} (i : Fin n) (h : t i ≤ eta) :
    charge q t = 0 := by
  cases q <;> simp only [charge,mark_below _ i h,zero_mul]

theorem gate_exact (q : Test) (t : cube n) :
    density t * (tail t * charge q (finish t)) =
      {z : cube n | eta ≤ residual z}.indicator
        (fun z => charge q (finish z) / (∏ i, finish z i)) t := by
  by_cases h : eta ≤ residual t
  · have hδ : delta ≤ residual t := le_trans (by norm_num [delta,eta]) h
    rw [Set.indicator_of_mem (show t ∈ {z : cube n | eta ≤ residual z} from h),tail,ite_eq_left hδ,density,Fin.prod_univ_castSucc]
    simp only [finish,append,Fin.snoc_castSucc,Fin.snoc_last,Finset.prod_inv_distrib,
      div_eq_mul_inv,mul_inv]
    ring
  have hz : charge q (finish t) = 0 := by
    apply charge_below q (Fin.last n)
    rw [finish,append,Fin.snoc_last]
    exact (lt_of_not_ge h).le
  rw [Set.indicator_of_notMem (show t ∉ {z : cube n | eta ≤ residual z} from h),hz,mul_zero,mul_zero]

theorem region_eq (n : ℕ) :
    region n = box n ∩ {z : cube n | eta ≤ residual z} := by
  ext t
  constructor
  · rintro ⟨h,hL⟩
    refine ⟨?_,hL⟩
    intro i _
    have hsum : t i ≤ ∑ j, t j := single_le_sum
      (f:=t) (fun j _ => eta_pos.le.trans (h j)) (mem_univ i)
    change eta ≤ 1 - ∑ j, t j at hL
    exact ⟨h i,by linarith [eta_pos]⟩
  rintro ⟨hb,h⟩
  exact ⟨fun i => (hb i (Set.mem_univ i)).1,h⟩

theorem integral_identification (q : Test) (n : ℕ) :
    (∫ z, test q z ∂(simplex n : Measure (cube (n+1)))) =
      ∫ t in region n, charge q (finish t) / (∏ i, finish t i) := by
  rw [simplex_integral _ (regular_test n q).1]
  have he : (fun t => tail t * test q (finish t)) =ᵐ[multi n]
      (fun t => tail t * charge q (finish t)) := by
    filter_upwards [ae_injective n] with t ht
    rw [test,ite_eq_left ht]
  rw [integral_congr_ae he,multi_integral,region_eq,
    ←setIntegral_indicator (measurableSet_le measurable_const (residual_cont n).measurable)]
  exact integral_congr_ae (.of_forall (gate_exact q))

theorem segment_limit (q : Test) (hn : 0 < n) :
    Tendsto (fun X : ℕ => Real.log X/X * segment n X q) atTop (𝓝 (value n q)) := by
  have h := (test_limit q hn).div_const ((n+1).factorial:ℝ)
  rw [integral_identification] at h
  refine h.congr' ?_
  have hδ := (tendsto_rpow_atTop delta_pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 2,hδ.eventually_ge_atTop 2] with X hx hy
  rw [raw_segment q hn hx hy,mul_left_comm,
    mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.factorial_ne_zero (n+1)))]

#print axioms mark_below
#print axioms charge_below
#print axioms gate_exact
#print axioms region_eq
#print axioms integral_identification
#print axioms segment_limit
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §3. Restore the prime atom and
the shifted closed window. At most 168 endpoints for each owner. -/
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

open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift)
open GateAuditCenter (bulk scalar window)
variable {X m : ℕ}

theorem segment_zero (q : Test) (hx : 1 < X) : segment 0 X q = ((bulk X).card:ℝ) := by
  have he (m : ℕ) (hm : m ∈ Icc X (2*X)) :
      (if m.primeFactors.card = 0+1 then label q X m else 0) = if m.Prime then 1 else 0 := by
    by_cases hp : m.Prime
    · rw [ite_eq_left hp,GateAuditCenter.label_prime q hx (mem_Icc.mp hm).1 hp,hp.primeFactors,
        card_singleton,ite_eq_left rfl]
    rw [ite_eq_right hp]
    split_ifs with hk
    · by_cases hs : Squarefree m
      · obtain ⟨p,he⟩ := card_eq_one.mp hk
        have hq : p.Prime := Nat.prime_of_mem_primeFactors (by rw [he]; simp)
        have h := Nat.prod_primeFactors_of_squarefree hs
        rw [he,prod_singleton] at h
        exact (hp (h ▸ hq)).elim
      exact (GateAuditCenter.off_sf q 1 hs).2
    rfl
  rw [segment,sum_congr rfl he,←sum_filter,sum_const,nsmul_eq_mul,mul_one,bulk]

theorem segment_decomposition (q : Test) :
    ∀ᶠ X : ℕ in atTop,
      (∑ m ∈ Icc X (2*X), label q X m) = ∑ n ∈ range 11, segment n X q := by
  filter_upwards [eventually_gt_atTop 1,GateAuditSel.card_eventually] with X hx hc
  unfold segment
  rw [sum_comm (s:=range 11)]
  refine sum_congr rfl (fun m hm => ?_)
  by_cases hz : label q X m = 0
  · simp [hz]
  have hl := mem_Icc.mp hm
  have hr : RoughHilbert.rough (GateAuditOrdinary.cut X .small) m := by
    by_contra h
    exact hz (GateAuditCenter.off_rough q 1 hx hl.1 h).2
  have hu := hc m ⟨by omega,by omega,hr⟩
  have hp : 0 < m.primeFactors.card := by
    by_contra! hh
    have hs : Squarefree m := by
      by_contra h
      exact hz (GateAuditCenter.off_sf q 1 h).2
    have h := Nat.prod_primeFactors_of_squarefree hs
    rw [card_eq_zero.mp (by omega : m.primeFactors.card = 0),prod_empty] at h
    omega
  rw [sum_eq_single_of_mem (m.primeFactors.card-1) (mem_range.mpr (by omega))]
  · rw [ite_eq_left (by omega)]
  intro i _ hi
  exact ite_eq_right (by omega)

def unshifted (q : Test) (X : ℕ) :=
  Real.log X/X * (∑ m ∈ Icc X (2*X), label q X m)
def remaining (i : Owner) (X : ℕ) :=
  Icc X (2*X) \ Icc (X+shift i) (2*X-168+shift i)

theorem shift_inside (i : Owner) (hx : 168 ≤ X) :
    Icc (X+shift i) (2*X-168+shift i) ⊆ Icc X (2*X) := by
  have h := Local.shift_bound i
  intro m hm
  exact mem_Icc.mpr (by have := mem_Icc.mp hm; omega)

theorem remaining_card (i : Owner) (hx : 168 ≤ X) : (remaining i X).card = 168 := by
  rw [remaining,card_sdiff_of_subset (shift_inside i hx),Nat.card_Icc,Nat.card_Icc]
  omega

theorem missing (q : Test) (i : Owner) (hx : 168 ≤ X) :
    unshifted q X - scalar q i X = Real.log X/X * ∑ m ∈ remaining i X, label q X m := by
  have hx' : 1 < X := by omega
  have h : (∑ m ∈ window i X, label q X m) =
      ∑ m ∈ Icc (X+shift i) (2*X-168+shift i), label q X m := by
    rw [window,sum_filter]
    refine sum_congr rfl (fun m hm => ?_)
    split_ifs with hr
    · rfl
    exact (GateAuditCenter.off_rough q 1 hx' (mem_Icc.mp (shift_inside i hx hm)).1 hr).2.symm
  rw [unshifted,scalar,h,mul_comm _ (Real.log X/X),←mul_sub,
    remaining,sum_sdiff_eq_sub (shift_inside i hx)]

theorem shift_zero (q : Test) (i : Owner) :
    Tendsto (fun X : ℕ => unshifted q X - scalar q i X) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := all_bounded q
  have hl : Tendsto (fun X : ℕ => Real.log X/X) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := hl.mul_const ((168:ℕ)*C)
  rw [zero_mul] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall (fun _ => abs_nonneg _)) ?_ ht
  filter_upwards [h,eventually_ge_atTop 168] with X hb hx
  have h0 : 0 ≤ Real.log X/X :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))) (by positivity)
  rw [Function.comp_apply,missing q i hx,abs_mul,abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (GateAuditCenter.sum_fixed _ 168 (remaining_card i hx).le
    hC.le (fun m hm => hb m (mem_sdiff.mp hm).1)) h0

#print axioms segment_zero
#print axioms segment_decomposition
#print axioms shift_inside
#print axioms remaining_card
#print axioms missing
#print axioms shift_zero
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_spectrum.md §§1–3. One common integral with
the true normalization and prime atom. The distribution estimate at
the original unit centre is a separate remaining hypothesis. -/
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

open PrimeGap37.Helmert
open Box (Owner)
open Mass (W)
open GateAuditLaw (Spec)
open GateAuditCenter (bulk scalar gram analytic)

def spectrum (q : Test) : ℝ := 1 + ∑ j ∈ range 10, value (j+1) q

theorem unshifted_limit (q : Test) :
    Tendsto (unshifted q) atTop (𝓝 (spectrum q)) := by
  have hs := tendsto_finsetSum (range 10)
    (fun j _ => segment_limit (n:=j+1) q (Nat.succ_pos j))
  have ht := GateAuditCenter.prime_bulk_limit.add hs
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1,segment_decomposition q] with X hx he
  symm
  rw [unshifted,he,show 11 = 10+1 by rfl,sum_range_succ',segment_zero q hx,mul_add,mul_sum]
  ring

theorem scalar_limit (q : Test) (i : Owner) :
    Tendsto (scalar q i) atTop (𝓝 (spectrum q)) := by
  simpa only [sub_zero,sub_sub_cancel] using (unshifted_limit q).sub (shift_zero q i)

theorem prime_spectrum (q : Test) (i : Owner)
    (hq : q = .single 0 ∨ (∃ k, q = .inner 0 k ∨ q = .inner k 0) ∨ q = .last 0) :
    spectrum q = 1 :=
  tendsto_nhds_unique (scalar_limit q i) (GateAuditCenter.only_prime q i hq)

theorem actual_gram {k : ℕ} (q : Test) (s : Spec k) (i : Owner) (j : ℕ)
    (H : Finset ℕ) (r : ℕ → ℕ)
    (ha : Tendsto (fun X : ℕ => analytic q s.t i j j X (W H X) (r X)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => gram q s.t i j j X (W H X) (r X)) atTop
      (𝓝 (spectrum q * GateAuditCRT.retainedJ s i j true)) :=
  GateAuditCenter.same_gram q s i j H r ha (scalar_limit q i)

#print axioms unshifted_limit
#print axioms scalar_limit
#print axioms prime_spectrum
#print axioms actual_gram
end
end PrimeGap37.GateAuditSpectrum

end
