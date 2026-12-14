import Target168HelmCertReplayGrid

section


/-! target168_helmcert_audit.md §13. Physical bands of width 1/(n+1)
read in harmonic units, and the exact suffix above each lower endpoint. -/
open Finset Filter MeasureTheory PrimeGap186
open scoped Topology ENNReal Classical
namespace PrimeGap37.Helmert.Partition
noncomputable section
open Box (Owner)
open Bridge (rho Tables)
open Mass (cap cap_positive rho_positive)
open BandTest (left step step_pos)
abbrev Slots (n : ℕ) := Fin (n+1) → ℝ
abbrev Grid (n : ℕ) := Owner → Slots n
variable {n : ℕ}

def cuts (n : ℕ) (j : Fin (n+2)) : ℝ := (j.val:ℝ)*step n/rho
def bands (n : ℕ) (X : Sample.Field) : Grid n :=
  fun i => fragmentBandMasses (m:=n) (cuts n) (X i)
def totals (Y : Grid n) : RealCell.Totals := fun i => ∑ k, Y i k
def suffix (Y : Grid n) : Slots n := fun j =>
  rho * ∑ i, ∑ k ∈ univ.filter (fun k => j ≤ k), Y i k
def bracket (t : Tables) (upper : Bool) (Y : Grid n) : ℝ :=
  BandTest.bracket t (totals Y) (suffix Y) upper

theorem cuts_strict (n : ℕ) : StrictMono (cuts n) := by
  intro j k hj
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) (step_pos _)) rho_positive

theorem cuts_first (n : ℕ) : cuts n 0 = 0 := by simp [cuts]

theorem cuts_last (n : ℕ) : cuts n (Fin.last (n+1)) = cap := by
  rw [cuts,Fin.val_last,step,cap,Nat.cast_add,Nat.cast_one]
  field_simp

theorem cuts_left (j : Fin (n+1)) : cuts n j.castSucc = left j / rho := rfl

theorem total_eq (n : ℕ) (X : Sample.Field) (i : Owner) :
    totals (bands n X) i = (((X i).restrict (Set.Ioc 0 cap)).mass:ℝ) := by
  simpa only [totals,bands,cuts_first,cuts_last] using
    sum_fragmentBandMasses (m:=n) (cuts n) (cuts_strict n).monotone (X i)

theorem suffix_eq (c : FiniteMeasure ℝ) (j : Fin (n+1)) :
    (∑ k ∈ univ.filter (fun k => j ≤ k), fragmentBandMasses (m:=n) (cuts n) c k) =
      (c:Measure ℝ).real (Set.Ioc (left j/rho) cap) := by
  let a := cuts n
  let f : Fin (n+2) → ℝ := fun l => max (a j.castSucc) (a l)
  have ha : Monotone a := (cuts_strict n).monotone
  have hf : Monotone f := fun _ _ h => max_le_max le_rfl (ha h)
  have h₀ : f 0 = left j/rho := (max_eq_left (ha (Fin.zero_le j.castSucc))).trans (cuts_left j)
  have h₁ : f (Fin.last (n+1)) = cap :=
    (max_eq_right (ha (Fin.le_last j.castSucc))).trans (cuts_last n)
  have e := sum_measureReal_adjacent_Ioc (n:=n+1) f hf (c:Measure ℝ)
  rw [h₀,h₁] at e
  rw [sum_filter,←e]
  refine sum_congr rfl fun k _ => ?_
  rcases le_or_gt j k with hk|hk
  · have hl : f k.castSucc = a k.castSucc := max_eq_right (ha (Fin.castSucc_le_castSucc_iff.mpr hk))
    have hr : f k.succ = a k.succ :=
      max_eq_right (ha ((Fin.castSucc_le_castSucc_iff.mpr hk).trans (Fin.castSucc_le_succ k)))
    rw [ite_eq_left hk,hl,hr,fragmentBandMasses,FiniteMeasure.restrict_mass]
    rfl
  · have hh : k.succ ≤ j.castSucc := by exact hk
    have hl : f k.castSucc = a j.castSucc :=
      max_eq_left (ha ((Fin.castSucc_le_succ k).trans hh))
    have hr : f k.succ = a j.castSucc := max_eq_left (ha hh)
    rw [ite_eq_right (not_le.mpr hk),hl,hr]
    simp

def supported (X : Sample.Field) : Prop :=
  ∀ i, (X i).restrict (Set.Ioc (0:ℝ) cap) = X i

theorem supported_ae : ∀ᵐ X ∂Sample.law, supported X := by
  let : IsProbabilityMeasure (fragmentLaw cap) := fragmentLaw_isProbabilityMeasure cap
  exact ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Owner => fragmentLaw cap) i).ae
      (ae_restrict_Ioc_fragmentLaw cap)

def values (X : Sample.Field) : RealCell.Totals := fun i => ((X i).mass:ℝ)

theorem read_totals (n : ℕ) {X : Sample.Field} (h : supported X) :
    totals (bands n X) = values X := by
  funext i
  rw [total_eq,h i]
  rfl

theorem read_suffix {X : Sample.Field} (h : supported X) (j : Fin (n+1)) :
    suffix (bands n X) j = Sample.high X (left j) := by
  have hpos : 0 ≤ left j / rho :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (step_pos _).le) rho_positive.le
  rw [suffix,Sample.high,Sample.total,Measure.real,Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [bands,suffix_eq]
  have hc := congrArg (fun z : FiniteMeasure ℝ => (z : Measure ℝ)) (h i)
  change (X i : Measure ℝ).restrict (Set.Ioc 0 cap) = (X i : Measure ℝ) at hc
  have he : Set.Ioi (left j / rho) ∩ Set.Ioc 0 cap = Set.Ioc (left j / rho) cap := by
    ext x
    exact ⟨fun hx => ⟨hx.1,hx.2.2⟩,fun hx => ⟨hx.1,hpos.trans_lt hx.1,hx.2⟩⟩
  have hm := congrArg (fun z : Measure ℝ => z (Set.Ioi (left j / rho))) hc
  rw [Measure.restrict_apply measurableSet_Ioi,he] at hm
  exact congrArg ENNReal.toReal hm

theorem bands_meas (n : ℕ) : Measurable (bands n) :=
  Measurable.of_eval fun i =>
    (measurable_fragmentBandMasses (m:=n) (cuts n)).comp (measurable_pi_apply i)

theorem totals_cont (n : ℕ) : Continuous (totals (n:=n)) := by
  unfold totals
  fun_prop

theorem suffix_cont (n : ℕ) : Continuous (suffix (n:=n)) := by
  unfold suffix
  fun_prop

#print axioms PrimeGap186.sum_measureReal_adjacent_Ioc
#print axioms cuts_strict
#print axioms cuts_first
#print axioms cuts_last
#print axioms cuts_left
#print axioms total_eq
#print axioms suffix_eq
#print axioms supported_ae
#print axioms read_totals
#print axioms read_suffix
#print axioms bands_meas
#print axioms totals_cont
#print axioms suffix_cont
end
end PrimeGap37.Helmert.Partition

end

section


/-! target168_helmcert_audit.md §13.1. The bands of the real root
configuration read exactly the strictly larger physical occurrences. -/
open Finset MeasureTheory PrimeGap186
open scoped Classical
namespace PrimeGap37.Helmert.Partition
noncomputable section
open Box (Owner)
open Bridge (rho Tables)
open Mass (cap Q R rho_positive)
open BandTest (left above response)
open F3 (physical)
abbrev Divisors := Owner → ℕ
variable {n x w a p : ℕ} {r : Divisors}

def coarse (n x : ℕ) (r : Divisors) : Grid n :=
  bands n (fun i => primeLogConfiguration (R x) (r i))
def rootMarks (x : ℕ) (r : Divisors) : List ℝ :=
  ((univ : Finset Owner).toList.map fun i => (r i).primeFactors.toList.map (physical x)).flatten

theorem physical_le (hx : 1 < x) (ha : a ∈ Q x w) (hp : p ∈ a.primeFactors) :
    physical x p ≤ 1 := by
  have h : p ≤ x := (Finset.le_sup (f:=id) hp).trans
    ((le_max_right _ _).trans ((Mass.Q_iff hx).mp ha).2.2)
  rw [physical,div_le_iff₀ (Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)),one_mul]
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos)
    (Nat.cast_le.mpr h)

theorem rootMarks_le (hx : 1 < x) (hr : ∀ i, r i ∈ Q x w) :
    ∀ q ∈ rootMarks x r, q ≤ 1 := by
  intro q hq
  obtain ⟨u,hu,hq⟩ := List.mem_flatten.mp hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact physical_le hx (hr i) (Finset.mem_toList.mp hp)

theorem coarse_total (n x : ℕ) (r : Divisors) (i : Owner) :
    totals (coarse n x r) i = Mass.ev (Mass.U x (r i)) := by
  rw [coarse,total_eq]
  rfl

theorem root_total (n : ℕ) (hx : 1 < x) (hr : ∀ i, r i ∈ Q x w) (i : Owner) :
    totals (coarse n x r) i = Real.log (r i) / (rho * Real.log x) :=
  (coarse_total n x r i).trans (Mass.div_mass hx (hr i))

theorem above_join {ι : Type} (s : Finset ι) (f : ι → List ℝ) (y : ℝ) :
    above y (s.toList.map f).flatten = ∑ i ∈ s, above y (f i) := by
  rw [←Finset.sum_map_toList]
  generalize s.toList = xs
  induction xs with
  | nil => simp [above]
  | cons i l ih => simp only [above,List.map_cons,List.flatten_cons,List.filter_append,
      List.sum_append,List.sum_cons] at *; rw [ih]

theorem physical_restrict (hx : 1 < x) (ha : a ∈ Q x w) (y : ℝ) :
    rho * (primeLogConfiguration (R x) a : Measure ℝ).real (Set.Ioc (y/rho) cap) =
      above y (a.primeFactors.toList.map (physical x)) := by
  have he := restricted_configuration_mass (R x) a (Mass.R_gt hx)
    (Set.Ioc (y/rho) cap) measurableSet_Ioc
  rw [FiniteMeasure.restrict_mass] at he
  change (primeLogConfiguration (R x) a : Measure ℝ).real (Set.Ioc (y/rho) cap) = _ at he
  rw [he,mul_sum,above,Sample.filtered_sum _ _ (fun q => y < q),sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have ht : Real.log p / Real.log (R x) = physical x p / rho := by
    rw [R,Real.log_rpow (show (0:ℝ)<x by exact_mod_cast Nat.zero_lt_of_lt hx),
      div_mul_eq_div_div_swap,physical]
  have hu : physical x p / rho ≤ cap := by
    rw [cap,←one_div]
    exact div_le_div_of_nonneg_right (physical_le hx ha hp) rho_positive.le
  simp only [ht,Set.mem_Ioc,hu,and_true,div_lt_div_iff_of_pos_right rho_positive,
    mul_ite,mul_zero,mul_div_cancel₀ _ rho_positive.ne']

theorem coarse_suffix (n : ℕ) (hx : 1 < x) (hr : ∀ i, r i ∈ Q x w) :
    suffix (coarse n x r) = response (rootMarks x r) n := by
  funext j
  rw [coarse,suffix,mul_sum,response,rootMarks,above_join]
  refine sum_congr rfl fun i _ => ?_
  rw [bands,suffix_eq]
  exact physical_restrict hx (hr i) _

#print axioms PrimeGap186.restricted_configuration_mass
#print axioms physical_le
#print axioms rootMarks_le
#print axioms coarse_total
#print axioms root_total
#print axioms above_join
#print axioms physical_restrict
#print axioms coarse_suffix
end
end PrimeGap37.Helmert.Partition

end

section


/-! target168_helmcert_audit.md §13.1. Only the true square vanishes
outside the small-root box. The two bounding sums use every divisor
of the original 186 prime product and its original totient density. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Partition
noncomputable section
open Box (Owner)
open Bridge (Tables h h_pos)
open Mass (cap Q)
open Harmonic (Roots ownerRoot BR permitted)
open BandTest (cells fullSquare passes mass step seed)
variable {n x w : ℕ} {r : Divisors}

def name (u : Roots x) : Divisors := fun i => ownerRoot (u i)
def trueValue (t : Tables) (n x : ℕ) (r : Divisors) : ℝ :=
  let q := totals (coarse n x r)
  fullSquare t q (passes (mass q) (rootMarks x r))
def density (r : Divisors) : ℝ := ∏ i, (Nat.totient (r i):ℝ)⁻¹
def exactTerm (t : Tables) (n x : ℕ) (r : Divisors) : ℝ :=
  density r * (if Squarefree (∏ i, r i) then trueValue t n x r else 0)
def boundTerm (t : Tables) (n : ℕ) (upper : Bool) (x : ℕ) (r : Divisors) : ℝ :=
  density r * (if Squarefree (∏ i, r i) then bracket t upper (coarse n x r) else 0)
def rootForm (t : Tables) (n : ℕ) (upper : Bool) (x w : ℕ) : ℝ :=
  ((BR x w)^37)⁻¹ *
    ∑ r ∈ Fintype.piFinset (fun _ : Owner => Q x w), boundTerm t n upper x r

theorem name_inj (x : ℕ) : Function.Injective (@name x) :=
  fun _ _ e => funext fun i => Mass.owner_inj x (congrFun e i)

attribute [local irreducible] F3.factor F3.polynomial F3.fragments

theorem trueValue_eq (t : Tables) (n : ℕ) (hx : 1 < x)
    (u : Roots x) (hu : permitted w u) :
    trueValue t n x (name u) = (F3.candidate t w u)^2 := by
  have he : totals (coarse n x (name u)) = Harmonic.totals u :=
    funext fun i => root_total n hx (Mass.permitted_Q hx u hu) i
  have hm : rootMarks x (name u) = F3.fragments u := by
    unfold rootMarks name F3.fragments F3.axis
    rfl
  unfold trueValue
  rw [he,hm]
  exact BandTest.full_eq t u hu

theorem exactTerm_eq (t : Tables) (n : ℕ) (hx : 1 < x)
    (u : Roots x) (hu : permitted w u) :
    (F3.candidate t w u)^2 / Ordinary.phi u = exactTerm t n x (name u) := by
  have hs : Squarefree (∏ i, name u i) := hu.1
  rw [exactTerm,ite_eq_left hs,trueValue_eq t n hx u hu,div_eq_mul_inv,mul_comm,
    density,prod_inv_distrib]
  rfl

theorem full_support (t : Tables) {q : RealCell.Totals} {m : BandTest.Mask}
    (hn : fullSquare t q m ≠ 0) (i : Owner) : q i < cap := by
  by_cases hl : RealCell.lifted t q = 0
  · have hs : (∑ k, cells q k) < 8155 := by
      by_contra hs
      exact hn (by simp [fullSquare,BandTest.projected,hs,hl])
    have hu : cells q i < 8155 := (single_le_sum (f:=cells q)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt hs
    have hh : q i < ((cells q i:ℝ)+1)*h :=
      (div_lt_iff₀ h_pos).mp (Nat.lt_floor_add_one (q i/h))
    have ha : (cells q i:ℝ)+1 ≤ 8155 := by exact_mod_cast hu
    exact (hh.trans_le (mul_le_mul_of_nonneg_right ha h_pos.le)).trans
      (by norm_num [cap,Bridge.rho,h])
  obtain ⟨a,ha,_⟩ := RealCell.nonzero t hl
  have ht : q i < ((a i).val + 1 : ℝ)*h := (ha i (Set.mem_univ i)).2
  have hu : ((a i).val + 1 : ℝ) ≤ 5904 := by exact_mod_cast (a i).isLt
  exact (ht.trans_le (mul_le_mul_of_nonneg_right hu h_pos.le)).trans Mass.cap_large

theorem actual_root (t : Tables) (hx : 1 < x) (hr : ∀ i, r i ∈ Q x w)
    (hn : exactTerm t n x r ≠ 0) : ∃ u : Roots x, permitted w u ∧ name u = r := by
  have hs : Squarefree (∏ i, r i) := by
    by_contra hs
    exact hn (by simp [exactTerm,hs])
  have ht : trueValue t n x r ≠ 0 := fun he => hn (by simp [exactTerm,he])
  have hu (i : Owner) : r i < x := by
    apply Mass.Q_bound hx (hr i)
    rw [←coarse_total n x r i]
    exact full_support t ht i
  choose a ha using fun i => Mass.owner_exists
    (Nat.pos_of_ne_zero ((Mass.Q_iff hx).mp (hr i)).1.ne_zero) (hu i)
  have e : name a = r := funext ha
  have hp : Harmonic.product a = ∏ i, r i := prod_congr rfl (fun i _ => ha i)
  refine ⟨a,?_,e⟩
  rw [permitted,hp]
  exact ⟨hs,Nat.coprime_fintype_prod_left_iff.mpr fun i => ((Mass.Q_iff hx).mp (hr i)).2.1⟩

theorem diagonal_eq (t : Tables) (n : ℕ) (hx : 1 < x) (w : ℕ) :
    Ordinary.diagonal t x w = ((BR x w)^37)⁻¹ *
      ∑ r ∈ Fintype.piFinset (fun _ : Owner => Q x w), exactTerm t n x r := by
  rw [Ordinary.diagonal,inv_pow]
  congr 1
  have hm (u : Roots x) (hn : (F3.candidate t w u)^2 / Ordinary.phi u ≠ 0) : permitted w u :=
    F3.permitted_of_candidate t w u (fun h => hn (by simp [h]))
  refine sum_bij_ne_zero (fun u _ _ => name u)
    (fun u _ h => Fintype.mem_piFinset.mpr (Mass.permitted_Q hx u (hm u h)))
    (fun _ _ _ _ _ _ e => name_inj x e) ?_
    (fun u _ h => exactTerm_eq t n hx u (hm u h))
  intro r hr hn
  obtain ⟨u,hu,rfl⟩ := actual_root t hx (Fintype.mem_piFinset.mp hr) hn
  exact ⟨u,mem_univ u,by rwa [exactTerm_eq t n hx u hu],rfl⟩

theorem sandwich_terms (t : Tables) (hx : 1 < x)
    (hr : ∀ i, r i ∈ Q x w) (hd : step n ≤ seed) :
    boundTerm t n false x r ≤ exactTerm t n x r ∧ exactTerm t n x r ≤ boundTerm t n true x r := by
  have hp : 0 ≤ density r := prod_nonneg (fun _ _ => by positivity)
  by_cases hs : Squarefree (∏ i, r i)
  · simp only [boundTerm,exactTerm,trueValue,ite_eq_left hs,bracket,coarse_suffix n hx hr]
    have hm := BandTest.sandwich t (totals (coarse n x r)) _ hd (rootMarks_le hx hr)
    exact ⟨mul_le_mul_of_nonneg_left hm.1 hp,mul_le_mul_of_nonneg_left hm.2 hp⟩
  simp [boundTerm,exactTerm,hs]

theorem sandwich_sum (t : Tables) (hx : 1 < x) (hw : 0 < w) (hd : step n ≤ seed) :
    rootForm t n false x w ≤ Ordinary.diagonal t x w ∧
      Ordinary.diagonal t x w ≤ rootForm t n true x w := by
  rw [diagonal_eq t n hx w,rootForm,rootForm]
  have h : 0 ≤ ((BR x w)^37)⁻¹ := inv_nonneg.mpr (pow_nonneg (Harmonic.BR_pos hx hw).le _)
  exact ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun _ hr =>
    (sandwich_terms t hx (Fintype.mem_piFinset.mp hr) hd).1) h,
    mul_le_mul_of_nonneg_left (sum_le_sum fun _ hr =>
    (sandwich_terms t hx (Fintype.mem_piFinset.mp hr) hd).2) h⟩

#print axioms name_inj
#print axioms trueValue_eq
#print axioms exactTerm_eq
#print axioms full_support
#print axioms actual_root
#print axioms diagonal_eq
#print axioms sandwich_terms
#print axioms sandwich_sum
end
end PrimeGap37.Helmert.Partition

end
