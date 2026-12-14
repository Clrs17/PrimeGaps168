import Target168HelmCertReplayField

section


/-! target168_helmcert_audit.md §20.1. One ordered bin in the original
physical-law integral. The unit price is the exact upward 48-bit rounding. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
open Sample (Field)
open Bridge (h h_pos)
open Mass (cap)
open Extra (Wide)
open Witness (Mark indices allowed weight admissible)
open Receipt (event)
open PrimeGap37.Helmert.Partition (physicalLaw)

def charge (x : Wide) (m : Mark) : ℝ :=
  if allowed m (indices x) then weight m else 0

theorem charge_nonneg (x : Wide) (m : Mark) : 0 ≤ charge x m := by
  unfold charge
  split
  · exact Witness.weight_nonneg m
  exact le_rfl

theorem band_pos {i : Bin} (hi : 1 < i.val) {u : ℝ} (hu : u ∈ band i) : 0 < u :=
  lt_trans (mul_pos (sub_pos.mpr (by exact_mod_cast hi)) h_pos) hu.1

theorem band_integral (i : Bin) {f : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hs : ∀ u ∉ band i, f u = 0)
    (hc : ∀ u ∈ band i, f u ≤ C * (ENNReal.ofReal h)⁻¹) :
    (∫⁻ u in Set.Ioc (0:ℝ) cap, f u ∂volume) ≤ C := by
  refine le_trans (setLIntegral_le_lintegral _ _) ?_
  have hb : MeasurableSet (band i) := measurableSet_Ioc
  let g : ℝ → ℝ≥0∞ := fun _ => C * (ENNReal.ofReal h)⁻¹
  have hm : f ≤ (band i).indicator g := by
    intro u
    by_cases hu : u ∈ band i
    · rw [Set.indicator_of_mem hu]
      exact hc u hu
    rw [hs u hu]
    exact zero_le
  refine (lintegral_mono hm).trans ?_
  rw [lintegral_indicator hb]
  unfold g
  rw [setLIntegral_const,band_size,mul_assoc,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr h_pos) ENNReal.ofReal_ne_top,mul_one]

theorem bin_price (m : Mark) {wide : Bool} (ha : admissible wide m)
    {u v : ℝ} (hu : u ∈ band m.i) (hv : v ∈ band m.k) :
    ENNReal.ofReal (1/u) * ENNReal.ofReal (1/v) ≤
      ENNReal.ofReal (weight m) * (ENNReal.ofReal h)⁻¹ * (ENNReal.ofReal h)⁻¹ := by
  have hk : 1 < m.k.val := lt_of_lt_of_le (by decide : 1 < 1725) ha.1
  have hi := hk.trans_le ha.2.1
  have hu₀ := band_pos hi hu
  have hv₀ := band_pos hk hv
  have hw := Witness.unit_price m (band_units.mp hu).1 (band_units.mp hv).1 hi hk
  have he : (1/u)*(1/v) ≤ weight m / h / h := by
    rw [le_div_iff₀ h_pos,le_div_iff₀ h_pos]
    refine le_trans (le_of_eq ?_) hw
    have hh := h_pos
    field_simp
  rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ (1:ℝ)/u)]
  have hb := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_div_of_pos h_pos,ENNReal.ofReal_div_of_pos h_pos] at hb
  exact hb

theorem observed_price (x : Wide) (m : Mark) {wide : Bool} (ha : admissible wide m)
    {u v : ℝ} (hu : u ∈ band m.i) (hv : v ∈ band m.k) :
    density m.i u * (density m.k v * observed x m u v) ≤
      ENNReal.ofReal (charge x m) * ENNReal.ofReal h ^ 37 *
      (ENNReal.ofReal h)⁻¹ * (ENNReal.ofReal h)⁻¹ := by
  have hk : 1 < m.k.val := lt_of_lt_of_le (by decide : 1 < 1725) ha.1
  have hu₀ := (band_pos (hk.trans_le ha.2.1) hu).le
  have hv₀ := (band_pos hk hv).le
  by_cases he : allowed m (indices x)
  · rw [density,density,Set.indicator_of_mem hu,Set.indicator_of_mem hv,
      charge,ite_eq_left he,←mul_assoc]
    refine (mul_le_mul' (bin_price m ha hu hv) (twice_bound x m.a m.b hu₀ hv₀)).trans ?_
    exact le_of_eq (by ac_rfl)
  rw [observed_zero x m hu hv hu₀ hv₀ he,mul_zero,mul_zero]
  exact zero_le

theorem ordered_price (x : Wide) (m : Mark) {wide : Bool} (ha : admissible wide m) :
    (∫⁻ U in event x, twice m U ∂physicalLaw) ≤
      ENNReal.ofReal (charge x m) * ENNReal.ofReal h ^ 37 := by
  rw [twice_selected]
  refine band_integral m.i (fun u hu => ?_) (fun u hu => ?_)
  · rw [density,Set.indicator_of_notMem hu,zero_mul]
  have hd : density m.i u ≠ ∞ := by
    rw [density,Set.indicator_of_mem hu]
    exact ENNReal.ofReal_ne_top
  rw [←lintegral_const_mul' _ _ hd]
  refine band_integral m.k (fun v hv => ?_) (fun v hv => observed_price x m ha hu hv)
  rw [density,density,Set.indicator_of_notMem hv,zero_mul,mul_zero]

#print axioms charge_nonneg
#print axioms band_pos
#print axioms band_integral
#print axioms bin_price
#print axioms observed_price
#print axioms ordered_price
end
end PrimeGap37.Helmert.Insertion

end

section


/-! target168_helmcert_audit.md §20.1. The only ordered boxes charged
are the actual members of rankBoxes wide that survive the cell condition. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
open Sample (Field)
open Bridge (h)
open Extra (Wide)
open Witness (Mark indices rankBoxes cost admissible)
open Receipt (event)
open PrimeGap37.Helmert.Partition (physicalLaw)

def budget (wide : Bool) (U : Field) := ∑ m ∈ rankBoxes wide, twice m U

private theorem mem_all {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] (a : A) :
    a ∈ univ.filter p ↔ p a := by simp

theorem rank_member (wide : Bool) (m : Mark) :
    m ∈ rankBoxes wide ↔ admissible wide m := mem_all (admissible wide) m

attribute [local irreducible] Witness.rankBoxes

theorem budget_meas (wide : Bool) : Measurable (budget wide) :=
  Finset.measurable_fun_sum _ (fun m _ => twice_meas m)

theorem rank_price (wide : Bool) (x : Wide) :
    (∫⁻ U in event x, budget wide U ∂physicalLaw) ≤
      ENNReal.ofReal (cost (rankBoxes wide) (indices x)) * ENNReal.ofReal h ^ 37 := by
  have he : cost (rankBoxes wide) (indices x) = ∑ m ∈ rankBoxes wide, charge x m := rfl
  rw [he,ENNReal.ofReal_sum_of_nonneg (fun m _ => charge_nonneg x m),Finset.sum_mul]
  unfold budget
  rw [lintegral_finsetSum _ (f:=twice) (fun m _ => twice_meas m)]
  exact sum_le_sum fun m hm => ordered_price x m ((rank_member wide m).mp hm)

#print axioms rank_member
#print axioms budget_meas
#print axioms rank_price
end
end PrimeGap37.Helmert.Insertion

end

section


/-! target168_helmcert_audit.md §20.1. Singleton charges in the true
finite half-open layer of the same marked draw. No assumption of distinct
owners or different real values. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
open Sample (Field World Index draw mark)
open Box (Owner)
open BandTest (seed)
open Bridge (rho)
open Mass (rho_positive)

def position (Ω : World) (j : Index) : ℝ := (Ω j.1).2 j.2
def debit (u v : ℝ) : ℝ≥0∞ := if u = v then ENNReal.ofReal u else 0
def atom (U : Field) (v : ℝ) := Sample.total U {v}
variable {Ω : World} {S : Finset Index} {j l : Index}

theorem mark_eq (Ω : World) (j : Index) : mark Ω j = rho * position Ω j := rfl

theorem point_pos (hs : Sample.valid Ω S) (hj : j ∈ S) : 0 < position Ω j := by
  have he := BandTest.seed_pos.trans (hs.1 j hj).2.1
  rw [mark_eq] at he
  exact pos_of_mul_pos_right he rho_positive.le

theorem atom_eq (U : Field) (v : ℝ) :
    atom U v = ∑ a, (U a : Measure ℝ) {v} := by
  rw [atom,Sample.total,Measure.finsetSum_apply]

theorem atom_lower (hs : Sample.valid Ω S) (v : ℝ) :
    (∑ i ∈ S, debit (position Ω i) v) ≤ atom (draw Ω) v := by
  have he (i : Index) : (ENNReal.ofReal ((Ω i.1).2 i.2) •
      Measure.dirac ((Ω i.1).2 i.2)) ({v} : Set ℝ) = debit (position Ω i) v := by
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton v)]
    by_cases hi : position Ω i = v
    · simp [position] at hi
      simp [debit,position,hi]
    simp [position] at hi
    simp [debit,position,hi]
  have hm : ((Sample.total (draw Ω)).restrict (Set.Ioi (seed/rho))) {v} ≤
      atom (draw Ω) v := Measure.restrict_le_self _
  rw [hs.2,Measure.finsetSum_apply] at hm
  simpa only [he] using hm

theorem atom_pair (hs : Sample.valid Ω S) (hj : j ∈ S) (hl : l ∈ S) (hne : j ≠ l) :
    ENNReal.ofReal (position Ω j) ≤ atom (draw Ω) (position Ω j) ∧
    ENNReal.ofReal (position Ω l) + debit (position Ω j) (position Ω l) ≤ atom (draw Ω) (position Ω l) := by
  constructor
  · have he := single_le_sum (f:=fun i => debit (position Ω i) (position Ω j))
      (fun _ _ => zero_le) hj
    rw [show debit (position Ω j) (position Ω j) = _ from ite_eq_left rfl] at he
    exact he.trans (atom_lower hs _)
  have ht : ({l,j} : Finset Index) ⊆ S := by simp [insert_subset_iff,hj,hl]
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun i => debit (position Ω i) (position Ω l))
    ht (fun _ _ _ => zero_le)
  rw [sum_pair hne.symm,show debit (position Ω l) (position Ω l) = _ from ite_eq_left rfl] at he
  exact he.trans (atom_lower hs _)

theorem residual_le (c : Config) (u v : ℝ) :
    (c : Measure ℝ) {v} ≤ (residual c u : Measure ℝ) {v} + debit u v := by
  rw [residual_coe,Measure.add_apply,Measure.restrict_apply (measurableSet_singleton v),
    Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton v)]
  by_cases he : u = v
  · subst v
    simpa [debit,excess] using
      (le_tsub_add : (c : Measure ℝ) {u} ≤ (c : Measure ℝ) {u} - ENNReal.ofReal u +
        ENNReal.ofReal u)
  have hh : ({v} : Set ℝ) ⊆ {u}ᶜ := by simp [he]
  rw [Set.inter_eq_self_of_subset_left hh]
  exact le_trans le_self_add le_self_add

theorem atom_drop (U : Field) (a : Owner) (u v : ℝ) :
    atom U v ≤ atom (drop U a u) v + debit u v := by
  let w (T : Field) (b : Owner) := (T b : Measure ℝ) {v}
  have he : ∑ b ∈ univ.erase a, w (drop U a u) b = ∑ b ∈ univ.erase a, w U b := by
    apply sum_congr rfl
    intro b hb
    simp [w,drop,(mem_erase.mp hb).1]
  rw [atom_eq,atom_eq,←sum_erase_add _ (w U) (mem_univ a),
    ←sum_erase_add _ (w (drop U a u)) (mem_univ a),he,add_assoc]
  exact add_le_add_right (by simpa [w,drop] using residual_le (U a) u v) _

theorem atom_after (U : Field) (a : Owner) (u v : ℝ)
    (hv : ENNReal.ofReal v + debit u v ≤ atom U v) :
    ENNReal.ofReal v ≤ atom (drop U a u) v := by
  have he : debit u v ≠ ∞ := by unfold debit; split <;> simp
  exact (ENNReal.add_le_add_iff_right he).mp (hv.trans (atom_drop U a u v))

#print axioms mark_eq
#print axioms point_pos
#print axioms atom_eq
#print axioms atom_lower
#print axioms atom_pair
#print axioms residual_le
#print axioms atom_drop
#print axioms atom_after
end
end PrimeGap37.Helmert.Insertion

end

section


/-! target168_helmcert_audit.md §20.1. The sum of ordered selections
covers the two actual positions, also when both have the same value. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Insertion
noncomputable section
open Sample (Field World Index draw)
open Box (Owner)
open Witness (Mark rankBoxes admissible)
attribute [local irreducible] Witness.rankBoxes
variable {U : Field} {u v : ℝ} {i k : Bin}

theorem pick_one (a : Owner) (g : Field → ℝ≥0∞) (U : Field) (hu : u ∈ band i) :
    ENNReal.ofReal (1/u) * g (drop U a u) * (U a : Measure ℝ) {u} ≤ pick a i g U := by
  have he := setLIntegral_le_lintegral (μ:=(U a : Measure ℝ)) {u}
    (fun x => density i x * g (drop U a x))
  rw [lintegral_singleton,density,Set.indicator_of_mem hu] at he
  exact he

theorem atom_price (hu : 0 < u) (ha : ENNReal.ofReal u ≤ atom U u) :
    1 ≤ ∑ a, ENNReal.ofReal (1/u) * (U a : Measure ℝ) {u} := by
  rw [←mul_sum,←atom_eq,ENNReal.ofReal_div_of_pos hu,ENNReal.ofReal_one,one_div]
  exact (ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hu)
    ENNReal.ofReal_ne_top).symm.le.trans (mul_le_mul' le_rfl ha)

theorem once_cover (hv : v ∈ band k) (hv₀ : 0 < v) (ha : ENNReal.ofReal v ≤ atom U v) :
    1 ≤ ∑ b, once b k U := by
  refine (atom_price hv₀ ha).trans (sum_le_sum fun b _ => ?_)
  simpa only [mul_one,once] using pick_one b (fun _ => 1) U hv

theorem twice_owner (a : Owner) (hu : u ∈ band i) (hv : v ∈ band k) (hv₀ : 0 < v)
    (ha : ENNReal.ofReal v + debit u v ≤ atom U v) :
    ENNReal.ofReal (1/u) * (U a : Measure ℝ) {u} ≤
      ∑ b : Owner, twice ⟨a,b,i,k⟩ U := by
  have he := once_cover hv hv₀ (atom_after U a u v ha)
  have hw : ENNReal.ofReal (1/u) * (U a : Measure ℝ) {u} ≤
      (ENNReal.ofReal (1/u) * (∑ b, once b k (drop U a u))) * (U a : Measure ℝ) {u} :=
    mul_le_mul' ((mul_one _).symm.le.trans (mul_le_mul' le_rfl he)) le_rfl
  rw [mul_sum,sum_mul] at hw
  exact hw.trans (sum_le_sum fun b _ => pick_one a (once b k) U hu)

def bindOwners (i k : Bin) (p : Owner × Owner) : Mark := ⟨p.1,p.2,i,k⟩
theorem bind_inj (i k : Bin) : Function.Injective (bindOwners i k) := by
  intro p q he
  exact Prod.ext (congrArg Mark.a he) (congrArg Mark.b he)

theorem twice_total (wide : Bool) (ha : ∀ a b, admissible wide ⟨a,b,i,k⟩)
    (hu : u ∈ band i) (hv : v ∈ band k) (hu₀ : 0 < u) (hv₀ : 0 < v)
    (h₁ : ENNReal.ofReal u ≤ atom U u)
    (h₂ : ENNReal.ofReal v + debit u v ≤ atom U v) :
    1 ≤ budget wide U := by
  have hl : 1 ≤ ∑ p ∈ (univ ×ˢ univ : Finset (Owner × Owner)), twice (bindOwners i k p) U := by
    rw [sum_product]
    exact (atom_price hu₀ h₁).trans (sum_le_sum fun a _ => twice_owner a hu hv hv₀ h₂)
  refine hl.trans (sum_le_sum_of_injOn (bindOwners i k) (bind_inj i k).injOn ?_
    (fun _ _ => le_rfl) (fun _ _ _ => zero_le))
  intro m hm
  obtain ⟨p,_,rfl⟩ := mem_image.mp hm
  exact (rank_member wide _).mpr (ha p.1 p.2)

theorem budget_cover {Ω : World} {S : Finset Index} (hs : Sample.valid Ω S)
    {j l : Index} (hj : j ∈ S) (hl : l ∈ S) (hne : j ≠ l) (wide : Bool)
    (ha : ∀ a b, admissible wide ⟨a,b,i,k⟩)
    (hu : position Ω j ∈ band i) (hv : position Ω l ∈ band k) : 1 ≤ budget wide (draw Ω) := by
  obtain ⟨h₁,h₂⟩ := atom_pair hs hj hl hne
  exact twice_total wide ha hu hv (point_pos hs hj) (point_pos hs hl) h₁ h₂

#print axioms pick_one
#print axioms atom_price
#print axioms once_cover
#print axioms twice_owner
#print axioms bind_inj
#print axioms twice_total
#print axioms budget_cover
end
end PrimeGap37.Helmert.Insertion

end
