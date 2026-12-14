import Target168RoughDice

/-! target168_rough_dice.md §1. The actual 36-axis price integral before
    projecting onto the four upper events. -/
open MeasureTheory Finset Function
open scoped Classical ENNReal
noncomputable section
namespace PrimeGap37.RoughDice
open Helmert.SmallTail
open Helmert.Insertion (Config)
open Helmert.SmallGram (vector)

def block (x : Codes 36) (d : Throws 36) :=
  Set.pi Set.univ fun i => event (vector x i) (d i)
def stamp (Y : Fin 36 → Config) := ⌈100000*(∑ i, length (Y i))⌉₊
def actual (Y : Fin 36 → Config) := RoughPrice.physical (stamp Y)

theorem block_meas (x : Codes 36) (d : Throws 36) : MeasurableSet (block x d) :=
  MeasurableSet.univ_pi fun _ => event_meas _ _

theorem block_cover (x : Codes 36) : (⋃ d, block x d) = sector (vector x) := by
  ext Y
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨d,h⟩ i _
    have hx : Y i ∈ ⋃ a, event (vector x i) a :=
      Set.mem_iUnion.mpr ⟨d i,h i (Set.mem_univ _)⟩
    rwa [event_all] at hx
  intro h
  have hx (i : Fin 36) : ∃ a, Y i ∈ event (vector x i) a := by
    rw [←Set.mem_iUnion,event_all]
    exact h i (Set.mem_univ _)
  choose d hd using hx
  exact ⟨d,fun i _ => hd i⟩

theorem block_disjoint (x : Codes 36) : Pairwise (Disjoint on block x) := by
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  intro Y ha hb
  apply hab
  funext i
  by_contra h
  have hh : Disjoint (event (vector x i) (a i)) (event (vector x i) (b i)) :=
    events_disjoint _ h
  exact Set.disjoint_left.mp hh (ha i (Set.mem_univ _)) (hb i (Set.mem_univ _))

theorem block_weight (x : Codes 36) (d : Throws 36) :
    (fieldLaw 36).real (block x d) = massOn (vector x) d := by
  rw [Measure.real, fieldLaw, block, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem sector_weight (x : Codes 36) :
    (fieldLaw 36).real (sector (vector x)) = volumeOn (vector x) := by
  rw [Measure.real, fieldLaw, sector, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

theorem stamp_le {x : Codes 36} {d : Throws 36} {Y : Fin 36 → Config} (hY : Y ∈ block x d) :
    stamp Y ≤ (40*size x + total d + 1)/2 := by
  have h : 200000*(∑ i, length (Y i)) ≤ (40:ℝ)*size x + total d := by
    unfold size total
    rw [mul_sum,Nat.cast_sum,Nat.cast_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have ha : length (Y i) < cut (x i).val ((d i).val+1) :=
      (show length (Y i) ∈ piece (vector x i) (d i) from hY i (Set.mem_univ _)).2
    unfold cut step at ha
    linarith only [ha]
  let r := (40*size x + total d + 1)/2
  have hr : 40*size x + total d ≤ 2*r := by dsimp [r]; omega
  have hr' : (40:ℝ)*size x + total d ≤ 2*(r:ℝ) := by exact_mod_cast hr
  exact Nat.ceil_le.mpr (by change _ ≤ (r:ℝ); linarith only [h,hr'])

theorem last_stamp {x : Codes 36} (hx : size x ≤ 1421) (d : Throws 36) :
    (40*size x + total d + 1)/2 ≤ 29140 := by
  have hd := total_le d
  omega

theorem actual_meas : Measurable actual :=
  (measurable_of_countable RoughPrice.physical).comp
    ((measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      length_meas.comp (measurable_pi_apply i))).nat_ceil)

theorem block_int {x : Codes 36} (hx : size x ≤ 1421) (d : Throws 36) :
    IntegrableOn actual (block x d) (fieldLaw 36) := by
  refine Measure.integrableOn_of_bounded (measure_ne_top _ _) actual_meas.aestronglyMeasurable
    (M:=∑ i ∈ range 29141, ‖RoughPrice.physical i‖) ?_
  filter_upwards [ae_restrict_mem (μ:=fieldLaw 36) (block_meas x d)] with Y hY
  exact single_le_sum (f:=fun i => ‖RoughPrice.physical i‖) (fun _ _ => norm_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le ((stamp_le hY).trans (last_stamp hx d))))

theorem block_price {x : Codes 36} (hx : size x ≤ 1421) (d : Throws 36) :
    massOn (vector x) d * offered (40*size x + total d) ≤
      ∫ Y in block x d, actual Y ∂fieldLaw 36 := by
  have he := setIntegral_mono_on
    (f:=fun _ => offered (40*size x + total d)) (integrableOn_const (measure_ne_top _ _))
    (block_int hx d) (block_meas x d) (fun Y hY => by
      unfold offered actual
      rw [min_eq_left (last_stamp hx d)]
      exact RoughPrice.physical_dec (stamp_le hY) (last_stamp hx d))
  rwa [setIntegral_const,smul_eq_mul,block_weight] at he

theorem physical_average {x : Codes 36} (hx : size x ≤ 1421) :
    uniform 36 (40*size x) * (fieldLaw 36).real (sector (vector x)) ≤
      ∫ Y in sector (vector x), actual Y ∂fieldLaw 36 := by
  rw [sector_weight,mul_comm,←block_cover,integral_iUnion_fintype
    (block_meas x) (block_disjoint x) (block_int hx)]
  exact (product_lower (vector x) _).trans (sum_le_sum fun d _ => block_price hx d)

#print axioms block_meas
#print axioms block_cover
#print axioms block_disjoint
#print axioms block_weight
#print axioms sector_weight
#print axioms stamp_le
#print axioms last_stamp
#print axioms actual_meas
#print axioms block_int
#print axioms block_price
#print axioms physical_average
end PrimeGap37.RoughDice
end
