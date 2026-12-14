import Target168HelmCertReplayClassification

section


/-! target168_helmcert_audit.md §18. All class integrals use the same
physical law, including signed contributions on the low physical cells. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Sample (Field)
open PrimeGap37.Helmert.Partition (physicalLaw)
open Box (Grid)
open Extra (Wide embed)
open Bridge (h h_pos volume volume_pos volume_sq Tables)

def area (i : Fin 13) (x : Wide) : Set Field := event x ∩ group i
def portion (i : Fin 13) (x : Wide) := physicalLaw.real (area i x) / h^37
def piece (i : Fin 13) (x : Wide) := (∫ U in area i x, F U ∂physicalLaw) / volume
def pieceSq (i : Fin 13) (x : Wide) := ∫ U in area i x, (F U)^2 ∂physicalLaw
def square (i : Fin 13) := ∫ U in group i, (F U)^2 ∂physicalLaw

theorem area_meas (i : Fin 13) (x : Wide) : MeasurableSet (area i x) :=
  (event_meas _).inter (group_meas _)

theorem portion_nonneg (i : Fin 13) (x : Wide) : 0 ≤ portion i x :=
  div_nonneg measureReal_nonneg (pow_nonneg h_pos.le _)
theorem piece_nonneg (i : Fin 13) (x : Wide) : 0 ≤ pieceSq i x :=
  integral_nonneg fun _ => sq_nonneg _
theorem portion_low_null (x : Grid) : portion 12 (embed x) = 0 := by
  rw [portion,area,measureReal_def,low_last_null,ENNReal.toReal_zero,zero_div]

private theorem indicator_partition (g : Field → ℝ) (U : Field) :
    (∑ i, (group i).indicator g U) = blocked.indicator g U := by
  rw [sum_eq_single (classify U)]
  · by_cases hb : U ∈ blocked
    · rw [Set.indicator_of_mem (show U ∈ group (classify U) from ⟨hb,rfl⟩),
        Set.indicator_of_mem hb]
    rw [Set.indicator_of_notMem (show U ∉ group (classify U) from fun h => hb h.1),
      Set.indicator_of_notMem hb]
  · exact fun i _ hi => Set.indicator_of_notMem (fun he => hi (Eq.symm he.2)) _
  · simp

private theorem block_integral (x : Wide) {g : Field → ℝ} (hg : Integrable g physicalLaw) :
    ∑ i, (∫ U in area i x, g U ∂physicalLaw) =
    ∫ U in event x, blocked.indicator g U ∂physicalLaw := by
  have he (i : Fin 13) : (∫ U in area i x, g U ∂physicalLaw) =
      ∫ U in event x, (group i).indicator g U ∂physicalLaw :=
    (setIntegral_indicator (group_meas i)).symm
  simp_rw [he]
  rw [← integral_finsetSum univ (fun i _ => (hg.indicator (group_meas i)).restrict)]
  simp_rw [indicator_partition]

theorem sum_portion (x : Grid) : (∑ i, portion i (embed x)) = failure x := by
  have he := block_integral (embed x) (integrable_const (1 : ℝ))
  rw [setIntegral_indicator blocked_meas] at he
  simp only [setIntegral_const,smul_eq_mul,mul_one] at he
  unfold portion failure
  rw [←sum_div,he]

theorem sum_piece (x : Wide) : ∑ i, piece i x = deletedCell x := by
  unfold piece deletedCell
  rw [←sum_div,block_integral x F_int]
  simp_rw [D_indicator]

theorem piece_total (i : Fin 13) : ∑ x, pieceSq i x ≤ square i := by
  have he := integral_mono (integrable_finsetSum univ (fun x _ =>
    (F_sq_int.indicator (event_meas x)).restrict (s:=group i))) F_sq_int.restrict events_le
  rw [integral_finsetSum univ (fun x _ =>
    (F_sq_int.indicator (event_meas x)).restrict (s:=group i))] at he
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) he
  rw [setIntegral_indicator (event_meas x),Set.inter_comm]
  rfl

theorem low_square (i : Fin 13) (x : Grid) :
    portion i (embed x) * lowTable x ^ 2 = pieceSq i (embed x) := by
  have he : (∫ U in area i (embed x), (F U)^2 ∂physicalLaw) =
      ∫ _U in area i (embed x), (lowValue x)^2 ∂physicalLaw := by
    rw [←integral_indicator (area_meas _ _),←integral_indicator (area_meas _ _)]
    apply integral_congr_ae
    filter_upwards [low_on_cell x] with U hu
    by_cases hm : U ∈ area i (embed x)
    · rw [Set.indicator_of_mem hm,Set.indicator_of_mem hm,hu hm.1]
    rw [Set.indicator_of_notMem hm,Set.indicator_of_notMem hm]
  rw [pieceSq,he,setIntegral_const,smul_eq_mul,portion,lowTable,←volume_sq,mul_pow]
  have := volume_pos.ne'
  field_simp

theorem low_square_bound (i : Fin 13) :
    ∑ x, portion i (embed x) * lowTable x ^ 2 ≤ square i := by
  have hi : Function.Injective embed := fun _ _ e => funext fun j => Fin.ext
    (congrArg (@Fin.val 5904) (congrFun e j))
  simp_rw [low_square]
  refine le_trans ?_ (piece_total i)
  rw [←sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => piece_nonneg i x

#print axioms area_meas
#print axioms portion_nonneg
#print axioms piece_nonneg
#print axioms portion_low_null
#print axioms sum_portion
#print axioms sum_piece
#print axioms piece_total
#print axioms low_square
#print axioms low_square_bound
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §18. A class can have a signed integral.
Cauchy uses the probability of that same class and its full square. -/
open MeasureTheory Finset
open scoped ENNReal Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Sample (Field)
open PrimeGap37.Helmert.Partition (physicalLaw)
open Extra (Wide)
open Bridge (Tables X volume h h_pos volume_pos volume_sq)

theorem cell_cauchy (s : Set Field) :
    (∫ U in s, F U ∂physicalLaw)^2 ≤ physicalLaw.real s *
      ∫ U in s, (F U)^2 ∂physicalLaw := by
  by_cases hs : physicalLaw s = 0
  · rw [setIntegral_measure_zero F hs,setIntegral_measure_zero _ hs]
    simp
  have hm : 0 < physicalLaw.real s := lt_of_le_of_ne measureReal_nonneg
    ((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hs).symm
  let a := (∫ U in s, F U ∂physicalLaw) / physicalLaw.real s
  have he : 0 ≤ ∫ U in s, ((F U)^2 - (2*a)*(F U) + a^2) ∂physicalLaw := by
    refine integral_nonneg fun U => ?_
    exact le_trans (sq_nonneg (F U - a)) (le_of_eq (by ring))
  have hi := F_sq_int.restrict (s:=s)
  have hj := (F_int.restrict (s:=s)).const_mul (2*a)
  rw [integral_add (hi.sub' hj) (integrable_const (a^2)),integral_sub hi hj,
    integral_const_mul,integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at he
  unfold a at he
  field_simp at he
  linarith only [he]

theorem piece_bound (i : Fin 13) (x : Wide) :
    piece i x ^ 2 ≤ portion i x * pieceSq i x := by
  rw [piece,portion,pieceSq,div_pow,volume_sq,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (cell_cauchy _) (pow_nonneg h_pos.le _)

def usable (x : Wide) : Prop := ∃ a, ∀ i, i ≠ a → (x i).val < 2952
def clipped (i : Fin 13) (x : Wide) := if usable x then piece i x else 0
def signed (t : Tables) (i : Fin 13) := ∑ x, clipped i x * X t x

private theorem off_single (A : Finset Tag) (c : Tag → ℝ)
    (ha : ∀ j ∈ A, Extra.single j) {x : Wide} (hu : ¬ usable x) : synthesis A c x = 0 := by
  unfold usable at hu
  push Not at hu
  refine sum_eq_zero fun j hj => ?_
  obtain ⟨a,_,ha⟩ := ha j hj
  obtain ⟨k,hk,hx⟩ := hu a
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ k)
    (Extra.low_on_high (ha k hk) hx))

theorem off_X (t : Tables) {x : Wide} (hu : ¬ usable x) : X t x = 0 :=
  off_single _ _ Extra.kept_single hu

theorem clipped_bound (i : Fin 13) (x : Wide) {p : ℝ}
    (hp : 0 ≤ p) (he : usable x → portion i x ≤ p) :
    clipped i x ^ 2 ≤ p * pieceSq i x := by
  unfold clipped
  split_ifs with hu
  · exact (piece_bound i x).trans (mul_le_mul_of_nonneg_right (he hu) (piece_nonneg i x))
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg hp (piece_nonneg i x)

theorem lostX_sum (t : Tables) : lostX t = ∑ i, signed t i := by
  unfold lostX signed
  rw [sum_comm (s:=univ (α:=Fin 13))]
  refine sum_congr rfl fun x _ => ?_
  by_cases hu : usable x
  · simp_rw [clipped,ite_eq_left hu,←sum_mul,sum_piece]
  simp only [off_X t hu,mul_zero,sum_const_zero]

#print axioms cell_cauchy
#print axioms piece_bound
#print axioms off_X
#print axioms clipped_bound
#print axioms lostX_sum
end
end PrimeGap37.Helmert.Receipt

end

section


/-! target168_helmcert_audit.md §18. Round up the 13 original grouped
integrals at 10^-18 before using them a second time in the five columns. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Receipt
noncomputable section
open Extra (embed)
open Box (Grid Table)
open Bridge (Tables)

def nodes (i : Fin 13) : ℝ :=
  (![60068876251,5722383626,71364572550,542569739231,
    2861481202696,1007301465482,1329018617174,1574117402506,
    1605075531082,817496757156,338358378631,12573942021055,4472983107099] i : ℝ)/10^18

theorem nodes_le (i : Fin 13) : nodes i ≤ PrimeGap37.HelmHighLoss.mass i := by
  fin_cases i <;> norm_num [nodes,PrimeGap37.HelmHighLoss.mass]

def lowPart (i : Fin 13) (x : Grid) := portion i (embed x)

def columns : Columns.Failure where
  small := fun x => lowPart 0 x + lowPart 1 x
  low₂ := lowPart 2
  low₃ := lowPart 3
  rest := fun x => lowPart 4 x + lowPart 5 x + lowPart 6 x + lowPart 7 x +
    lowPart 8 x + lowPart 9 x + lowPart 10 x
  rank₂ := lowPart 11

private theorem collect (f : Fin 13 → ℝ) (hz : f 12 = 0) :
    (f 0+f 1)+f 2+f 3+(f 4+f 5+f 6+f 7+f 8+f 9+f 10)+f 11 = ∑ i, f i := by
  simp [Fin.sum_univ_succ,hz]
  ring

theorem classes_eq : columns.all = failure := by
  funext x
  rw [←sum_portion]
  exact collect (fun i => portion i (embed x)) (portion_low_null x)

theorem classes_nonneg (x : Grid) : 0 ≤ columns.small x ∧ 0 ≤ columns.low₂ x ∧
    0 ≤ columns.low₃ x ∧ 0 ≤ columns.rest x ∧ 0 ≤ columns.rank₂ x := by
  have hp (i : Fin 13) : 0 ≤ lowPart i x := portion_nonneg i _
  exact ⟨add_nonneg (hp 0) (hp 1),hp 2,hp 3,
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (hp 4) (hp 5)) (hp 6)) (hp 7)) (hp 8)) (hp 9)) (hp 10),hp 11⟩

def NodeBound : Prop := ∀ i : Fin 13, square i ≤ nodes i

theorem upper_nodes (hm : NodeBound) (i : Fin 13) :
    ∑ x, pieceSq i x ≤ PrimeGap37.HelmHighLoss.mass i :=
  (piece_total i).trans ((hm i).trans (nodes_le i))

theorem lower_nodes (hm : NodeBound) (i : Fin 13) :
    ∑ x, lowPart i x * lowTable x ^ 2 ≤ nodes i :=
  (low_square_bound i).trans (hm i)

theorem small_nodes (hm : NodeBound) :
    ∑ x, columns.small x * lowTable x ^ 2 ≤ 0.000000065791260 := by
  simp only [columns,add_mul,sum_add_distrib]
  exact (add_le_add (lower_nodes hm 0) (lower_nodes hm 1)).trans (by norm_num [nodes])

theorem rest_nodes (hm : NodeBound) :
    ∑ x, columns.rest x * lowTable x ^ 2 ≤ 0.000009532849355 := by
  simp only [columns,add_mul,sum_add_distrib]
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (lower_nodes hm 4) (lower_nodes hm 5)) (lower_nodes hm 6))
      (lower_nodes hm 7)) (lower_nodes hm 8)) (lower_nodes hm 9))
      (lower_nodes hm 10)).trans (by norm_num [nodes])

open Hierarchy (region top)
structure LowProb : Prop where
  high : ∀ x, columns.rest x + columns.rank₂ x ≤ 0.345
  off_top : ∀ x ∉ region top, columns.rank₂ x = 0 ∧ columns.low₃ x + columns.rest x ≤ 0.087
  off_middle : ∀ x ∉ region (Hierarchy.area 1166),
    columns.rest x = 0 ∧ columns.low₂ x + columns.low₃ x ≤ 0.018
  off_outer : ∀ x ∉ region (Hierarchy.area 1000), columns.low₃ x = 0 ∧ columns.low₂ x ≤ 0.003
  rank : ∀ x, columns.rank₂ x ≤ 0.079
  above48000 : ∀ x, columns.low₃ x + columns.rest x + columns.rank₂ x ≤ 0.395
  above40000 : ∀ x ∉ region top, columns.low₂ x + (columns.low₃ x + columns.rest x) ≤ 0.120

theorem actual_low (hm : NodeBound) (hp : LowProb) : Columns.Conditions columns lowTable :=
  ⟨classes_nonneg,fun x => by rw [classes_eq]; exact (failure_bounds x).2,hp.high,
   hp.off_top,hp.off_middle,hp.off_outer,small_nodes hm,
   (lower_nodes hm 2).trans (by norm_num [nodes]),
   (lower_nodes hm 3).trans (by norm_num [nodes]),rest_nodes hm,
   (lower_nodes hm 11).trans (by norm_num [nodes])⟩

theorem low_paid (t : Tables) (h : Numbers t) (hm : NodeBound) (hp : LowProb) :
    lostY t ≤ 0.000028597656 :=
  low_fee t h columns classes_eq (actual_low hm hp) ⟨hp.rank,hp.above48000,hp.above40000⟩

#print axioms nodes_le
#print axioms classes_eq
#print axioms classes_nonneg
#print axioms upper_nodes
#print axioms lower_nodes
#print axioms small_nodes
#print axioms rest_nodes
#print axioms actual_low
#print axioms low_paid
end
end PrimeGap37.Helmert.Receipt

end
