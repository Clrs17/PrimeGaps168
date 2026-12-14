import Target168HelmCertReplayJoint
import Target168GateAuditFubini

section




/-! target168_helmcert_smalltail.md §10.3. Apply the exact single
family and the same four tail tests as the ordinary physical law. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

open GateAuditFrozen (fixed)
open GateAuditRead (good draw)
open GateAuditFubini (parent)
open Insertion (Config)
def phi := scaled RoughWitness.profile
def theta := scaled RoughWitness.weight
def raw (X : Config) := ⌊5000 * length X⌋₊
def keys (X : Fin 37 → Config) : Slots 37 := fun i => raw (X i)
def allowed (X : Fin 37 → Config) := ∀ p : Row, jointTail p X ≤ threshold p

theorem stencil_fixed (v : Slots 37) :
    GateAuditLaw.stencil RoughWitness.trial v = trialAt phi theta v := by
  unfold phi theta
  rw [mother_value]
  let _ : Unique (Fin RoughWitness.trial.families) := (inferInstance : Unique (Fin 1))
  rw [GateAuditLaw.stencil,Fintype.sum_unique]
  simp only [RoughWitness.trial]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem cut_fixed (p : Row) : RoughWitness.cutoff p = cutB p := by
  fin_cases p <;> norm_num [RoughWitness.cutoff,cutB,cutD,step]

theorem limit_fixed (p : Row) : RoughWitness.ceiling p = threshold p := by
  fin_cases p <;> norm_num [RoughWitness.ceiling,threshold,cutT]

theorem large_fixed (p : Row) (X : Config) (hx : good X) :
    GateAuditBand.read (GateAuditLaw.above (fixed.head p)) (GateAuditBand.values fixed.grid X) =
      large (cutB p) X := by
  rw [GateAuditRead.suffix_eq _ _ hx]
  erw [fixed.head_eq p]
  change (X:Measure ℝ).real (Set.Ioi (RoughWitness.cutoff p)) = _
  rw [cut_fixed]
  rfl

theorem key_fixed (X : Fin 37 → Config) (hx : ∀ i, good (X i)) :
    GateAuditLaw.shape id (draw fixed.grid X) = keys X := by
  funext i
  change ⌊5000 * GateAuditBand.read univ (GateAuditBand.values fixed.grid (X i))⌋₊ = _
  rw [GateAuditRead.length_eq _ (hx i)]
  rfl

theorem allowed_fixed (X : Fin 37 → Config) (hx : ∀ i, good (X i)) :
    GateAuditLaw.upper fixed id (draw fixed.grid X) ↔ allowed X := by
  unfold GateAuditLaw.upper allowed GateAuditBand.mass
  rw [Finset.image_id]
  change (∀ p : Row, (∑ i, GateAuditBand.read (GateAuditLaw.above (fixed.head p))
    (GateAuditBand.values fixed.grid (X i))) ≤ RoughWitness.ceiling p) ↔ _
  simp only [fun p i => large_fixed p (X i) (hx i),limit_fixed,jointTail]

theorem fixed_parent (X : Fin 37 → Config) (hx : ∀ i, good (X i)) :
    parent fixed X =
      if (∑ i, keys X i) ≤ 1421 ∧ allowed X then trialAt phi theta (keys X) else 0 := by
  simp only [parent,GateAuditLaw.mother,key_fixed X hx,allowed_fixed X hx]
  change (if _ then GateAuditLaw.stencil RoughWitness.trial (keys X) else (0:ℝ)) = _
  rw [stencil_fixed]

#print axioms stencil_fixed
#print axioms cut_fixed
#print axioms limit_fixed
#print axioms large_fixed
#print axioms key_fixed
#print axioms allowed_fixed
#print axioms fixed_parent
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §10.3. Exact use of the half-open
physical grid. The origin belongs to cell zero. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

open GateAuditFrozen (fixed)
open GateAuditRead (good)
open GateAuditFubini (parent)
open Insertion (Config)
abbrev Original := Fin 37 → Config
def piece (x : Codes 37) (y : ℕ) :=
  (sector (vector x)).indicator (fun _ : Original =>
    if size x = y then (trialAt phi theta (vector x))^2 else 0)
def cover (X : Original) := ∑ y ∈ range 1422, ∑ x : Codes 37, piece x y X

theorem raw_bounds (X : Config) : X ∈ boxAt (raw X) := by
  change ((raw X:ℝ)*step ≤ length X) ∧ length X < ((raw X:ℝ)+1)*step
  have hx : 0 ≤ length X := by unfold length; positivity
  obtain ⟨hl,hu⟩ := (Nat.floor_eq_iff (a:=5000 * length X) (by positivity)).mp
    (show ⌊5000 * length X⌋₊ = raw X from rfl)
  unfold step
  constructor <;> linarith

theorem raw_code (X : Original) (hs : (∑ i, keys X i) ≤ 1421) :
    ∃ x : Codes 37, vector x = keys X ∧ size x ≤ 1421 ∧ X ∈ sector (vector x) := by
  have hu (i : Fin 37) : keys X i < 1422 := Nat.lt_succ_of_le
    ((single_le_sum (f:=keys X) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hs)
  exact ⟨fun i => ⟨keys X i,hu i⟩,rfl,hs,fun i _ => raw_bounds (X i)⟩

theorem piece_nonneg (x : Codes 37) (y : ℕ) (X : Original) : 0 ≤ piece x y X := by
  unfold piece Set.indicator
  split_ifs <;> positivity

private theorem slot_le {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (x : α) :
    f x ≤ ∑ a, f a := single_le_sum (f:=f) (fun a _ => hf a) (mem_univ x)

attribute [local irreducible] phi theta trialAt

theorem parent_le_cover (X : Original) (hx : ∀ i, good (X i)) :
    (parent fixed X)^2 ≤ cover X := by
  rw [fixed_parent X hx]
  split
  · rename_i h
    obtain ⟨x,he,hs,hm⟩ := raw_code X h.1
    have ht : (trialAt phi theta (keys X))^2 = piece x (size x) X := by
      rw [piece,Set.indicator_of_mem hm,ite_eq_left rfl,he]
    rw [ht]
    have han (y : ℕ) (x : Codes 37) : piece x y X ≤ ∑ z : Codes 37, piece z y X :=
      slot_le (fun z => piece z y X) (fun z => piece_nonneg z y X) x
    unfold cover
    exact (han (size x) x).trans (single_le_sum (f:=fun y => ∑ z : Codes 37, piece z y X)
      (fun y _ => sum_nonneg fun z _ => piece_nonneg z y X)
      (mem_range.mpr (Nat.lt_succ_of_le hs)))
  rw [zero_pow (by decide : 2 ≠ 0)]
  unfold cover
  exact sum_nonneg fun y _ => sum_nonneg fun z _ => piece_nonneg z y X

#print axioms raw_bounds
#print axioms raw_code
#print axioms piece_nonneg
#print axioms parent_le_cover
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §10.3. Actual physical ordinary
mass bounded by the unprojected D of the frozen integer witness. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail

open GateAuditFrozen (fixed)
open GateAuditFubini (parent)
open GateAuditLimit (physicalI)
def D := ∑ y ∈ range 1422, pricedGram .original phi theta 37 y
attribute [local irreducible] phi theta D trialAt
theorem piece_int (x : Codes 37) (y : ℕ) :
    Integrable (piece x y) (fieldLaw 37) :=
  (integrable_const _).indicator (sector_meas _)

theorem cover_int : Integrable cover (fieldLaw 37) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => piece_int _ _

theorem piece_value (x : Codes 37) (y : ℕ) :
    (∫ X, piece x y X ∂fieldLaw 37) =
      if size x = y then fullMass none x * trialAt phi theta (vector x)^2 else 0 := by
  rw [piece,integral_indicator (sector_meas _),setIntegral_const,smul_eq_mul,mul_ite,mul_zero]
  rfl

theorem cover_sum :
    (∫ X, cover X ∂fieldLaw 37) = ∑ y ∈ range 1422, fullSquare none phi theta y := by
  unfold cover
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun x _ => piece_int x y)]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ (fun x _ => piece_int x y)]
  exact sum_congr rfl fun x _ => piece_value x y

theorem cover_value : (∫ X, cover X ∂fieldLaw 37) / divisor = D := by
  rw [cover_sum,Finset.sum_div,D]
  exact sum_congr rfl fun _ hy =>
    original_mother phi theta (Nat.le_of_lt_succ (mem_range.mp hy))

theorem denominator_upper : physicalI fixed / divisor ≤ D := by
  rw [GateAuditFubini.physicalI_eq,←cover_value]
  apply div_le_div_of_nonneg_right _ divisor_pos.le
  change (∫ X, (parent fixed X)^2 ∂fieldLaw 37) ≤ _
  refine integral_mono_of_nonneg (f:=fun X => (parent fixed X)^2) (g:=cover) ?_ cover_int ?_
  · exact Filter.Eventually.of_forall fun X => sq_nonneg (parent fixed X)
  filter_upwards [GateAuditRead.supported 37] with X hX
  exact parent_le_cover X hX

#print axioms piece_int
#print axioms cover_int
#print axioms piece_value
#print axioms cover_sum
#print axioms cover_value
#print axioms denominator_upper
end
end PrimeGap37.Helmert.SmallGram

end
