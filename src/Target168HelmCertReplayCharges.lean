import Target168HelmCertReplayFrozen
import Target168GateAuditPrice

section


/-! target168_helmcert_smalltail.md §11. Actual grid quantization,
with full 37 coordinates and the physical deletion of one owner. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

variable {k : ℕ}
def keyVec (U : Fin k → Config) : Slots k := fun a => raw (U a)
def levelOf (U : Fin k → Config) := ∑ a, keyVec U a
def stampY (Y : Env) := ⌈100000 * (∑ i, length (Y i))⌉₊
def indexGrade (U : Fin k → Config) (h : levelOf U ≤ 1421) : Codes k :=
  fun i => ⟨keyVec U i,Nat.lt_succ_of_le
    ((single_le_sum (f:=keyVec U) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h)⟩

theorem raw_iff (X : Config) (j : ℕ) : X ∈ boxAt j ↔ raw X = j := by
  have hx : 0 ≤ length X := by unfold length; positivity
  change ((j:ℝ)*step ≤ length X ∧ length X < ((j:ℝ)+1)*step) ↔ ⌊5000 * length X⌋₊ = j
  rw [Nat.floor_eq_iff (by positivity : 0 ≤ 5000*length X)]
  unfold step
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem sector_iff (U : Fin k → Config) (x : Slots k) : U ∈ sector x ↔ keyVec U = x := by
  constructor
  · intro hu
    exact funext fun a => (raw_iff (U a) (x a)).mp (hu a (Set.mem_univ _))
  exact fun he a _ => (raw_iff (U a) (x a)).mpr (congrFun he a)

theorem label_unique (x z : Codes k) (he : vector x = vector z) : x = z :=
  funext fun a => Fin.ext (congrFun he a)

theorem sector_level {U : Fin k → Config} {x : Codes k} (hu : U ∈ sector (vector x)) :
    levelOf U = size x := by
  rw [levelOf,(sector_iff U _).mp hu]
  rfl

theorem sector_index (U : Fin k → Config) (h : levelOf U ≤ 1421) :
    U ∈ sector (vector (indexGrade U h)) :=
  (sector_iff U _).mpr rfl

theorem leave_insert (i : Fin 37) (Y : Env) (A : Config) : leave i (extension i (Y,A)) = Y := by
  funext a
  simp [extension,leave]

theorem physical_keys (i : Fin 37) (Y : Env) (A : Config) :
    keyVec (extension i (Y,A)) = restoreCell i (keyVec Y) (raw A) := by
  apply funext
  rw [Fin.forall_iff_succAbove i]
  simp [extension,keyVec,restoreCell]

theorem physical_level (i : Fin 37) (Y : Env) (A : Config) :
    levelOf (extension i (Y,A)) = raw A + levelOf Y := by
  rw [levelOf,physical_keys,restore_total,levelOf]

theorem tail_insert (p : Row) (i : Fin 37) (Y : Env) (A : Config) :
    jointTail p (extension i (Y,A)) = large (cutB p) A + jointTail p Y := by
  rw [jointTail_leave p i,leave_insert]
  simp [extension]

theorem physical_recover (i : Fin 37) (U : Original) :
    extension i (leave i U, U i) = U := by
  change i.insertNth (U i) (i.removeNth U) = U
  exact Fin.insertNth_self_removeNth i U

#print axioms raw_iff
#print axioms sector_iff
#print axioms label_unique
#print axioms sector_level
#print axioms sector_index
#print axioms leave_insert
#print axioms physical_keys
#print axioms physical_level
#print axioms tail_insert
#print axioms physical_recover
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.md §2. The same single-mark cap, before
and after the four actual upper cuts, and the true base erasure. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

open GateAuditFrozen (fixed)
open GateAuditRead (good)
def baseF (X : Original) :=
  if levelOf X ≤ 1421 then trialAt phi theta (keyVec X) else 0
def baseErased (i : Fin 37) (Y : Env) := ∫ A, baseF (extension i (Y,A)) ∂law cap
def oneCell (i : Fin 37) (Y : Env) (j : ℕ) :=
  (boxAt j).indicator (fun _ : Config => trialAt phi theta (restoreCell i (keyVec Y) j))
attribute [local irreducible] phi theta trialAt

theorem parent_base (X : Original) (hx : ∀ i, good (X i)) :
    parent fixed X = if allowed X then baseF X else 0 := by
  rw [fixed_parent X hx,baseF]
  change (if levelOf X ≤ 1421 ∧ allowed X then trialAt phi theta (keyVec X) else 0) = _
  by_cases ht : levelOf X ≤ 1421 <;> by_cases ha : allowed X <;> simp [ht,ha]

theorem parent_base_ae :
    ∀ᵐ X ∂fieldLaw 37, parent fixed X = if allowed X then baseF X else 0 :=
  (GateAuditRead.supported 37).mono fun X hx => parent_base X hx

theorem extension_value (i : Fin 37) (Y : Env) (A : Config) :
    baseF (extension i (Y,A)) =
      if raw A + levelOf Y ≤ 1421 then
        trialAt phi theta (restoreCell i (keyVec Y) (raw A)) else 0 := by
  rw [baseF,physical_level,physical_keys]

theorem original_out (i : Fin 37) (Y : Env) (h : 1421 < levelOf Y) (A : Config) :
    baseF (extension i (Y,A)) = 0 := by
  rw [extension_value,ite_eq_right (by omega)]

theorem erased_out (i : Fin 37) (Y : Env) (h : 1421 < levelOf Y) :
    baseErased i Y = 0 := by
  simp only [baseErased,original_out i Y h,integral_zero]

theorem extension_cells (i : Fin 37) (Y : Env) (h : levelOf Y ≤ 1421) (A : Config) :
    baseF (extension i (Y,A)) = ∑ j ∈ range (1421-levelOf Y+1), oneCell i Y j A := by
  rw [extension_value]
  by_cases hA : raw A + levelOf Y ≤ 1421
  · have hm : raw A ∈ range (1421-levelOf Y+1) := mem_range.mpr (by omega)
    rw [ite_eq_left hA,sum_eq_single_of_mem (raw A) hm]
    · rw [oneCell,Set.indicator_of_mem (raw_bounds A)]
    intro j _ hne
    rw [oneCell,Set.indicator_of_notMem (mt (raw_iff A j).mp (Ne.symm hne))]
  rw [ite_eq_right hA]
  symm
  apply sum_eq_zero
  intro j hj
  have hne : raw A ≠ j := by have ht := mem_range.mp hj; omega
  rw [oneCell,Set.indicator_of_notMem (mt (raw_iff A j).mp hne)]

#print axioms parent_base
#print axioms parent_base_ae
#print axioms extension_value
#print axioms original_out
#print axioms erased_out
#print axioms extension_cells
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §11. One-dimensional integration
over the original configuration space gives the physical h m_j coefficient. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

attribute [local irreducible] phi theta trialAt realFibre

theorem oneCell_int (i : Fin 37) (Y : Env) (j : ℕ) :
    Integrable (oneCell i Y j) (law cap) :=
  (integrable_const _).indicator (boxAt_meas j)

theorem oneCell_value (i : Fin 37) (Y : Env) (j : ℕ) :
    (∫ A, oneCell i Y j A ∂law cap) =
      (law cap).real (boxAt j) * trialAt phi theta (restoreCell i (keyVec Y) j) := by
  rw [oneCell,integral_indicator (boxAt_meas _),setIntegral_const,smul_eq_mul]

theorem original_int (i : Fin 37) (Y : Env) :
    Integrable (fun A => baseF (extension i (Y,A))) (law cap) := by
  by_cases h : levelOf Y ≤ 1421
  · simp only [extension_cells i Y h]
    exact integrable_finsetSum _ fun j _ => oneCell_int i Y j
  simp only [original_out i Y (lt_of_not_ge h)]
  exact integrable_const _

theorem raw_erasure (i : Fin 37) (Y : Env) (h : levelOf Y ≤ 1421) :
    baseErased i Y = realFibre phi theta i (keyVec Y) := by
  unfold baseErased
  simp only [extension_cells i Y h]
  rw [integral_finsetSum _ (fun j _ => oneCell_int i Y j)]
  unfold realFibre
  exact sum_congr rfl fun j _ => oneCell_value i Y j

theorem raw_erasure_all (i : Fin 37) (Y : Env) :
    baseErased i Y = if levelOf Y ≤ 1421 then realFibre phi theta i (keyVec Y) else 0 := by
  split
  · exact raw_erasure i Y ‹_›
  exact erased_out i Y (lt_of_not_ge ‹_›)

theorem fibre_on (i : Fin 37) {Y : Env} {x : Codes 36} (hx : size x ≤ 1421)
    (hY : Y ∈ sector (vector x)) :
    baseErased i Y = realFibre phi theta i (vector x) := by
  rw [raw_erasure i Y ((sector_level hY).trans_le hx),(sector_iff _ _).mp hY]

theorem fibre_scaled (i : Fin 37) {Y : Env} {x : Codes 36} (hx : size x ≤ 1421)
    (hY : Y ∈ sector (vector x)) :
    baseErased i Y = step * trialAt phi (erasedRows phi theta) (vector x) := by
  rw [fibre_on i hx hY,real_fibre]

#print axioms oneCell_int
#print axioms oneCell_value
#print axioms original_int
#print axioms raw_erasure
#print axioms raw_erasure_all
#print axioms fibre_on
#print axioms fibre_scaled
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.md §2. Only the two measured amplitudes
used for I and J, on the same field laws and full supported sectors. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

inductive Zone where
  | mother
  | kept (i : Fin 37)
def axesCount : Zone → ℕ
  | .mother => 37
  | .kept _ => 36
def intensity : (s : Zone) → Slots (axesCount s) → ℝ
  | .mother => trialAt phi theta
  | .kept i => realFibre phi theta i
def atZone (s : Zone) (U : Fin (axesCount s) → Config) :=
  if levelOf U ≤ 1421 then intensity s (keyVec U) else 0
def exceeded {k : ℕ} (p : Row) : Set (Fin k → Config) := {U | threshold p < jointTail p U}
def rawCharge (p : Row) (s : Zone) :=
  ∫ U in exceeded p, atZone s U ^ 2 ∂fieldLaw (axesCount s)
def oneSquare (p : Row) (s : Zone) (y : ℕ) (x : Codes (axesCount s)) :=
  (overCut p (vector x)).indicator
    (fun _ => if size x = y then intensity s (vector x) ^ 2 else 0)
def oneBox (p : Row) (s : Zone) (y : ℕ) :=
  ∑ x : Codes (axesCount s), if size x = y then
    (fieldLaw _).real (overCut p (vector x)) * intensity s (vector x)^2 else 0
attribute [local irreducible] phi theta trialAt realFibre intensity

theorem exceeded_meas (p : Row) (k : ℕ) :
    MeasurableSet (exceeded p (k:=k)) :=
  measurableSet_lt measurable_const (jointTail_meas p)
theorem zone_mother (U : Original) : atZone .mother U = baseF U := by
  erw [atZone,intensity,baseF]
  rfl
theorem zone_kept (i : Fin 37) (Y : Env) : atZone (.kept i) Y = baseErased i Y := by
  erw [atZone,intensity,raw_erasure_all]
  rfl
theorem zone_I (p : Row) :
    rawCharge p .mother = ∫ X in exceeded p, baseF X ^ 2 ∂fieldLaw 37 := by
  rw [rawCharge]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X =>
    congrArg (fun z : ℝ => z^2) (zone_mother X))

theorem zone_J (p : Row) (i : Fin 37) :
    rawCharge p (.kept i) = ∫ Y in exceeded p, baseErased i Y ^ 2 ∂fieldLaw 36 := by
  rw [rawCharge]
  exact integral_congr_ae (Filter.Eventually.of_forall fun Y =>
    congrArg (fun z : ℝ => z^2) (zone_kept i Y))

theorem oneSquare_int (p : Row) (s : Zone) (y : ℕ) (x : Codes (axesCount s)) :
    Integrable (oneSquare p s y x) (fieldLaw (axesCount s)) :=
  (integrable_const _).indicator (over_meas _ _)

theorem oneSquare_value (p : Row) (s : Zone) (y : ℕ) :
    (∫ U, ∑ x, oneSquare p s y x U ∂fieldLaw (axesCount s)) = oneBox p s y := by
  rw [integral_finsetSum _ (fun x _ => oneSquare_int p s y x)]
  refine sum_congr rfl fun x _ => ?_
  rw [oneSquare,integral_indicator (over_meas _ _),setIntegral_const,smul_eq_mul,mul_ite,mul_zero]

#print axioms exceeded_meas
#print axioms zone_mother
#print axioms zone_kept
#print axioms zone_I
#print axioms zone_J
#print axioms oneSquare_int
#print axioms oneSquare_value
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §11. Partitioning the actual I
and J integrands by total index. No exceptional endpoint is lost. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

attribute [local irreducible] intensity oneSquare

theorem one_live (p : Row) (s : Zone) (y : ℕ)
    (x : Codes (axesCount s)) (U : Fin (axesCount s) → Config)
    (hx : oneSquare p s y x U ≠ 0) :
    keyVec U = vector x ∧ levelOf U = y ∧ threshold p < jointTail p U := by
  by_cases hu : U ∈ overCut p (vector x)
  · have hy : size x = y := by
      by_contra hne
      exact hx (by rw [oneSquare,Set.indicator_of_mem hu,ite_eq_right hne])
    exact ⟨(sector_iff _ _).mp hu.1,(sector_level hu.1).trans hy,hu.2⟩
  exact False.elim (hx (by rw [oneSquare,Set.indicator_of_notMem hu]))

theorem one_y (p : Row) (s : Zone) (y : ℕ) (hy : y ≤ 1421)
    (U : Fin (axesCount s) → Config) :
    (∑ x, oneSquare p s y x U) = if levelOf U = y ∧ threshold p < jointTail p U
      then (intensity s (keyVec U))^2 else 0 := by
  split
  · rename_i h
    let x := indexGrade U (h.1.trans_le hy)
    have hx : U ∈ overCut p (vector x) := ⟨sector_index _ _,h.2⟩
    have hv : size x = y := h.1
    rw [sum_eq_single_of_mem x (mem_univ x)]
    · rw [oneSquare,Set.indicator_of_mem hx,ite_eq_left hv]
      rfl
    intro z _ hn
    by_contra hz
    exact hn (label_unique z x (one_live p s y z U hz).1.symm)
  rename_i h
  exact sum_eq_zero fun x _ => by
    by_contra hx
    exact h (one_live p s y x U hx).2

theorem zone_sum (p : Row) (s : Zone) (U : Fin (axesCount s) → Config) :
    (exceeded p).indicator (fun V => atZone s V ^ 2) U =
      ∑ y ∈ range 1422, ∑ x, oneSquare p s y x U := by
  by_cases h : levelOf U ≤ 1421
  · rw [sum_eq_single_of_mem (levelOf U) (mem_range.mpr (Nat.lt_succ_of_le h)),one_y p s _ h]
    · simp only [Set.indicator,exceeded,Set.mem_ofPred_eq,atZone,h,ite_true,true_and]
    intro y hy hn
    rw [one_y p s y (Nat.le_of_lt_succ (mem_range.mp hy)),ite_eq_right
      (fun hc => hn hc.1.symm)]
  have h0 : atZone s U = 0 := ite_eq_right h
  simp only [Set.indicator,h0,zero_pow (by decide : 2 ≠ 0),ite_self]
  symm
  refine sum_eq_zero fun y hy => ?_
  have hy' := Nat.le_of_lt_succ (mem_range.mp hy)
  rw [one_y p s y hy',ite_eq_right (fun hc => h (hc.1.trans_le hy'))]

theorem rawCharge_sum (p : Row) (s : Zone) :
    rawCharge p s = ∑ y ∈ range 1422, oneBox p s y := by
  rw [rawCharge,←integral_indicator (exceeded_meas p (axesCount s))]
  simp_rw [zone_sum]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _
      fun x _ => oneSquare_int p s y x)]
  exact sum_congr rfl fun y _ => oneSquare_value p s y

#print axioms one_live
#print axioms one_y
#print axioms zone_sum
#print axioms rawCharge_sum
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.md §2. Integral I_b and the complete
37-position J_b paid by the program's integer-index Gram prices. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

def physicalIcut (p : Row) :=
  (∫ X in exceeded p, baseF X ^ 2 ∂fieldLaw 37) / divisor
def physicalJcut (p : Row) :=
  (∑ i : Fin 37, ∫ Y in exceeded p, baseErased i Y ^ 2 ∂fieldLaw 36) / divisor
def tableI (p : Row) := ∑ y ∈ range 1422, pricedGram (.marked p) phi theta 37 y
def tableJ (p : Row) := ∑ y ∈ range 1422, jointUnit (.marked p) phi theta y
attribute [local irreducible] phi theta trialAt realFibre

theorem oneBox_mother (p : Row) (y : ℕ) :
    oneBox p .mother y = fullSquare (some p) phi theta y := rfl

theorem oneBox_kept (p : Row) (y : ℕ) :
    (∑ i : Fin 37, oneBox p (.kept i) y) = jointSquare (.marked p) phi theta y := rfl

theorem Icut_exact (p : Row) :
    physicalIcut p = ∑ y ∈ range 1422, fullSquare (some p) phi theta y / divisor := by
  rw [physicalIcut,←zone_I p,rawCharge_sum,Finset.sum_div]
  exact sum_congr rfl fun y _ => congrArg (· / divisor) (oneBox_mother p y)

theorem Jcut_exact (p : Row) :
    physicalJcut p = ∑ y ∈ range 1422, jointSquare (.marked p) phi theta y / divisor := by
  have he (i : Fin 37) : (∫ Y in exceeded p, baseErased i Y ^ 2 ∂fieldLaw 36) =
      ∑ y ∈ range 1422, oneBox p (.kept i) y :=
    (zone_J p i).symm.trans (rawCharge_sum p _)
  unfold physicalJcut
  simp_rw [he]
  rw [sum_comm,Finset.sum_div]
  exact sum_congr rfl fun y _ => congrArg (· / divisor) (oneBox_kept p y)

theorem Icut_paid (p : Row) : physicalIcut p ≤ tableI p := by
  rw [Icut_exact]
  exact sum_le_sum fun _ hy => paid_I p phi theta (Nat.le_of_lt_succ (mem_range.mp hy))

theorem Jcut_paid (p : Row) : physicalJcut p ≤ tableJ p := by
  rw [Jcut_exact]
  exact sum_le_sum fun _ hy => paid_JK (.marked p) phi theta (Nat.le_of_lt_succ (mem_range.mp hy))

#print axioms oneBox_mother
#print axioms oneBox_kept
#print axioms Icut_exact
#print axioms Jcut_exact
#print axioms Icut_paid
#print axioms Jcut_paid
end
end PrimeGap37.Helmert.SmallGram

end

section




/-! target168_rough_base.md §3. True physical signed price on the
36 retained axes. Use its proved monotonicity only through layer 29140. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

open RoughPrice (physical)
def costY (Y : Env) := physical (stampY Y)
def squareCost (Y : Env) := max 1 ((max 0 (-costY Y))^2)
def upperCost (y : ℕ) := max 1 ((max 0 (-physical (20*(y+36))))^2)
attribute [local irreducible] phi theta trialAt realFibre physical

theorem stamp_upper {x : Codes 36} {Y : Env} (hY : Y ∈ sector (vector x)) :
    stampY Y ≤ 20 * (size x + 36) := by
  have hh (i : Fin 36) : length (Y i) ≤ ((vector x i : ℝ)+1)*step :=
    (show length (Y i) < ((vector x i : ℝ)+1)*step from
      (hY i (Set.mem_univ _)).2).le
  have he := sum_le_sum (s:=univ) fun i _ => hh i
  rw [←sum_mul,sum_add_distrib,←Nat.cast_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  change ∑ i, length (Y i) ≤ ((size x:ℝ)+(36:ℕ))*step at he
  rw [stampY,Nat.ceil_le]
  unfold step at he
  push_cast at he ⊢
  linarith only [he]

theorem cost_lower {x : Codes 36} {Y : Env} (hx : size x ≤ 1421)
    (hY : Y ∈ sector (vector x)) :
    physical (20*(size x+36)) ≤ costY Y :=
  RoughPrice.physical_dec (stamp_upper hY) (by omega)

theorem upperCost_nonneg (y : ℕ) : 0 ≤ upperCost y :=
  zero_le_one.trans (le_max_left _ _)

theorem squareCost_nonneg (Y : Env) : 0 ≤ squareCost Y :=
  zero_le_one.trans (le_max_left _ _)

theorem squareCost_upper {x : Codes 36} {Y : Env} (hx : size x ≤ 1421)
    (hY : Y ∈ sector (vector x)) :
    squareCost Y ≤ upperCost (size x) := by
  have he := max_le_max (le_refl (0:ℝ)) (neg_le_neg (cost_lower hx hY))
  exact max_le_max le_rfl (pow_le_pow_left₀ (le_max_left _ _) he 2)

theorem signed_erase_cell (i : Fin 37) (x : Codes 36) (hx : size x ≤ 1421) :
    (∫ Y in sector (vector x), costY Y * baseErased i Y ^ 2 ∂fieldLaw 36) =
      (∫ Y in sector (vector x), costY Y ∂fieldLaw 36) * realFibre phi theta i (vector x)^2 := by
  rw [←integral_mul_const]
  refine setIntegral_congr_fun (sector_meas _) fun Y hY => ?_
  rw [fibre_on i hx hY]

#print axioms stamp_upper
#print axioms cost_lower
#print axioms upperCost_nonneg
#print axioms squareCost_nonneg
#print axioms squareCost_upper
#print axioms signed_erase_cell
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.md §2. The positive K measure uses a live
erased label and the full original 37-position support. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

def live (p : Row) (i : Fin 37) : Set Original :=
  {X | levelOf X ≤ 1421 ∧ 0 < large (cutB p) (X i) ∧ threshold p < jointTail p X}
def spend (p : Row) (i : Fin 37) :=
  (live p i).indicator (fun X => squareCost (leave i X) * baseErased i (leave i X)^2)
def quota (i : Fin 37) (y : ℕ) (x : Codes 36) : ℝ :=
  if size x = y then upperCost y * realFibre phi theta i (vector x)^2 else 0
def strip (p : Row) (i : Fin 37) (y : ℕ) (x : Codes 36) (j : ℕ) :=
  (erasedOver p (restoreCell i (vector x) j) i).indicator (fun _ => quota i y x)
def shelfPay (p : Row) (i : Fin 37) (X : Original) :=
  ∑ y ∈ range 1422, ∑ x : Codes 36, ∑ j ∈ range (1421-y+1), strip p i y x j X
attribute [local irreducible] phi theta trialAt realFibre upperCost squareCost

theorem quota_nonneg (i : Fin 37) (y : ℕ) (x : Codes 36) : 0 ≤ quota i y x := by
  unfold quota
  split
  · exact mul_nonneg (upperCost_nonneg _) (sq_nonneg _)
  exact le_rfl

theorem strip_nonneg (p : Row) (i : Fin 37) (y : ℕ) (x : Codes 36) (j : ℕ) (X : Original) :
    0 ≤ strip p i y x j X := by
  unfold strip Set.indicator
  split
  · exact quota_nonneg _ _ _
  exact le_rfl

theorem spend_nonneg (p : Row) (i : Fin 37) (X : Original) :
    0 ≤ spend p i X := by
  unfold spend Set.indicator
  split
  · exact mul_nonneg (squareCost_nonneg _) (sq_nonneg _)
  exact le_rfl

theorem strip_dominates (p : Row) (i : Fin 37) (X : Original) (hl : X ∈ live p i) :
    ∃ x : Codes 36, size x ≤ 1421 ∧ raw (X i) ≤ 1421-size x ∧
      spend p i X ≤ strip p i (size x) x (raw (X i)) X := by
  have hlevel : raw (X i) + levelOf (leave i X) ≤ 1421 := by
    rw [←physical_level i (leave i X),physical_recover]
    exact hl.1
  have hk : levelOf (leave i X) ≤ 1421 := (Nat.le_add_left _ _).trans hlevel
  let x := indexGrade (leave i X) hk
  have hx : size x ≤ 1421 := hk
  have hA : raw (X i) ≤ 1421-size x := Nat.le_sub_of_add_le hlevel
  have hY : leave i X ∈ sector (vector x) := sector_index _ _
  have hR : keyVec X = restoreCell i (vector x) (raw (X i)) := by
    have he := physical_keys i (leave i X) (X i)
    rw [physical_recover] at he
    exact he
  have he : X ∈ erasedOver p (restoreCell i (vector x) (raw (X i))) i :=
    ⟨(sector_iff _ _).mpr hR,hl.2⟩
  refine ⟨x,hx,hA,?_⟩
  rw [spend,Set.indicator_of_mem hl,strip,Set.indicator_of_mem he,quota,ite_eq_left rfl,
    fibre_on i hx hY]
  exact mul_le_mul_of_nonneg_right (squareCost_upper hx hY) (sq_nonneg _)

#print axioms quota_nonneg
#print axioms strip_nonneg
#print axioms spend_nonneg
#print axioms strip_dominates
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §11. Positive integral domination
with the charge at the actual retained-cell endpoint. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

attribute [local irreducible] spend strip quota
variable (p : Row) (i : Fin 37)

private theorem code_lower {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (x : α) :
    f x ≤ ∑ a, f a := single_le_sum (f:=f) (fun a _ => hf a) (mem_univ x)

theorem strip_sum_nonneg (X : Original) (y : ℕ) (x : Codes 36) :
    0 ≤ ∑ j ∈ range (1421-y+1), strip p i y x j X :=
  sum_nonneg fun j _ => strip_nonneg p i y x j X

theorem strip_x_nonneg (X : Original) (y : ℕ) :
    0 ≤ ∑ x : Codes 36, ∑ j ∈ range (1421-y+1), strip p i y x j X :=
  sum_nonneg fun x _ => strip_sum_nonneg p i X y x

theorem strip_le (X : Original) (y : ℕ) (hy : y ≤ 1421) (x : Codes 36) (j : ℕ)
    (hj : j ≤ 1421-y) :
    strip p i y x j X ≤ shelfPay p i X := by
  refine le_trans (single_le_sum (f:=fun v => strip p i y x v X)
    (fun v _ => strip_nonneg p i y x v X) (mem_range.mpr (Nat.lt_succ_of_le hj))) ?_
  refine le_trans (code_lower (fun z => ∑ v ∈ range (1421-y+1), strip p i y z v X)
    (strip_sum_nonneg p i X y) x) ?_
  exact single_le_sum (f:=fun a => ∑ z : Codes 36, ∑ v ∈ range (1421-a+1), strip p i a z v X)
    (fun a _ => strip_x_nonneg p i X a) (mem_range.mpr (Nat.lt_succ_of_le hy))

theorem spend_le (X : Original) : spend p i X ≤ shelfPay p i X := by
  by_cases h : X ∈ live p i
  · obtain ⟨x,hx,hj,he⟩ := strip_dominates p i X h
    exact he.trans (strip_le p i X _ hx x _ hj)
  rw [spend,Set.indicator_of_notMem h,shelfPay]
  exact sum_nonneg fun y _ => strip_x_nonneg p i X y

theorem strip_int (y : ℕ) (x : Codes 36) (j : ℕ) : Integrable (strip p i y x j) (fieldLaw 37) := by
  unfold strip
  exact (integrable_const _).indicator (erased_over_meas _ _ _)

theorem shelfPay_int : Integrable (shelfPay p i) (fieldLaw 37) :=
  integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun x _ =>
    integrable_finsetSum _ fun j _ => strip_int p i y x j

theorem spend_int_bound :
    (∫ X, spend p i X ∂fieldLaw 37) ≤ ∫ X, shelfPay p i X ∂fieldLaw 37 :=
  integral_mono_of_nonneg (Filter.Eventually.of_forall (spend_nonneg p i)) (shelfPay_int p i)
    (Filter.Eventually.of_forall (spend_le p i))

#print axioms strip_sum_nonneg
#print axioms strip_x_nonneg
#print axioms strip_le
#print axioms spend_le
#print axioms strip_int
#print axioms shelfPay_int
#print axioms spend_int_bound
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.py useV. Identifying the positive
erasure price after normalisation with the table charged to K. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

def stripCash (p : Row) (i : Fin 37) (y : ℕ) (x : Codes 36) :=
  if size x = y then retainedMass (.inserted p) i x * realFibre phi theta i (vector x)^2 else 0
def physicalKcut (p : Row) :=
  (∑ i : Fin 37, ∫ X, spend p i X ∂fieldLaw 37) / divisor
def tableK (p : Row) :=
  ∑ y ∈ range 1422, upperCost y * jointUnit (.inserted p) phi theta y
attribute [local irreducible] phi theta trialAt realFibre upperCost
variable (p : Row) (i : Fin 37)

theorem strip_value (y : ℕ) (x : Codes 36) (j : ℕ) :
    (∫ X, strip p i y x j X ∂fieldLaw 37) =
      (fieldLaw 37).real (erasedOver p (restoreCell i (vector x) j) i) * quota i y x := by
  rw [strip,integral_indicator (erased_over_meas _ _ _),setIntegral_const,smul_eq_mul]

theorem strip_sum (y : ℕ) (x : Codes 36) :
    (∫ X, ∑ j ∈ range (1421-y+1), strip p i y x j X ∂fieldLaw 37) =
      upperCost y * stripCash p i y x := by
  rw [integral_finsetSum _ (fun j _ => strip_int p i y x j)]
  simp_rw [strip_value p i y x]
  rw [←sum_mul,quota,stripCash]
  by_cases h : size x = y
  · subst y
    rw [ite_eq_left rfl,ite_eq_left rfl,mul_left_comm]
    rfl
  rw [ite_eq_right h,ite_eq_right h,mul_zero,mul_zero]

theorem strip_grid (y : ℕ) :
    (∫ X, ∑ x : Codes 36, ∑ j ∈ range (1421-y+1), strip p i y x j X ∂fieldLaw 37) =
      upperCost y * ∑ x, stripCash p i y x := by
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _
    fun j _ => strip_int p i y x j),mul_sum]
  exact sum_congr rfl fun x _ => strip_sum _ _ _ _

theorem shelfPay_value :
    (∫ X, shelfPay p i X ∂fieldLaw 37) =
      ∑ y ∈ range 1422, upperCost y * ∑ x, stripCash p i y x := by
  unfold shelfPay
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun x _ =>
    integrable_finsetSum _ fun j _ => strip_int p i y x j)]
  exact sum_congr rfl fun y _ => strip_grid _ _ _

theorem chargedK :
    (∑ a, ∫ X, shelfPay p a X ∂fieldLaw 37) / divisor =
    ∑ y ∈ range 1422, upperCost y * (jointSquare (.inserted p) phi theta y / divisor) := by
  simp_rw [shelfPay_value]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [←mul_sum,mul_div_assoc]
  rfl

theorem Kcut_paid : physicalKcut p ≤ tableK p := by
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum (s:=univ)
    fun a _ => spend_int_bound p a) divisor_pos.le) ?_
  rw [chargedK]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
    (paid_JK (.inserted p) phi theta (Nat.le_of_lt_succ (mem_range.mp hy))) (upperCost_nonneg y)

#print axioms strip_value
#print axioms strip_sum
#print axioms strip_grid
#print axioms shelfPay_value
#print axioms chargedK
#print axioms Kcut_paid
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §11.1. Signed price on each real
retained cell. The whole squared erasure factors out, including the h². -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

open RoughPrice (physical)
def signedPiece (i : Fin 37) (y : ℕ) (x : Codes 36) :=
  (sector (vector x)).indicator (fun Y =>
    if size x = y then costY Y * realFibre phi theta i (vector x)^2 else 0)
def unitIntegral (x : Codes 36) := ∫ Y in sector (vector x), costY Y ∂fieldLaw 36
def signedSite (i : Fin 37) (y : ℕ) (x : Codes 36) :=
  if size x = y then unitIntegral x * realFibre phi theta i (vector x)^2 else 0
def byIndex (y : ℕ) := (∑ i, ∑ x, signedSite i y x) / divisor
def signedBase :=
  (∑ i : Fin 37, ∫ Y, costY Y * baseErased i Y ^ 2 ∂fieldLaw 36) / divisor
attribute [local irreducible] phi theta trialAt realFibre physical

theorem stamp_meas : Measurable stampY :=
  (measurable_const.mul (Finset.measurable_fun_sum _
    fun i _ => length_meas.comp (measurable_pi_apply i))).nat_ceil

theorem costY_meas : Measurable costY :=
  (measurable_of_countable physical).comp stamp_meas

theorem cell_price_int (x : Codes 36) (hx : size x ≤ 1421) :
    IntegrableOn costY (sector (vector x)) (fieldLaw 36) := by
  refine Integrable.of_bound costY_meas.aestronglyMeasurable (1+|physical 29140|) ?_
  filter_upwards [ae_restrict_mem (sector_meas _)] with Y hY
  have hu : costY Y ≤ 1 := RoughPrice.physical_cap _
  have hl : physical 29140 ≤ costY Y :=
    (RoughPrice.physical_dec (i:=20*(size x+36)) (j:=29140) (by omega) le_rfl).trans
      (cost_lower hx hY)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hu,hl,abs_nonneg (physical 29140),neg_le_abs (physical 29140)]

theorem signedPiece_int (i : Fin 37) {y : ℕ} (hy : y ≤ 1421) (x : Codes 36) :
    Integrable (signedPiece i y x) (fieldLaw 36) := by
  rw [signedPiece,integrable_indicator_iff (sector_meas _)]
  by_cases h : size x = y
  · simp only [ite_eq_left h]
    exact (cell_price_int x (h.trans_le hy)).mul_const _
  simp only [ite_eq_right h]
  exact integrable_const _

theorem signedPiece_value (i : Fin 37) (y : ℕ) (x : Codes 36) :
    (∫ Y, signedPiece i y x Y ∂fieldLaw 36) = signedSite i y x := by
  rw [signedPiece,integral_indicator (sector_meas _),signedSite]
  by_cases h : size x = y
  · simp only [ite_eq_left h,integral_mul_const,unitIntegral]
  simp only [ite_eq_right h,integral_zero]

#print axioms stamp_meas
#print axioms costY_meas
#print axioms cell_price_int
#print axioms signedPiece_int
#print axioms signedPiece_value
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §11.1. Exact disjoint partition
of the signed erasure price. The partition retains negative values. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

attribute [local irreducible] phi theta trialAt realFibre signedPiece
variable (i : Fin 37)

theorem signed_live (y : ℕ) (x : Codes 36) (Y : Env) (h : signedPiece i y x Y ≠ 0) :
    keyVec Y = vector x ∧ levelOf Y = y := by
  by_cases hu : Y ∈ sector (vector x)
  · have hy : size x = y := by
      by_contra hne
      exact h (by rw [signedPiece,Set.indicator_of_mem hu,ite_eq_right hne])
    exact ⟨(sector_iff _ _).mp hu,(sector_level hu).trans hy⟩
  exact False.elim (h (by rw [signedPiece,Set.indicator_of_notMem hu]))

theorem signed_y (y : ℕ) (hy : y ≤ 1421) (Y : Env) :
    (∑ x, signedPiece i y x Y) =
    if levelOf Y = y then costY Y * baseErased i Y ^ 2 else 0 := by
  split
  · rename_i h
    let x := indexGrade Y (h.trans_le hy)
    have hx : Y ∈ sector (vector x) := sector_index _ _
    have hv : size x = y := h
    rw [sum_eq_single_of_mem x (mem_univ x)]
    · rw [signedPiece,Set.indicator_of_mem hx,ite_eq_left hv,fibre_on i (hv.trans_le hy) hx]
    intro z _ hn
    by_contra hz
    exact hn (label_unique z x (signed_live i y z Y hz).1.symm)
  rename_i h
  exact sum_eq_zero fun x _ => by
    by_contra hx
    exact h (signed_live i y x Y hx).2

theorem signed_sum (Y : Env) :
    costY Y * baseErased i Y ^2 = ∑ y ∈ range 1422, ∑ x, signedPiece i y x Y := by
  by_cases h : levelOf Y ≤ 1421
  · rw [sum_eq_single_of_mem (levelOf Y) (mem_range.mpr (Nat.lt_succ_of_le h)),
      signed_y i _ h,ite_eq_left rfl]
    intro y hy hn
    rw [signed_y i _ (Nat.le_of_lt_succ (mem_range.mp hy)),ite_eq_right (Ne.symm hn)]
  rw [erased_out i Y (lt_of_not_ge h),zero_pow (by decide : 2 ≠ 0),mul_zero]
  symm
  refine sum_eq_zero fun y hy => ?_
  have hy' := Nat.le_of_lt_succ (mem_range.mp hy)
  rw [signed_y i _ hy',ite_eq_right (fun he => h (he.trans_le hy'))]

theorem erase_signed_integrable :
    Integrable (fun Y => costY Y * baseErased i Y ^2) (fieldLaw 36) := by
  simp_rw [signed_sum i]
  exact integrable_finsetSum _ fun _ hy => integrable_finsetSum _
    fun x _ => signedPiece_int i (Nat.le_of_lt_succ (mem_range.mp hy)) x

theorem erase_signed_integral :
    (∫ Y, costY Y * baseErased i Y ^2 ∂fieldLaw 36) =
    ∑ y ∈ range 1422, ∑ x, signedSite i y x := by
  simp_rw [signed_sum i]
  rw [integral_finsetSum _ (fun _ hy => integrable_finsetSum _
    fun x _ => signedPiece_int i (Nat.le_of_lt_succ (mem_range.mp hy)) x)]
  refine sum_congr rfl fun y hy => ?_
  rw [integral_finsetSum _ (fun x _ => signedPiece_int i (Nat.le_of_lt_succ (mem_range.mp hy)) x)]
  exact sum_congr rfl fun x _ => signedPiece_value i y x

theorem signedBase_sum : signedBase = ∑ y ∈ range 1422, byIndex y := by
  unfold signedBase byIndex
  simp_rw [erase_signed_integral]
  rw [sum_comm,Finset.sum_div]

#print axioms signed_live
#print axioms signed_y
#print axioms signed_sum
#print axioms erase_signed_integrable
#print axioms erase_signed_integral
#print axioms signedBase_sum
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_base.md §3. Interface for the separate residual
price integral in each occupied layer. No sign hypothesis on the level. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

attribute [local irreducible] phi theta trialAt realFibre

theorem price_floor {t : ℝ} {y : ℕ} (hy : y ≤ 1421)
    (he : ∀ x : Codes 36, size x = y →
      t * (fieldLaw 36).real (sector (vector x)) ≤ unitIntegral x) :
    t * jointUnit .original phi theta y ≤ byIndex y := by
  rw [←original_retained _ _ hy,←mul_div_assoc,byIndex]
  apply div_le_div_of_nonneg_right _ divisor_pos.le
  rw [jointSquare,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [signedSite]
  by_cases h : size x = y
  · rw [ite_eq_left h,ite_eq_left h,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (he x h) (sq_nonneg _)
  rw [ite_eq_right h,ite_eq_right h,mul_zero]

theorem unit_signed {i : Fin 37} {x : Codes 36} (hx : size x ≤ 1421) :
    (∫ Y in sector (vector x), costY Y * baseErased i Y ^ 2 ∂fieldLaw 36) =
      unitIntegral x * (step * trialAt phi (erasedRows phi theta) (vector x))^2 := by
  rw [signed_erase_cell i x hx,unitIntegral,real_fibre]

theorem jointUnit_nonneg {y : ℕ} (hy : y ≤ 1421) :
    0 ≤ jointUnit .original phi theta y := by
  rw [←original_retained _ _ hy]
  refine div_nonneg ?_ divisor_pos.le
  unfold jointSquare
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro x _
  split
  · exact mul_nonneg measureReal_nonneg (sq_nonneg _)
  exact le_rfl

#print axioms price_floor
#print axioms unit_signed
#print axioms jointUnit_nonneg
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.md §2. The positive high-tail implication
is proved under the original physical measure, never for arbitrary atoms. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

variable {k : ℕ}
def maxLive (p : Row) := 1421 / cutD p
def activeSet (p : Row) (X : Original) := univ.filter (fun i => X ∈ live p i)

theorem maxLive_eq (p : Row) : maxLive p = (![6,8,15,31] : Row → ℕ) p := by
  fin_cases p <;> decide

theorem positive_index (p : Row) :
    ∀ᵐ A ∂law cap, 0 < large (cutB p) A → cutD p ≤ raw A := by
  have hb := (cut_ok p).1
  filter_upwards [all_levels hb cap] with A ha
  intro h
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ha
  have hp : 1 ≤ k := by
    by_contra! hn
    have he : k = 0 := by omega
    subst k
    rw [large,Measure.real,(zero_iff hb A).mp hk,ENNReal.toReal_zero] at h
    exact lt_irrefl _ h
  have hl := level_length hb hk
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hp
  have hc := (le_mul_of_one_le_left hb.le h1).trans hl
  unfold raw
  apply Nat.le_floor
  unfold cutB step at hc
  linarith only [hc]

theorem positive_all (p : Row) :
    ∀ᵐ X ∂fieldLaw 37, ∀ i, 0 < large (cutB p) (X i) → cutD p ≤ keyVec X i :=
  ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin 37 => law cap) i).ae (positive_index p)

theorem active_bound (p : Row) :
    ∀ᵐ X ∂fieldLaw 37, (activeSet p X).card ≤ maxLive p := by
  filter_upwards [positive_all p] with X hX
  by_cases he : (activeSet p X).Nonempty
  · obtain ⟨a,ha⟩ := he
    have h : levelOf X ≤ 1421 := (show X ∈ live p a from (mem_filter.mp ha).2).1
    have hl := sum_le_sum (s:=activeSet p X) (f:=fun _ => cutD p) (g:=keyVec X)
      (fun i hi => hX i ((mem_filter.mp hi).2).2.1)
    rw [sum_const,smul_eq_mul] at hl
    rw [maxLive,Nat.le_div_iff_mul_le (cut_ok p).2.2.1]
    exact hl.trans ((sum_le_sum_of_subset (subset_univ _)).trans h)
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  exact Nat.zero_le _

#print axioms maxLive_eq
#print axioms positive_index
#print axioms positive_all
#print axioms active_bound
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §11.2. Integrability and incidence
of the actual 37 marked positions. The indicator retains the support. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

def motherDebit (p : Row) (i : Fin 37) :=
  (live p i).indicator (fun X => baseF X ^2)
def totalDebit (p : Row) := ∑ i, ∫ X, motherDebit p i X ∂fieldLaw 37
def indicatorI (p : Row) :=
  (exceeded p).indicator (fun X : Original => baseF X^2)
variable {k : ℕ}

theorem keyVec_meas : Measurable (@keyVec k) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_const.mul (length_meas.comp (measurable_pi_apply i))).nat_floor

theorem levelOf_meas : Measurable (@levelOf k) :=
  Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).comp keyVec_meas

theorem live_meas (p : Row) (i : Fin 37) : MeasurableSet (live p i) :=
  (measurableSet_le levelOf_meas measurable_const).inter
    ((measurableSet_lt measurable_const ((large_meas _).comp (measurable_pi_apply i))).inter
      (exceeded_meas _ _))

theorem indicatorI_int (p : Row) : Integrable (indicatorI p) (fieldLaw 37) := by
  have he : indicatorI p = fun X => ∑ y ∈ range 1422, ∑ x, oneSquare p .mother y x X := by
    funext X
    erw [←zone_sum p .mother X]
    exact congrFun (congrArg (Set.indicator (exceeded p)) (funext fun Y : Original =>
      congrArg (fun z : ℝ => z^2) (zone_mother Y).symm)) X
  rw [he]
  exact integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun x _ => oneSquare_int _ _ y x

theorem motherDebit_int (p : Row) (i : Fin 37) : Integrable (motherDebit p i) (fieldLaw 37) := by
  have he : motherDebit p i = (live p i).indicator (indicatorI p) := by
    funext X
    by_cases h : X ∈ live p i
    · rw [motherDebit,Set.indicator_of_mem h,Set.indicator_of_mem h,indicatorI,
        Set.indicator_of_mem (show X ∈ exceeded p from h.2.2)]
    rw [motherDebit,Set.indicator_of_notMem h,Set.indicator_of_notMem h]
  rw [he]
  exact (indicatorI_int p).indicator (live_meas _ _)

theorem debit_sum (p : Row) (X : Original) :
    (∑ i, motherDebit p i X) = ((activeSet p X).card:ℝ) * indicatorI p X := by
  have h (i : Fin 37) : motherDebit p i X =
      if X ∈ live p i then indicatorI p X else 0 := by
    by_cases he : X ∈ live p i
    · rw [motherDebit,Set.indicator_of_mem he,ite_eq_left he,indicatorI,
        Set.indicator_of_mem (show X ∈ exceeded p from he.2.2)]
    rw [motherDebit,Set.indicator_of_notMem he,ite_eq_right he]
  simp only [h,←sum_filter,sum_const,nsmul_eq_mul,activeSet]

theorem indicatorI_nonneg (p : Row) (X : Original) : 0 ≤ indicatorI p X := by
  unfold indicatorI Set.indicator
  split <;> positivity

theorem totalDebit_le (p : Row) :
    totalDebit p / divisor ≤ maxLive p * physicalIcut p := by
  have he : (fun X => ∑ i, motherDebit p i X) ≤ᵐ[fieldLaw 37]
      fun X => (maxLive p:ℝ) * indicatorI p X := by
    filter_upwards [active_bound p] with X hX
    rw [debit_sum]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (indicatorI_nonneg p X)
  have hi := integral_mono_ae (integrable_finsetSum _ fun i _ => motherDebit_int p i)
    ((indicatorI_int p).const_mul _) he
  rw [integral_finsetSum _ (fun i _ => motherDebit_int p i),integral_const_mul,indicatorI,
    integral_indicator (exceeded_meas p _)] at hi
  rw [physicalIcut,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hi divisor_pos.le

#print axioms keyVec_meas
#print axioms levelOf_meas
#print axioms live_meas
#print axioms indicatorI_int
#print axioms motherDebit_int
#print axioms debit_sum
#print axioms indicatorI_nonneg
#print axioms totalDebit_le
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_rough_tail.md §2. Positive envelope for the complete
signed cross term before restricting to the first failed upper row. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

def cross (p : Row) (i : Fin 37) := (live p i).indicator
  (fun X => |baseF X * (costY (leave i X) * baseErased i (leave i X))|)
def crossValue (p : Row) := (∑ i, ∫ X, cross p i X ∂fieldLaw 37) / divisor

attribute [local irreducible] phi theta realFibre trialAt

theorem erase_meas (i : Fin 37) : Measurable (baseErased i) := by
  have he : baseErased i = fun Y =>
      if levelOf Y ≤ 1421 then realFibre phi theta i (keyVec Y) else 0 :=
    funext (raw_erasure_all i)
  rw [he]
  exact Measurable.ite (measurableSet_le levelOf_meas measurable_const)
    ((measurable_of_countable (realFibre phi theta i)).comp keyVec_meas) measurable_const

theorem baseF_meas : Measurable baseF :=
  Measurable.ite (measurableSet_le levelOf_meas measurable_const)
    ((measurable_of_countable (trialAt phi theta (k:=37))).comp keyVec_meas) measurable_const

theorem squareCost_meas : Measurable squareCost :=
  measurable_const.max ((measurable_const.max costY_meas.neg).pow_const 2)

theorem leave_meas (i : Fin 37) : Measurable (fun X : Original => leave i X) :=
  measurable_pi_iff.mpr fun a => measurable_pi_apply (i.succAbove a)

theorem spend_int (p : Row) (i : Fin 37) : Integrable (spend p i) (fieldLaw 37) := by
  have hm : Measurable (spend p i) := ((squareCost_meas.comp (leave_meas i)).mul
    (((erase_meas i).comp (leave_meas i)).pow_const 2)).indicator (live_meas p i)
  refine (shelfPay_int p i).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (spend_nonneg _ _ _)]
  exact spend_le _ _ _

theorem squareCost_cap (Y : Env) : costY Y ^2 ≤ squareCost Y := by
  by_cases h : 0 ≤ costY Y
  · have hu : costY Y ≤ 1 := RoughPrice.physical_cap _
    exact (show costY Y ^ 2 ≤ 1 by nlinarith only [h,hu]).trans (le_max_left _ _)
  have he := le_of_not_ge h
  rw [squareCost,max_eq_right (neg_nonneg.mpr he),neg_sq]
  exact le_max_right _ _

theorem cross_nonneg (p : Row) (i : Fin 37) (X : Original) : 0 ≤ cross p i X := by
  unfold cross Set.indicator
  split <;> positivity

theorem cross_meas (p : Row) (i : Fin 37) : Measurable (cross p i) :=
  (baseF_meas.mul ((costY_meas.comp (leave_meas i)).mul
    ((erase_meas i).comp (leave_meas i)))).abs.indicator (live_meas _ _)

theorem cross_square (p : Row) (i : Fin 37) (X : Original) (u v : ℝ) :
    2*u*v * cross p i X ≤ u^2 * motherDebit p i X + v^2 * spend p i X := by
  by_cases h : X ∈ live p i
  · rw [cross,motherDebit,spend,Set.indicator_of_mem h,Set.indicator_of_mem h,
      Set.indicator_of_mem h,abs_mul]
    let Y := leave i X
    have hb := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (squareCost_cap Y) (sq_nonneg (baseErased i Y))) (sq_nonneg v)
    have he := sq_nonneg (u*|baseF X| - v*|costY Y * baseErased i Y|)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs,mul_pow] at he
    change 2*u*v*(|baseF X| * |costY Y * baseErased i Y|) ≤
      u^2*(baseF X)^2 + v^2*(squareCost Y * (baseErased i Y)^2)
    linarith only [hb,he]
  simp only [cross,motherDebit,spend,Set.indicator_of_notMem h,mul_zero,add_zero,le_refl]

theorem cross_int (p : Row) (i : Fin 37) : Integrable (cross p i) (fieldLaw 37) := by
  refine ((motherDebit_int p i).add (spend_int p i)).mono'
    (cross_meas p i).aestronglyMeasurable (Filter.Eventually.of_forall fun X => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (cross_nonneg _ _ _),Pi.add_apply]
  linarith only [cross_square p i X 1 1,cross_nonneg p i X]

#print axioms erase_meas
#print axioms baseF_meas
#print axioms squareCost_meas
#print axioms leave_meas
#print axioms spend_int
#print axioms squareCost_cap
#print axioms cross_nonneg
#print axioms cross_meas
#print axioms cross_square
#print axioms cross_int
end
end PrimeGap37.Helmert.SmallGram

end

section


/-! target168_helmcert_smalltail.md §11.2. The actual m I K Cauchy
bound, valid also on either zero endpoint. -/
open MeasureTheory Finset
open scoped Classical ENNReal
namespace PrimeGap37.Helmert.SmallGram
noncomputable section
open SmallTail
open Insertion (Config)
open GateAuditFubini (Env extension parent)

variable (p : Row)

theorem cross_axis (i : Fin 37) (u v : ℝ) :
    2*u*v * (∫ X, cross p i X ∂fieldLaw 37) ≤
    u^2 * (∫ X, motherDebit p i X ∂fieldLaw 37) +
    v^2 * (∫ X, spend p i X ∂fieldLaw 37) := by
  have he := integral_mono ((cross_int p i).const_mul (2*u*v))
    (((motherDebit_int p i).const_mul (u^2)).add ((spend_int p i).const_mul (v^2)))
    (fun X => cross_square p i X u v)
  simp only [Pi.add_apply] at he
  rw [integral_add ((motherDebit_int p i).const_mul (u^2)) ((spend_int p i).const_mul (v^2)),
    integral_const_mul,integral_const_mul,integral_const_mul] at he
  exact he

theorem cross_quadratic (u v : ℝ) :
    2*u*v * crossValue p ≤
      u^2 * ((maxLive p : ℝ) * physicalIcut p) + v^2 * physicalKcut p := by
  have he := sum_le_sum (s:=univ) fun i _ => cross_axis p i u v
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at he
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (totalDebit_le p) (sq_nonneg u)) (le_refl (v^2*physicalKcut p)))
  rw [crossValue,physicalKcut,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right he divisor_pos.le

theorem K_nonneg : 0 ≤ physicalKcut p :=
  div_nonneg (sum_nonneg fun _ _ => integral_nonneg (spend_nonneg p _)) divisor_pos.le
theorem I_nonneg : 0 ≤ physicalIcut p :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) divisor_pos.le
theorem J_nonneg : 0 ≤ physicalJcut p :=
  div_nonneg (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) divisor_pos.le
theorem crossValue_nonneg : 0 ≤ crossValue p :=
  div_nonneg (sum_nonneg fun _ _ => integral_nonneg (cross_nonneg p _)) divisor_pos.le

private theorem quadratic_sqrt {A B S : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : 0 ≤ S)
    (h : ∀ u v : ℝ, 2*u*v*S ≤ u^2*A + v^2*B) : S ≤ Real.sqrt (A*B) := by
  apply (Real.le_sqrt hs (mul_nonneg ha hb)).mpr
  by_contra! hn
  have hp : 0 < S := lt_of_le_of_ne hs fun hz => by
    rw [←hz,zero_pow (by decide : 2 ≠ 0)] at hn
    exact (mul_nonneg ha hb).not_gt hn
  have he := mul_pos (show 0 < A+B+2*S by positivity) (sub_pos.mpr hn)
  linarith only [h (B+S) (A+S),he]

theorem cross_paid :
    2 * crossValue p ≤ 2 * Real.sqrt (maxLive p * physicalIcut p * physicalKcut p) := by
  exact mul_le_mul_of_nonneg_left (quadratic_sqrt
    (mul_nonneg (Nat.cast_nonneg _) (I_nonneg p)) (K_nonneg p) (crossValue_nonneg p)
    (cross_quadratic p)) (by norm_num)

theorem cross_table :
    2 * crossValue p ≤ 2 * Real.sqrt (maxLive p * tableI p * tableK p) := by
  apply (cross_paid p).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Icut_paid p) (Nat.cast_nonneg _))
    (Kcut_paid p) (K_nonneg p)
    (mul_nonneg (Nat.cast_nonneg _) ((I_nonneg p).trans (Icut_paid p)))

#print axioms cross_axis
#print axioms cross_quadratic
#print axioms K_nonneg
#print axioms I_nonneg
#print axioms J_nonneg
#print axioms crossValue_nonneg
#print axioms cross_paid
#print axioms cross_table
end
end PrimeGap37.Helmert.SmallGram

end
