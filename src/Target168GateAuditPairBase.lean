import Target168GateAuditWide
section


/-! target168_gateaudit_price.md §13. Integer heights on vertices of
the original high cells, including skipped cut coefficients. -/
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


def rowA (k : ℕ) : ℤ := (RoughSchedule.grid[k]!).2.1
def rowU (k : ℕ) : ℤ := (RoughSchedule.grid[k]!).2.2.1
def rowI (k : ℕ) : ℤ := (RoughSchedule.grid[k]!).2.2.2.1
def rowEdge (k : ℕ) : ℤ := 1000000-2*rowA k+rowU k
def rowZeta (k : ℕ) : ℤ := 1000000-rowA k-rowI k-20

theorem row_A (k : ℕ) : a k = (rowA k:ℝ)/1000000 := by
  simp only [a,rowA,RoughSchedule.read,Int.cast_natCast]

theorem row_edge (k : ℕ) : edge k = (rowEdge k:ℝ)/1000000 := by
  simp only [rowEdge,rowA,rowU,edge,lam,a,u,RoughSchedule.read,Int.cast_natCast,
    Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
  ring

theorem row_zeta (k : ℕ) : zeta k = (rowZeta k:ℝ)/1000000 := by
  simp only [rowZeta,rowA,rowI,zeta,a,RoughLabel.I,RoughSchedule.read,Int.cast_natCast,
    Int.cast_sub,Int.cast_ofNat]
  ring

theorem rawHigh_eq (k i : ℕ) : coeff k i = (rawHigh k i:ℝ)/1000 := rfl

def intLine1 (k : ℕ) (d : ℤ) (b : Bool) (t : ℤ) :=
  1000000*d*rawHigh k 0 + 5*rawHigh k 1*(1000000*t-300000*d) +
    if b then 1000000*d*rawHigh k 3 else 5*rawHigh k 2*(1000000*t-rowEdge k*d)

def intBase (k : ℕ) (M : Mask n) (J K : Flag n) :=
  6000 * lowC M + 6 * highU k M J + highR k M K * rawHigh k 4

def intHigh (k : ℕ) (d : ℤ) (M : Mask n) (J K : Flag n) (v : digs n) :=
  1000000*d*intBase k M J K +
    ∑ i, 6 * highInc M i * intLine1 k d (K i) (v i)

theorem intLine1_eq (k : ℕ) (d : ℤ) (hd : 0 < d) (b : Bool) (t : ℤ) :
    (intLine1 k d b t:ℝ) = 1000000000*d*line1 k b ((t:ℝ)/d) := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  cases b <;> simp only [intLine1,line1,rawHigh_eq,row_edge,Bool.false_eq_true,ite_false,ite_true]
    <;> push_cast <;> field_simp <;> ring

theorem intBase_eq (k : ℕ) (M : Mask n) (J K : Flag n) :
    (intBase k M J K:ℝ) = 6000 * basePrice k M J K := by
  rw [intBase,basePrice,rawHigh_eq]
  push_cast
  ring

theorem intHigh_eq (k : ℕ) (d : ℤ) (hd : 0 < d) (M : Mask n) (J K : Flag n) (v : digs n) :
    (intHigh k d M J K v:ℝ) = 6000000000*d*highLine k M J K (scaleVec d v) := by
  simp only [intHigh,highLine,scaleVec,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_ofNat,
    intBase_eq,intLine1_eq k d hd]
  rw [mul_add (6000000000 * (d:ℝ)),mul_sum]
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => by ring

theorem intHigh_rows (k : ℕ) (d : ℤ) (hd : 0 < d) (M : Mask (n+1)) (J K : Flag (n+1))
    (Z : intRows (n+1)) :
    scaleVec (6000000000*d) (fun i => intHigh k d M J K (Z i)) =
      fun i => highLine k M J K (scaleRows d Z i) := by
  funext i
  simp only [scaleVec,intHigh_eq k d hd,Int.cast_mul,Int.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity : (6000000000:ℝ)*d ≠ 0)

#print axioms row_A
#print axioms row_edge
#print axioms row_zeta
#print axioms rawHigh_eq
#print axioms intLine1_eq
#print axioms intBase_eq
#print axioms intHigh_eq
#print axioms intHigh_rows
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! research/dhl37/target168_gateaudit_price.md §20. Exact pair
intervals with the true ordered support and the right-continuous cut. -/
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


def physU (v : ℤ) := (v:ℝ) / 1000000
def pairBand (l r : ℤ) := {y : cube 1 | y ∈ ascending 1 ∧
  finish y 0 ∈ Set.Ico (physU l) (physU r)}
def pairZ (l r : ℤ) : intRows 2 := fun i j =>
  let t := if i = 0 then l else r
  if j = 0 then t else 1000000-t
def pairV (l r : ℤ) : vertices 1 := scaleRows 1000000 (pairZ l r)

variable {l r m : ℤ} {k : ℕ}

theorem physU_le (h : l ≤ r) : physU l ≤ physU r :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
theorem physU_lt (h : l < r) : physU l < physU r :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

theorem pair_measurable (l r : ℤ) : MeasurableSet (pairBand l r) :=
  (ascending_measurable 1).inter (measurableSet_Ico.preimage
    ((measurable_pi_apply 0).comp (finish_cont 1).measurable))

theorem pair_coarse (k : ℕ) (hf : FiniteKK k 1) :
    value 1 (.inner k k) ≤ sheet k (pairBand (1000000-2*rowA k) (rowA k)) := by
  apply (sorted_price k 1).trans
  let D := pairBand (1000000-2*rowA k) (rowA k)
  have h := finite_cover ((SwitchFiveIntegral.measurableSet_simplex 1).inter
    (ascending_measurable 1)) hf univ (fun _ : Unit => D)
    (fun _ _ => pair_measurable _ _) (fun y hy hn => by
      have hh := sorted_pair hn hy.2
      have he : lam k = physU (1000000-2*rowA k) := by
        rw [lam,row_A,physU]
        push_cast
        ring
      refine ⟨(),mem_univ _,hy.2,?_,?_⟩
      · rw [←he]
        exact hh.1
      change finish y 0 < (rowA k:ℝ)/1000000
      rw [←row_A]
      exact hh.2.1)
  simpa only [sum_const,card_univ,Fintype.card_unit,one_smul] using h

theorem pair_divide (hf : FiniteKK k 1) (l m r : ℤ) :
    sheet k (pairBand l r) ≤ sheet k (pairBand l m) + sheet k (pairBand m r) := by
  let P := fun b : Bool => if b then pairBand m r else pairBand l m
  have hm (b : Bool) (_ : b ∈ univ) : MeasurableSet (P b) := by
    unfold P
    split <;> exact pair_measurable _ _
  have h := finite_cover (pair_measurable l r) hf univ P hm (fun y hy _ => by
    rcases lt_or_ge (finish y 0) (physU m) with hl|hr
    · exact ⟨false,mem_univ _,hy.1,hy.2.1,hl⟩
    exact ⟨true,mem_univ _,hy.1,hr,hy.2.2⟩)
  simpa [Fintype.sum_bool,P,add_comm] using h

theorem pair_normal (l r : ℤ) : normalized (pairV l r) := by
  intro i
  change (∑ j : Fin 2, pairV l r i j) = 1
  rw [Fin.sum_univ_two]
  fin_cases i <;> norm_num [pairV,scaleRows,scaleVec,pairZ] <;> ring

theorem pair_jac (h : l < r) : jac (pairV l r) = physU r - physU l := by
  rw [jac,Matrix.det_fin_one]
  have he : frame (pairV l r) 0 0 = physU l - physU r := by
    change pairV l r 0 0 - pairV l r 1 0 = _
    norm_num [pairV,pairZ,scaleRows,scaleVec,physU]
  rw [he,abs_of_neg (sub_neg.mpr (physU_lt h)),neg_sub]

#print axioms physU_le
#print axioms physU_lt
#print axioms pair_measurable
#print axioms pair_coarse
#print axioms pair_divide
#print axioms pair_normal
#print axioms pair_jac
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! research/dhl37/target168_gateaudit_price.md §20. Half-open pair
support and the actual high mask on either side of its slope change. -/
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


def pairFlag (k : ℕ) (r : ℤ) : Flag 2 :=
  fun i => decide (i=0 ∧ r ≤ rowEdge k)
def pairHeight (k : ℕ) (l r : ℤ) : digs 2 :=
  fun i => intLine1 k 1000000 (pairFlag k r 0) (pairZ l r i 0)

variable {l r : ℤ} {k : ℕ}

theorem pair_chart (l r : ℤ) (p : ℝ) :
    chart (pairV l r) (fun _ => p) 0 = p * physU l + (1-p) * physU r := by
  rw [chart,average,Fin.sum_univ_castSucc,Fin.sum_univ_one]
  simp only [finish,append,Fin.snoc_castSucc,Fin.snoc_last,residual,Fin.sum_univ_one]
  change p * pairV l r 0 0 + (1-p)*pairV l r 1 0 = _
  norm_num [pairV,pairZ,scaleRows,scaleVec,physU]

theorem pair_in_shell (h : l < r) :
    pairBand l r ⊆ shell (pairV l r) := by
  intro y hy
  let p := (physU r - finish y 0) / (physU r - physU l)
  have hh : 0 < physU r - physU l := sub_pos.mpr (physU_lt h)
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hy.2.2.le) hh.le
  have hp' : p ≤ 1 := (div_le_one hh).mpr (sub_le_sub_left hy.2.1 _)
  refine ⟨fun _ => p,⟨fun _ => hp,?_⟩,?_⟩
  · simpa only [Fin.sum_univ_one] using hp'
  funext i
  have e : i = 0 := Subsingleton.elim _ _
  subst i
  rw [pair_chart]
  have hv : finish y 0 = y 0 := by
    change finish y (Fin.castSucc (0 : Fin 1)) = _
    rw [finish,append,Fin.snoc_castSucc]
  unfold p
  rw [hv]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem edge_half (hl : 6 ≤ k) (hk : k ≤ 14) : edge k < 1/2 := by
  interval_cases k <;> norm_num [edge,lam,a,u,RoughSchedule.read,RoughSchedule.grid]

theorem pair_reads (hl : 6 ≤ k) (h : 14 < k ∨ r ≤ rowEdge k ∨ rowEdge k ≤ l)
    {y : cube 1} (hy : y ∈ pairBand l r) : readsCut k (finish y) (pairFlag k r) := by
  intro hk i
  simp only [pairFlag,decide_eq_true_eq]
  fin_cases i
  · change finish y 0 < edge k ↔ (0:Fin 2) = 0 ∧ r ≤ rowEdge k
    have he : edge k = physU (rowEdge k) := row_edge _
    rw [he]
    rcases h with h|h|h
    · omega
    · exact iff_of_true (hy.2.2.trans_le (physU_le h)) ⟨rfl,h⟩
    have hr := physU_le h
    exact iff_of_false (not_lt.mpr (hr.trans hy.2.1))
      (fun hh => hy.2.2.not_ge ((physU_le hh.2).trans (hr.trans hy.2.1)))
  change finish y 1 < edge k ↔ (1:Fin 2) = 0 ∧ r ≤ rowEdge k
  have he := finish_sum y
  rw [Fin.sum_univ_two] at he
  have hm : finish y 0 ≤ finish y 1 := hy.1 (show (0:Fin 2) ≤ 1 by decide)
  exact iff_of_false (by linarith [edge_half hl hk]) (fun h' => (by decide : (1:Fin 2) ≠ 0) h'.1)

theorem pair_height (k : ℕ) (l r : ℤ) :
    scaleVec 1000000000000000 (pairHeight k l r) =
      fun i => line1 k (pairFlag k r 0) (pairV l r i 0) := by
  funext i
  change (intLine1 k 1000000 (pairFlag k r 0) (pairZ l r i 0):ℝ) /
    (1000000000000000:ℤ) = line1 _ _ ((pairZ l r i 0:ℝ) / (1000000:ℤ))
  rw [intLine1_eq k _ (by decide)]
  push_cast
  ring

theorem pairK_tracks (hl : 6 ≤ k) (hk : k < 18) (h : 14 < k ∨ r ≤ rowEdge k ∨ rowEdge k ≤ l) :
    tracks k (pairBand l r) (pairV l r) (scaleVec 1000000000000000 (pairHeight k l r)) := by
  rw [pair_height]
  exact pair_tracks hl hk (pair_normal _ _) (pairFlag k r)
    (fun _ hy _ => ⟨hy.1,pair_reads hl h hy⟩)

#print axioms pair_chart
#print axioms pair_in_shell
#print axioms edge_half
#print axioms pair_reads
#print axioms pair_height
#print axioms pairK_tracks
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! research/dhl37/target168_gateaudit_price.md §20. The exact
integer test for the high_6 line segments, then concatenation on the
same pair price. -/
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


def pairPlan : (s : ℕ) → MidPlan 2 s
  | 0 => .leaf
  | s+1 => .node 0 1 (pairPlan s) (pairPlan s)
def pairNumer (k : ℕ) (l r : ℤ) :=
  wideNumer (10^18) (pairPlan 6) 1000000 (pairZ l r) (pairHeight k l r)
def pairDen := treeDenom 2 6 (10^18) 1000000000000000

def PairCheck (k : ℕ) (l r c t : ℤ) :=
  l < r ∧ (14 < k ∨ r ≤ rowEdge k ∨ rowEdge k ≤ l) ∧ pairNumer k l r = some c ∧
    (r-l)*c*10^14 ≤ t * 1000000 * pairDen

instance pairCheckDec (k : ℕ) (l r c t : ℤ) : Decidable (PairCheck k l r c t) := by
  unfold PairCheck
  infer_instance

def PaidPair (k : ℕ) (l r t : ℤ) :=
  FiniteKK k 1 → sheet k (pairBand l r) ≤ (t:ℝ) / 10^14

variable {k : ℕ} {l m r t u c : ℤ}

theorem pairDen_pos : 0 < pairDen := by decide +kernel

theorem paid_checked (hl : 6 ≤ k) (hk : k < 18) (h : PairCheck k l r c t) :
    PaidPair k l r t := by
  intro hf
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hp : 0 < (pairDen:ℝ) := by exact_mod_cast pairDen_pos
  have hb : ((r:ℝ)-l)*c*10^14 ≤ (t:ℝ)*1000000*pairDen := by exact_mod_cast h₄
  have hs : Chopped (pairV l r) (scaleVec 1000000000000000 (pairHeight k l r))
      ((c:ℝ)/pairDen) := run_wide (n:=1) (e:=1000000000000000) (t:=pairPlan 6)
    (P:=10^18) (d:=1000000) (Z:=pairZ l r) (A:=pairHeight k l r)
    (by decide) (by decide) h₃
  have hv := price_tree hk hf (pair_measurable l r) hs (pair_normal l r)
    (pairK_tracks hl hk h₂)
  rw [Set.inter_eq_right.mpr (pair_in_shell h₁),pair_jac h₁] at hv
  refine hv.trans ?_
  rw [normVol,physU,physU]
  norm_num [Nat.factorial]
  field_simp
  linarith only [hb]

theorem paid_append (h : PaidPair k l m t) (g : PaidPair k m r u) :
    PaidPair k l r (t+u) := by
  intro hf
  refine (pair_divide hf l m r).trans ((add_le_add (h hf) (g hf)).trans_eq ?_)
  rw [Int.cast_add,add_div]

theorem paid_finish (h : PaidPair k (1000000 - 2*rowA k) (rowA k) t)
    (ht : t ≤ (rate k 0:ℤ)) :
    value 1 (.inner k k) ≤ (rate k 0:ℝ)/10^14 := by
  by_cases hf : FiniteKK k 1
  · refine ((pair_coarse k hf).trans (h hf)).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  rw [value_of_not_finite hf]
  positivity

#print axioms pairDen_pos
#print axioms paid_checked
#print axioms paid_append
#print axioms paid_finish
end
end PrimeGap37.GateAuditSpectrum

end
