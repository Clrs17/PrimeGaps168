import Target168GateAuditSmall
section


/-! target168_gateaudit_price.md §§5,8 and target168_rough_low.md §2.
The actual low four-atom support lies in the four triangular charts. -/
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

variable {k : ℕ}
def lowDelta (k : ℕ) := 5*a k-2
def triangleRows (k : ℕ) : vertices 3 := fun i =>
  finish (fun j => a k/2 + (if i = j.castSucc then lowDelta k else 0) -
    (if i = Fin.last 3 then 0 else lowDelta k/2))
def triangleH (k : ℕ) : cube 4 := fun i => lowFour k (Fin.last 3) (triangleRows k i)
def topFour : Set (cube 3) := {y | ∀ i, finish y i ≤ finish y (Fin.last 3)}

set_option maxHeartbeats 800000 in
theorem lowDelta_pos (hl : 1 ≤ k) (hk : k ≤ 5) : 0 < lowDelta k := by
  interval_cases k <;> norm_num [lowDelta,a,RoughSchedule.read,RoughSchedule.grid]

theorem triangle_normal (k : ℕ) : normalized (triangleRows k) := fun _ => finish_sum _

theorem topFour_measurable : MeasurableSet topFour := by
  have h : topFour = ⋂ i, {y : cube 3 | finish y i ≤ finish y (Fin.last 3)} := by
    ext y
    simp [topFour]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_le
    ((measurable_pi_apply i).comp (finish_cont 3).measurable)
    ((measurable_pi_apply _).comp (finish_cont 3).measurable)

theorem triangle_tracks (hk : k ≤ 5) :
    tracks k topFour (triangleRows k) (triangleH k) := by
  intro y _ ht hn
  rw [(low_order_four hk hn ht).1,finish_chart (triangle_normal k)]
  have he (i : Fin 4) : finish y i * triangleH k i =
      (lowA k + lowB k*(1-3/5))*finish y i -
      lowB k*(finish y i * triangleRows k i (Fin.last 3)) := by
    unfold triangleH lowFour
    ring
  simp only [lowFour,height,average,he,sum_sub_distrib,←mul_sum,finish_sum]
  ring

theorem top_cover (k : ℕ) (hf : FiniteKK k 3) :
    sheet k (standard 3) ≤ 4 * sheet k (standard 3 ∩ topFour) := by
  have h := orbit_price topFour_measurable hf (univ : SetN 4)
    (fun p => Equiv.swap p (Fin.last 3)) (fun y _ _ => by
      obtain ⟨p,hp,h⟩ := exists_max_image (univ : SetN 4) (finish y) univ_nonempty
      refine ⟨p,hp,?_⟩
      intro i
      rw [relabel_finish]
      simp only [Function.comp_apply,Equiv.swap_apply_right]
      exact h _ (mem_univ _))
  simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using h

theorem triangle_point (hk : k ≤ 5) {y : cube 3} (ht : y ∈ topFour)
    (hn : densityKK k y ≠ 0) (j : Fin 3) :
    0 < a k - 1 + residual y + y j := by
  have hd := kk_actual hn
  have hv := (low_order_four hk hn ht).2
  let D : SetN 4 := {j.castSucc,Fin.last 3}
  have he : ¬small k (finish y) D := by
    rw [hv]
    have hc : D.card = 2 := card_pair (Fin.castSucc_ne_last j)
    simp only [triangleMask,hc,decide_eq_true_eq]
    have he : Fin.last 3 ∈ D := by simp [D]
    simpa using he
  have hp := (hd.2.2.2 D (mem_powerset.mpr (subset_univ _))).resolve_left he
  simp only [D,total,sum_pair (Fin.castSucc_ne_last j),finish,append,
    Fin.snoc_last,Fin.snoc_castSucc] at hp
  linarith

theorem triangle_chart (k : ℕ) (r : cube 3) (j : Fin 3) :
    chart (triangleRows k) r j =
      a k/2 + lowDelta k * r j - lowDelta k/2 * (∑ i, r i) := by
  rw [chart,average,Fin.sum_univ_castSucc]
  simp only [finish,append,Fin.snoc_castSucc,Fin.snoc_last,triangleRows,residual,
    Fin.castSucc_inj,ite_eq_right (Fin.castSucc_ne_last _),ite_eq_right (Fin.castSucc_ne_last _).symm,
    ite_true,mul_sub,mul_add,mul_ite,mul_zero,sum_sub_distrib,sum_add_distrib,
    ←sum_mul,sum_ite_eq',mem_univ]
  ring

theorem triangle_covered (hk : k ≤ 5) {y : cube 3} (ht : y ∈ topFour)
    (hn : densityKK k y ≠ 0) : y ∈ shell (triangleRows k) := by
  have hp := lowDelta_pos (kk_actual hn).1 hk
  let r : cube 3 := fun j => (a k-1+residual y+y j)/lowDelta k
  have he : (∑ j, r j) = (3*a k-2+2*residual y)/lowDelta k := by
    unfold r
    rw [←sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold residual
    push_cast
    ring
  have ha := all_small hn (by decide) (Fin.last 3)
  rw [finish,append,Fin.snoc_last] at ha
  refine ⟨r,⟨fun j => (div_pos (triangle_point hk ht hn j) hp).le,?_⟩,?_⟩
  · rw [he,div_le_iff₀ hp,one_mul,lowDelta]
    linarith
  funext j
  rw [triangle_chart,he]
  unfold r
  field_simp
  ring

#print axioms lowDelta_pos
#print axioms triangle_normal
#print axioms topFour_measurable
#print axioms triangle_tracks
#print axioms top_cover
#print axioms triangle_point
#print axioms triangle_chart
#print axioms triangle_covered
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §§5,8 and target168_rough_low.md §2.
The two real five-prime simplices in the exact row order of low_8. -/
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

variable {k : ℕ} {v w : cube 5}
def centralRows (k : ℕ) : vertices 4 := fun i j =>
  a k/2 - (if i = j then lowDelta k/2 else 0)
def jump5 (j : Fin 5) : ℝ := (if j = 0 then 5 else 0)-1
def negativeRows (k : ℕ) : vertices 4 := fun i j =>
  centralRows k i j + (if i = 0 then jump5 j * (lowDelta k/6) else 0)
def centralWeight (k : ℕ) (v : cube 5) : cube 5 :=
  fun i => (a k - 2*v i)/lowDelta k
def negativeWeight (w : cube 5) : cube 5 := fun i => w i - w 0 * jump5 i

theorem jump5_total : ∑ i, jump5 i = 0 := by
  simp [jump5,sum_sub_distrib]

theorem central_normal (k : ℕ) : normalized (centralRows k) := by
  intro i
  simp only [centralRows,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true,lowDelta]
  push_cast
  ring

theorem negative_normal (k : ℕ) : normalized (negativeRows k) := by
  intro i
  by_cases hi : i = 0
  · simp only [negativeRows,ite_eq_left hi,sum_add_distrib,central_normal k i,←sum_mul]
    rw [show (∑ i : Fin (4+1), jump5 i) = 0 from jump5_total,zero_mul,add_zero]
  simp only [negativeRows,ite_eq_right hi,add_zero,central_normal k i]

theorem central_mean (k : ℕ) (hw : ∑ i, w i = 1) (j : Fin 5) :
    average w (centralRows k) j = a k/2-w j*(lowDelta k/2) := by
  simp only [average,centralRows,mul_sub,mul_ite,mul_zero,sum_sub_distrib,
    ←sum_mul,hw,one_mul,sum_ite_eq',mem_univ,ite_true]

theorem negative_mean (k : ℕ) (hw : ∑ i, w i = 1) (j : Fin 5) :
    average w (negativeRows k) j =
      a k/2-w j*(lowDelta k/2) + w 0*(jump5 j*(lowDelta k/6)) := by
  rw [←central_mean k hw]
  simp only [average,negativeRows,mul_add,sum_add_distrib,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true]

theorem central_total (hd : 0 < lowDelta k) (hm : ∑ i, v i = 1) :
    (∑ i, centralWeight k v i) = 1 := by
  unfold centralWeight
  rw [←sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_sum,hm,div_eq_iff hd.ne',lowDelta]
  push_cast
  ring

theorem negative_total (hw : ∑ i, w i = 1) :
    (∑ i, negativeWeight w i) = 1 := by
  simp only [negativeWeight,sum_sub_distrib,←mul_sum,jump5_total,mul_zero,sub_zero,hw]

theorem negative_average (k : ℕ) (hw : ∑ i, w i = 1) :
    average (negativeWeight w) (negativeRows k) = average w (centralRows k) := by
  funext j
  rw [negative_mean k (negative_total hw),central_mean k hw]
  have hz : jump5 0 = 4 := by norm_num [jump5]
  simp only [negativeWeight,hz]
  ring

theorem central_average (hd : 0 < lowDelta k) (hm : ∑ i, v i = 1) :
    average (centralWeight k v) (centralRows k) = v := by
  funext j
  rw [central_mean k (central_total hd hm),centralWeight]
  field_simp
  ring

theorem five_tracks (hk : k ≤ 5) (z : vertices 4) :
    tracks k Set.univ z (fun _ => lowFive k) := by
  intro y _ _ hn
  rw [(low_order_five hk hn).1,height,←sum_mul,finish_sum,one_mul]

#print axioms jump5_total
#print axioms central_normal
#print axioms negative_normal
#print axioms central_mean
#print axioms negative_mean
#print axioms central_total
#print axioms negative_total
#print axioms negative_average
#print axioms central_average
#print axioms five_tracks
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §5. Every contributing low cell
lies in a certified parent chart, with the exact 4 and 5 choices. -/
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

variable {k : ℕ} {y : cube 4}

theorem bary_in_shell {z : vertices n} {x : cube n} {w : cube (n+1)}
    (hu : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ w i) (he : average w z = finish x) :
    x ∈ shell z := by
  refine ⟨_,standard_bary hu hp,?_⟩
  funext i
  rw [chart,finish_firstN hu,he,finish,append,Fin.snoc_castSucc]

theorem central_covered (hk : k ≤ 5) (hn : densityKK k y ≠ 0)
    (ha : ∀ i, finish y i ≤ a k / 2) : y ∈ shell (centralRows k) := by
  have hd := lowDelta_pos (kk_actual hn).1 hk
  refine bary_in_shell (central_total hd (finish_sum y)) ?_
    (central_average hd (finish_sum y))
  intro i
  exact div_nonneg (by linarith [ha i]) hd.le

theorem negative_nonneg (hk : k ≤ 5) (hn : densityKK k y ≠ 0)
    (ha : a k / 2 < finish y 0) (i : Fin 5) :
    0 ≤ negativeWeight (centralWeight k (finish y)) i := by
  have hd := lowDelta_pos (kk_actual hn).1 hk
  by_cases he : i = 0
  · subst i
    have hs : centralWeight k (finish y) 0 < 0 :=
      div_neg_of_neg_of_pos (by linarith) hd
    rw [negativeWeight,show jump5 0 = 4 by norm_num [jump5]]
    linarith
  have hs : small k (finish y) {i,0} := by
    rw [(low_order_five hk hn).2]
    simp [pairMask,he]
  rw [small,total,sum_pair he] at hs
  rw [negativeWeight,show jump5 i = -1 by simp [jump5,he],mul_neg_one,sub_neg_eq_add]
  unfold centralWeight
  rw [←add_div]
  exact div_nonneg (by linarith) hd.le

theorem negative_covered (hk : k ≤ 5) (hn : densityKK k y ≠ 0)
    (ha : a k / 2 < finish y 0) : y ∈ shell (negativeRows k) := by
  have hd := lowDelta_pos (kk_actual hn).1 hk
  have hu := central_total hd (finish_sum y)
  exact bary_in_shell (negative_total hu) (negative_nonneg hk hn ha)
    ((negative_average k hu).trans (central_average hd (finish_sum y)))

theorem standard_inter_sheet (k : ℕ) {D : Set (cube n)} (hD : MeasurableSet D) :
    sheet k (standard n ∩ D) = sheet k D := by
  rw [sheet,sheet,←setIntegral_indicator hD,←integral_indicator hD]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have h : densityKK k x = 0 := by by_contra hn; exact hx (kk_standard hn)
  by_cases hd : x ∈ D
  · rw [Set.indicator_of_mem hd,h]
  rw [Set.indicator_of_notMem hd]

def fiveCell (k : ℕ) : Option (Fin 5) → Set (cube 4)
  | none => standard 4 ∩ shell (centralRows k)
  | some p => standard 4 ∩ (chart (relabel (Equiv.swap 0 p))) ⁻¹' shell (negativeRows k)

theorem five_measurable (k : ℕ) (p : Option (Fin 5)) : MeasurableSet (fiveCell k p) := by
  cases p with
  | none => exact (SwitchFiveIntegral.measurableSet_simplex _).inter (shell_compact _).measurableSet
  | some p =>
    exact (SwitchFiveIntegral.measurableSet_simplex _).inter
      ((shell_compact _).measurableSet.preimage (chart_cont _).measurable)

theorem five_member (hk : k ≤ 5) (hn : densityKK k y ≠ 0) :
    ∃ p ∈ (univ : Finset (Option (Fin 5))), y ∈ fiveCell k p := by
  by_cases ha : ∀ i, finish y i ≤ a k / 2
  · exact ⟨none,mem_univ _,kk_standard hn,central_covered hk hn ha⟩
  push Not at ha
  obtain ⟨p,hp⟩ := ha
  refine ⟨some p,mem_univ _,kk_standard hn,?_⟩
  apply negative_covered hk
  · rwa [kk_relabel]
  rw [relabel_finish,Function.comp_apply,Equiv.swap_apply_left]
  exact hp

theorem five_cover (hk : k ≤ 5) (hf : FiniteKK k 4) :
    sheet k (standard 4) ≤ sheet k (shell (centralRows k)) +
      5 * sheet k (shell (negativeRows k)) := by
  have h := finite_cover (SwitchFiveIntegral.measurableSet_simplex 4) hf univ (fiveCell k)
    (fun i _ => five_measurable k i) (fun _ _ hn => five_member hk hn)
  have neg (p : Fin 5) : sheet k (fiveCell k (some p)) = sheet k (shell (negativeRows k)) :=
    (perm_sheet (Equiv.swap 0 p) k (shell_compact _).measurableSet).trans
      (standard_inter_sheet _ (shell_compact _).measurableSet)
  have cen : sheet k (fiveCell k none) = sheet k (shell (centralRows k)) :=
    standard_inter_sheet _ (shell_compact _).measurableSet
  simpa only [Fintype.sum_option,cen,neg,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] using h

theorem four_cover (hk : k ≤ 5) (hf : FiniteKK k 3) :
    sheet k (standard 3) ≤ 4 * sheet k (shell (triangleRows k) ∩ topFour) := by
  refine (top_cover k hf).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let D := shell (triangleRows k) ∩ topFour
  have h := finite_cover ((SwitchFiveIntegral.measurableSet_simplex 3).inter topFour_measurable) hf
    ({()} : Finset Unit) (fun _ => D)
    (fun _ _ => (shell_compact _).measurableSet.inter topFour_measurable)
    (fun _ hh hn => ⟨(),mem_singleton_self _,triangle_covered hk hh.2 hn,hh.2⟩)
  simpa only [sum_singleton] using h

#print axioms bary_in_shell
#print axioms central_covered
#print axioms negative_nonneg
#print axioms negative_covered
#print axioms standard_inter_sheet
#print axioms five_measurable
#print axioms five_member
#print axioms five_cover
#print axioms four_cover
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §5, target168_rough_low.md §2.
Exact geometric factors for all three original parent frames. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

open Matrix
variable {k : ℕ}

theorem triangle_frame (k : ℕ) (j i : Fin 3) :
    frame (triangleRows k) j i =
      (if i = j then lowDelta k else 0) - lowDelta k/2 := by
  simp only [frame,of_apply,origin,triangleRows,finish,append,Fin.snoc_castSucc,
    ite_true,ite_eq_right (Fin.castSucc_ne_last _),ite_eq_right (Fin.castSucc_ne_last _).symm,Fin.castSucc_inj]
  ring

theorem triangle_jac (hd : 0 < lowDelta k) :
    jac (triangleRows k) = (lowDelta k)^3/2 := by
  have h : (frame (triangleRows k)).det = -(lowDelta k)^3/2 := by
    rw [Matrix.det_fin_three]
    norm_num [triangle_frame]
    ring
  rw [jac,h,neg_div,abs_neg,abs_of_pos (by positivity)]

theorem central_frame (k : ℕ) :
    frame (centralRows k) = (-(lowDelta k/2)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  simp only [frame,of_apply,origin,centralRows,ite_eq_right (Fin.castSucc_ne_last _).symm,
    Fin.castSucc_inj,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases he : i = j
  · simp [he]
  simp [he,Ne.symm he]

theorem central_jac (k : ℕ) : jac (centralRows k) = (lowDelta k/2)^4 := by
  rw [jac,central_frame,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one]
  rw [show (-(lowDelta k/2))^4 = (lowDelta k/2)^4 by ring,
    abs_of_nonneg (by positivity)]

def rowCoeff (i : Fin 5) : ℝ := if i = 0 then -1/3 else 1/3

set_option maxHeartbeats 1000000 in
theorem negative_matrix (k : ℕ) :
    fullMatrix (negativeRows k) = (fullMatrix (centralRows k)).updateRow 0
      (∑ i, rowCoeff i • fullMatrix (centralRows k) i) := by
  ext i j
  by_cases hi : i = 0
  · subst i
    rw [Matrix.updateRow_self,Finset.sum_apply]
    fin_cases j <;>
      norm_num [Fin.sum_univ_succ,fullMatrix,negativeRows,centralRows,rowCoeff,jump5] <;> ring
  rw [Matrix.updateRow_ne hi]
  simp only [fullMatrix,of_apply,negativeRows,ite_eq_right hi,add_zero]

theorem negative_jac (k : ℕ) : jac (negativeRows k) = (lowDelta k/2)^4/3 := by
  rw [jac_full (negative_normal k),negative_matrix,Matrix.det_updateRow_sum,smul_eq_mul,
    abs_mul,←jac_full (central_normal k),central_jac,show |rowCoeff 0| = 1/3 by norm_num [rowCoeff]]
  ring

#print axioms triangle_frame
#print axioms triangle_jac
#print axioms central_frame
#print axioms central_jac
#print axioms negative_matrix
#print axioms negative_jac
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §§5,9. Only binary midpoint cells
and the two authentic rough denominator bounds are allowed here. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

variable {k : ℕ}

inductive Chopped {n : ℕ} : vertices n → cube (n+1) → ℝ → Prop
  | vertex {z : vertices n} {h w : cube (n+1)} {a : ℝ}
      (hz : ∀ i j, 0 < z i j) (hw : legalChord z w) (hc : cubicCost h w ≤ a) :
      Chopped z h a
  | split {z : vertices n} {h : cube (n+1)} {a b c : ℝ} {i j : Fin (n+1)}
      (hi : i ≠ j)
      (hl : Chopped (halfRows z i j) (withHalf h i j) a)
      (hr : Chopped (halfRows z j i) (withHalf h j i) b)
      (hc : (a+b)/2 ≤ c) : Chopped z h c

theorem price_tree {z : vertices n} {h : cube (n+1)} {C : ℝ} {D : Set (cube n)}
    (hk : k < 18) (hf : FiniteKK k n) (hD : MeasurableSet D)
    (ht : Chopped z h C) : normalized z → tracks k D z h →
      sheet k (shell z ∩ D) ≤ jac z * (normVol n * C) := by
  induction ht with
  | vertex hz hw hc =>
    intro hN hh
    exact (true_ticket hk hN hz hw hD hh).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (normVol_pos n).le)
        (abs_nonneg _))
  | @split z h a b c i j hi _ _ hc ihl ihr =>
    intro hN hh
    have hl := ihl (halfRows_unit hN i j) (tracks_half hh i j)
    have hr := ihr (halfRows_unit hN j i) (tracks_half hh j i)
    rw [jac_half hN hi] at hl
    rw [jac_half hN hi.symm] at hr
    refine ((sheet_halves hi hD hf).trans (add_le_add hl hr)).trans ?_
    have h' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc (normVol_pos n).le) (show 0 ≤ jac z from abs_nonneg _)
    linarith

theorem five_tree {z : vertices 4} {C : ℝ} (hk : k ≤ 5) (hf : FiniteKK k 4)
    (hN : normalized z) (ht : Chopped z (fun _ => lowFive k) C) :
    sheet k (shell z) ≤ jac z * (normVol 4 * C) := by
  simpa only [Set.inter_univ] using price_tree (by omega : k < 18) hf
    MeasurableSet.univ ht hN (five_tracks hk z)

theorem const_five_cost (a : ℝ) (w : cube 5) :
    cubicCost (n:=4) (fun _ => a) w = a^2 * (∑ i, w i) / 5 := by
  simp only [cubicCost,axes,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←sum_mul]
  push_cast
  ring

#print axioms price_tree
#print axioms five_tree
#print axioms const_five_cost
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §9. Only the three actual parent
midpoint trees and their exact rational budgets remain in these five rows. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

variable {k : ℕ}

def capFour (k : ℕ) (C : ℝ) := (lowDelta k)^3 / (2*6*6) * C
def capFive (k : ℕ) (C D : ℝ) := (lowDelta k/2)^4 / (24*120) * (C+5/3*D)

theorem four_cost {C : ℝ} (hl : 1 ≤ k) (hk : k ≤ 5) (hf : FiniteKK k 3)
    (ht : Chopped (triangleRows k) (triangleH k) C) :
    value 3 (.inner k k) ≤ capFour k C := by
  have h := price_tree (by omega : k < 18) hf topFour_measurable ht
    (triangle_normal k) (triangle_tracks hk)
  rw [triangle_jac (lowDelta_pos hl hk)] at h
  have hh := (four_cover hk hf).trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
  rw [value_sheet]
  refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ ((3+1).factorial:ℝ))).trans_eq ?_
  norm_num [capFour,normVol,Nat.factorial]
  ring

theorem five_cost {C D : ℝ} (hk : k ≤ 5) (hf : FiniteKK k 4)
    (ht : Chopped (centralRows k) (fun _ => lowFive k) C)
    (hu : Chopped (negativeRows k) (fun _ => lowFive k) D) :
    value 4 (.inner k k) ≤ capFive k C D := by
  have hc := five_tree hk hf (central_normal k) ht
  have hd := five_tree hk hf (negative_normal k) hu
  rw [central_jac] at hc
  rw [negative_jac] at hd
  have hh := (five_cover hk hf).trans
    (add_le_add hc (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 5)))
  rw [value_sheet]
  refine (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ ((4+1).factorial:ℝ))).trans_eq ?_
  norm_num [capFive,normVol,Nat.factorial]
  ring

def LowTrees (k : ℕ) : Prop :=
  ∃ A B C : ℝ, Chopped (triangleRows k) (triangleH k) A ∧
    Chopped (centralRows k) (fun _ => lowFive k) B ∧
    Chopped (negativeRows k) (fun _ => lowFive k) C ∧
    capFour k A ≤ (rate k 2:ℝ)/10^14 ∧ capFive k B C ≤ (rate k 3:ℝ)/10^14

theorem low_items (hl : 1 ≤ k) (hk : k ≤ 5) (h : LowTrees k) (j : ℕ) :
    value (j+1) (.inner k k) ≤ (rate k j:ℝ)/10^14 := by
  obtain ⟨A,B,C,ha,hb,hc,h₄,h₅⟩ := h
  by_cases hf : FiniteKK k (j+1)
  · by_cases hj : 4 ≤ j
    · rw [low_no_six hk (by omega)]
      positivity
    interval_cases j
    · rw [low_no_two hk]
      positivity
    · rw [low_no_three hk]
      positivity
    · exact (four_cost hl hk hf ha).trans h₄
    exact (five_cost hk hf hb hc).trans h₅
  rw [value_of_not_finite hf]
  positivity

#print axioms four_cost
#print axioms five_cost
#print axioms low_items
end
end PrimeGap37.GateAuditSpectrum

end
