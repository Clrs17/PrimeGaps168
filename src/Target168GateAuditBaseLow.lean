import Target168GateAuditIntegers
section


/-! target168_gateaudit_price.md §§9–10. Homogeneous numerators from
the actual low rows of RoughSchedule and RoughLabel, with no free table. -/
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

def aInt (k : ℕ) : ℤ := (RoughSchedule.grid[k]!).2.1
def alphaInt (k : ℕ) : ℤ := (alphaBeta[k-1]!).1
def betaInt (k : ℕ) : ℤ := (alphaBeta[k-1]!).2
def deltaInt (k : ℕ) := 5*aInt k-2000000

def triInt (k : ℕ) : intRows 4 := fun i j =>
  if j = Fin.last 3 then
    if i = Fin.last 3 then 2000000-3*aInt k else 2*aInt k
  else aInt k + (if i = j then 2*deltaInt k else 0) -
    (if i = Fin.last 3 then 0 else deltaInt k)

def cenInt (k : ℕ) : intRows 5 := fun i j =>
  3*aInt k - (if i = j then 3*deltaInt k else 0)

def negInt (k : ℕ) : intRows 5 := fun i j =>
  if i = 0 then 3*aInt k + (if j = 0 then deltaInt k else -deltaInt k)
  else cenInt k i j

def hInt4 (k : ℕ) : digs 4 := fun i =>
  10*alphaInt k + (if i = Fin.last 3 then 3*betaInt k else -2*betaInt k)
def hInt5 (k : ℕ) : digs 5 := fun _ => alphaInt k - 240

theorem a_int (k : ℕ) : a k = (aInt k:ℝ)/1000000 := by
  simp only [a,aInt,RoughSchedule.read,Int.cast_natCast]

theorem delta_int (k : ℕ) : lowDelta k = (deltaInt k:ℝ)/1000000 := by
  rw [lowDelta,a_int,deltaInt]
  push_cast
  ring

theorem alpha_int (k : ℕ) : lowA k = (alphaInt k:ℝ)/100 := by
  simp only [lowA,alphaInt,Int.cast_natCast]

theorem beta_int (k : ℕ) : lowB k = (betaInt k:ℝ)/100/lowDelta k := by
  simp only [lowB,betaInt,lowDelta,Int.cast_natCast]

theorem tri_total (k : ℕ) (i : Fin 4) : ∑ j, triInt k i j = 2000000 := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ,triInt,deltaInt] <;> ring

theorem tri_scale (k : ℕ) :
    scaleRows (n:=3) 2000000 (triInt k) = triangleRows k := by
  funext i
  symm
  apply finish_completion
  · change (∑ j : Fin 4, (triInt k i j:ℝ)/(2000000:ℤ)) = 1
    rw [←sum_div,←Int.cast_sum,tri_total]
    norm_num
  intro j
  simp only [scaleRows,scaleVec,triInt,ite_eq_right (Fin.castSucc_ne_last _),
    a_int,delta_int,Int.cast_ite,Int.cast_add,Int.cast_mul,Int.cast_sub,
    Int.cast_zero,Int.cast_ofNat]
  split_ifs <;> ring

theorem triangle_opposite (k : ℕ) (i : Fin 4) :
    triangleRows k i (Fin.last 3) =
      if i = Fin.last 3 then 1-3*a k/2 else a k := by
  rw [←tri_scale,scaleRows,scaleVec,triInt,ite_eq_left rfl,a_int]
  split <;> push_cast <;> ring

theorem cen_scale (k : ℕ) :
    scaleRows (n:=4) 6000000 (cenInt k) = centralRows k := by
  funext i j
  rw [scaleRows,scaleVec,cenInt,centralRows,a_int,delta_int]
  split <;> push_cast <;> ring

theorem neg_scale (k : ℕ) :
    scaleRows (n:=4) 6000000 (negInt k) = negativeRows k := by
  funext i j
  by_cases hi : i = 0
  · subst i
    rw [scaleRows,scaleVec,negInt,ite_eq_left rfl,negativeRows,ite_eq_left rfl,
      centralRows,jump5,a_int,delta_int]
    by_cases hj : j = 0
    · subst j
      norm_num
      ring
    simp only [ite_eq_right hj,ite_eq_right (Ne.symm hj)]
    push_cast
    ring
  have he := congrFun (congrFun (cen_scale k) i) j
  simp only [scaleRows,scaleVec,negInt,ite_eq_right hi,negativeRows,add_zero]
  exact he

theorem tri_height (hl : 1 ≤ k) (hk : k ≤ 5) :
    scaleVec 1000 (hInt4 k) = triangleH k := by
  funext i
  have he : (5:ℝ)*a k-2 ≠ 0 := (lowDelta_pos hl hk).ne'
  rw [triangleH,lowFour,triangle_opposite,alpha_int,beta_int,lowDelta,scaleVec,hInt4]
  split <;> push_cast <;> field_simp <;> ring

theorem five_height (k : ℕ) :
    scaleVec 10 (hInt5 k) = fun _ => lowFive k := by
  funext i
  simp only [scaleVec,hInt5,lowFive,alpha_int,Int.cast_sub,Int.cast_ofNat]
  ring

#print axioms a_int
#print axioms delta_int
#print axioms alpha_int
#print axioms beta_int
#print axioms tri_total
#print axioms tri_scale
#print axioms triangle_opposite
#print axioms cen_scale
#print axioms neg_scale
#print axioms tri_height
#print axioms five_height
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §§9–10. Cross-multiplication of
the actual three parent tree prices and the frozen low rates. -/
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

variable {k : ℕ} {A B C : ℤ}

def div4 := treeDenom 4 8 (10^12) 1000
def div5 := treeDenom 5 8 (10^12) 10
def fourCheck (k : ℕ) (A : ℤ) : Prop :=
  deltaInt k ^ 3 * A * 10^14 ≤ 72 * 10^18 * div4 * (rate k 2:ℤ)
def fiveCheck (k : ℕ) (B C : ℤ) : Prop :=
  deltaInt k ^ 4 * (3*B+5*C) * 10^14 ≤
    2000000^4 * 2880 * 3 * div5 * (rate k 3:ℤ)

instance fourDec (k : ℕ) (A : ℤ) : Decidable (fourCheck k A) := by
  unfold fourCheck
  infer_instance

instance fiveDec (k : ℕ) (B C : ℤ) : Decidable (fiveCheck k B C) := by
  unfold fiveCheck
  infer_instance

theorem div4_pos : 0 < div4 := by decide +kernel
theorem div5_pos : 0 < div5 := by decide +kernel

theorem four_check (h : fourCheck k A) :
    capFour k ((A:ℝ)/div4) ≤ (rate k 2:ℝ) / 10^14 := by
  have hp : (0:ℝ) < div4 := by exact_mod_cast div4_pos
  have he : (deltaInt k:ℝ)^3 * A * 10^14 ≤ 72 * 10^18 * div4 * (rate k 2:ℝ) := by
    unfold fourCheck at h
    exact_mod_cast h
  rw [capFour,delta_int]
  field_simp
  linarith

theorem five_check (h : fiveCheck k B C) :
    capFive k ((B:ℝ)/div5) ((C:ℝ)/div5) ≤ (rate k 3:ℝ) / 10^14 := by
  have hp : (0:ℝ) < div5 := by exact_mod_cast div5_pos
  have he : (deltaInt k:ℝ)^4 * (3*(B:ℝ)+5*(C:ℝ)) * 10^14 ≤
      2000000^4 * 2880 * 3 * div5 * (rate k 3:ℝ) := by
    unfold fiveCheck at h
    exact_mod_cast h
  rw [capFive,delta_int]
  field_simp
  linarith

def testTri (t : MidPlan 4 8) (k : ℕ) :=
  treeNumer (10^12) t 2000000 (triInt k) (hInt4 k)
def testCen (t : MidPlan 5 8) (k : ℕ) :=
  treeNumer (10^12) t 6000000 (cenInt k) (hInt5 k)
def testNeg (t : MidPlan 5 8) (k : ℕ) :=
  treeNumer (10^12) t 6000000 (negInt k) (hInt5 k)

theorem low_from_int (hl : 1 ≤ k) (hk : k ≤ 5)
    {t₄ : MidPlan 4 8} {t₀ t₁ : MidPlan 5 8}
    (ht : testTri t₄ k = some A) (hc : testCen t₀ k = some B)
    (hn : testNeg t₁ k = some C) (hp : fourCheck k A) (hq : fiveCheck k B C) :
    LowTrees k := by
  unfold testTri at ht
  unfold testCen at hc
  unfold testNeg at hn
  have ha := run_tree (n:=3) (e:=1000) (by decide : (0:ℤ) < 10^12)
    (by decide : (0:ℤ) < 2000000) ht
  have hb := run_tree (n:=4) (e:=10) (by decide : (0:ℤ) < 10^12)
    (by decide : (0:ℤ) < 6000000) hc
  have hv := run_tree (n:=4) (e:=10) (by decide : (0:ℤ) < 10^12)
    (by decide : (0:ℤ) < 6000000) hn
  rw [tri_scale,tri_height hl hk] at ha
  rw [cen_scale,five_height] at hb
  rw [neg_scale,five_height] at hv
  exact ⟨_,_,_,ha,hb,hv,four_check hp,five_check hq⟩

#print axioms div4_pos
#print axioms div5_pos
#print axioms four_check
#print axioms five_check
#print axioms low_from_int
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §10. The three schedules of 255 midpoint cuts.
Generated by target168_gateaudit_low_emit.py. -/
namespace PrimeGap37.GateAuditSpectrum
noncomputable section

def planTri : MidPlan 4 8 :=
  (.node 0 1
    (.node 1 2
    (.node 0 2
    (.node 2 3
    (.node 1 3
    (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 1 2 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))
    (.node 1 2
    (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))
    (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))
    (.node 0 1
    (.node 1 3
    (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 2 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))
    (.node 0 3
    (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))))
    (.node 1 3
    (.node 0 2
    (.node 2 3
    (.node 0 3 (.node 1 3 (.node 2 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 1 2 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))
    (.node 0 3
    (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))))
    (.node 0 1
    (.node 1 2
    (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))
    (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))
    (.node 0 2
    (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))
    (.node 0 3 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))))
    (.node 0 2
    (.node 1 2
    (.node 2 3
    (.node 0 3
    (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))
    (.node 0 2
    (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))
    (.node 0 3 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))))
    (.node 0 1
    (.node 1 3
    (.node 0 3 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))
    (.node 0 3
    (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 2 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))))
    (.node 0 3
    (.node 1 2
    (.node 2 3
    (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 0 2 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf))))
    (.node 1 3
    (.node 2 3 (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 0 1 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))))
    (.node 0 1
    (.node 1 2
    (.node 0 2 (.node 2 3 (.node 1 3 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))
    (.node 1 3 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))
    (.node 0 2
    (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 3 .leaf .leaf)))
    (.node 0 3 (.node 1 2 (.node 2 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))))))

def planCen : MidPlan 5 8 :=
  (.node 0 1
    (.node 1 2
    (.node 2 3
    (.node 3 4
    (.node 0 4
    (.node 1 4 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 0 2 (.node 1 3 (.node 2 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 1 4 .leaf .leaf))))
    (.node 0 3
    (.node 1 3 (.node 2 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 0 2 (.node 1 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))))
    (.node 2 4
    (.node 0 4
    (.node 1 4 (.node 3 4 (.node 2 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 0 2 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 1 4 .leaf .leaf))))
    (.node 0 2
    (.node 1 2 (.node 2 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 3 (.node 3 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))
    (.node 0 3 (.node 0 4 (.node 1 3 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf))))))
    (.node 1 3
    (.node 3 4
    (.node 0 4
    (.node 1 4 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 2 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 0 3 (.node 2 3 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf))))
    (.node 0 3
    (.node 2 3 (.node 1 3 (.node 3 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 0 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 2 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)))))
    (.node 1 4
    (.node 0 4
    (.node 2 4 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)) (.node 0 2 (.node 3 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))
    (.node 2 4 (.node 3 4 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))
    (.node 0 1
    (.node 1 2 (.node 2 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 3 (.node 3 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))
    (.node 0 2 (.node 2 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))))))
    (.node 0 2
    (.node 2 3
    (.node 3 4
    (.node 0 4
    (.node 1 4 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 1 2 .leaf .leaf)) (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))
    (.node 0 3 (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 2 (.node 2 4 .leaf .leaf) (.node 1 4 .leaf .leaf))))
    (.node 0 3
    (.node 1 3 (.node 2 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 2 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))
    (.node 0 4 (.node 1 2 (.node 1 4 .leaf .leaf) (.node 1 4 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 1 3 .leaf .leaf)))))
    (.node 2 4
    (.node 0 4
    (.node 1 4 (.node 3 4 (.node 2 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 2 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))
    (.node 1 2 (.node 3 4 (.node 0 2 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 3 4 .leaf .leaf) (.node 1 4 .leaf .leaf))))
    (.node 1 2
    (.node 0 2 (.node 2 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 4 .leaf .leaf)))
    (.node 1 3 (.node 0 3 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 4 (.node 0 4 .leaf .leaf) (.node 0 1 .leaf .leaf))))))
    (.node 0 3
    (.node 3 4
    (.node 0 4
    (.node 1 4 (.node 2 4 (.node 3 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf))))
    (.node 1 3
    (.node 2 3 (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 2 4 (.node 0 4 .leaf .leaf) (.node 1 2 .leaf .leaf)))
    (.node 1 4 (.node 2 4 (.node 0 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 2 3 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)))))
    (.node 0 4
    (.node 1 4
    (.node 2 4 (.node 3 4 (.node 0 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 1 2 (.node 3 4 .leaf .leaf) (.node 1 3 .leaf .leaf)))
    (.node 2 4 (.node 3 4 (.node 0 1 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 2 .leaf .leaf))))
    (.node 0 1
    (.node 1 2 (.node 2 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 1 3 (.node 3 4 .leaf .leaf) (.node 1 4 .leaf .leaf)))
    (.node 0 2 (.node 2 3 (.node 3 4 .leaf .leaf) (.node 2 4 .leaf .leaf)) (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 4 .leaf .leaf))))))))

def planNeg : MidPlan 5 8 :=
  (.node 1 2
    (.node 2 3
    (.node 3 4
    (.node 1 4
    (.node 2 4
    (.node 0 4 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))
    (.node 1 3
    (.node 2 4 (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 2 4 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))
    (.node 1 3
    (.node 0 3
    (.node 2 3 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 2 4 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))
    (.node 1 4
    (.node 2 4 (.node 0 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))
    (.node 1 2 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))))
    (.node 2 4
    (.node 1 4
    (.node 3 4
    (.node 0 4 (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 1 3 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 3 .leaf .leaf) (.node 0 1 .leaf .leaf))))
    (.node 3 4
    (.node 1 2 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))))
    (.node 0 2
    (.node 1 2
    (.node 2 3 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 1 3 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf))))
    (.node 1 3
    (.node 3 4 (.node 0 4 (.node 1 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 1 4 (.node 0 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))))))
    (.node 1 3
    (.node 3 4
    (.node 1 4
    (.node 2 4
    (.node 0 4 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 2 3 (.node 0 3 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf))))
    (.node 2 3
    (.node 1 3 (.node 0 3 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 3 .leaf .leaf)))
    (.node 2 4 (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 4 .leaf .leaf)) (.node 1 2 (.node 0 2 .leaf .leaf) (.node 0 1 .leaf .leaf)))))
    (.node 2 3
    (.node 0 3
    (.node 1 3 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)))
    (.node 1 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))
    (.node 2 4
    (.node 1 4 (.node 0 4 (.node 3 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf)))
    (.node 1 2 (.node 0 2 (.node 2 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf))))))
    (.node 1 4
    (.node 2 4
    (.node 3 4
    (.node 0 4 (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 2 3 (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf))))
    (.node 3 4
    (.node 1 2 (.node 0 2 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf)) (.node 0 1 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 1 2 (.node 2 3 (.node 0 3 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 1 3 (.node 0 3 .leaf .leaf) (.node 0 1 .leaf .leaf)))))
    (.node 0 1
    (.node 1 2
    (.node 2 3 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 1 3 .leaf .leaf)) (.node 2 4 (.node 1 4 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 1 3 (.node 3 4 (.node 1 4 .leaf .leaf) (.node 2 3 .leaf .leaf)) (.node 1 4 (.node 2 4 .leaf .leaf) (.node 0 1 .leaf .leaf))))
    (.node 2 3
    (.node 3 4 (.node 0 4 (.node 2 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 3 (.node 1 3 .leaf .leaf) (.node 0 2 .leaf .leaf)))
    (.node 2 4 (.node 0 4 (.node 3 4 .leaf .leaf) (.node 0 2 .leaf .leaf)) (.node 0 2 (.node 1 2 .leaf .leaf) (.node 0 3 .leaf .leaf))))))))


end
end PrimeGap37.GateAuditSpectrum

end
