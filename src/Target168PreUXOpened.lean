import Target168PreUXTriple
import Target168PreUXPTriple
import Target168PreUXAnchors

/-! Evaluate both P and Q tricolour terms on the same two-level
anchor rule; substitutions occur before taking the discrepancy. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open RoughLabel (a lam)
open GateAuditCenter (Test)
open ExtP (Three labelProd)
variable {x m R u v w k : ℕ} {S : Finset ℕ} {X : Three}

def pOpened (T : Test) (x R m : ℕ) :=
  (∑ z ∈ pDomain x m, opened x R (labelProd z.1) 0.4 0.2 (z.2 0) (z.2 1) (z.2 2) *
      pSlot T x z.1 z.2) / (Nat.factorial 3 : ℝ)
def qOpened (k x R : ℕ) := triple fun u v w =>
  opened x R 1 (a k) (lam k) u v w * qColour k x u v w

theorem p_gate (hx : 1 < x) (hs : Squarefree m) (hS : S ⊆ m.primeFactors)
    (hu : 0 < u) (he : wt x u + mass x S < 0.4) :
    (labelProd S:ℝ)*u < (x:ℝ)^(0.4:ℝ) := by
  have hss : Squarefree (labelProd S) := sq_div hs (ExtQ.factorProduct_dvd hs hS)
  have hh : (labelProd S).primeFactors = S := ExtQ.factorProduct_primeFactors hS
  have hl := RoughInner.actual_mass (x:=(x:ℝ)) hss
  rw [hh] at hl
  have h1 : (1:ℝ) < x := by exact_mod_cast hx
  have hp : (0:ℝ) < labelProd S := by exact_mod_cast (Nat.pos_of_ne_zero hss.ne_zero)
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  rw [← Real.logb_lt_iff_lt_rpow h1 (mul_pos hp hu'),Real.logb,
    Real.log_mul hp.ne' hu'.ne',add_div]
  rw [wt,hl] at he
  linarith

theorem p_opened_eq (T : Test) (R : ℕ) (hx : 1 < x) (hu : m ≤ 2*x)
    (hm : ExtP.admissible x m) :
    ExtP.r3R T x m = pOpened T x R m := by
  rw [p_three T hx hm,pThree,pOpened]
  apply congrArg (· / (Nat.factorial 3 : ℝ))
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨ha,hb,_,hd⟩ := mem_filter.mp hz
  have hj := hb.1
  have hp : labelProd z.1 ∈ Icc 1 (2*x) := mem_Icc.mpr ⟨ExtQ.factorProduct_pos hj,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hm.1.ne_zero)
      (ExtQ.factorProduct_dvd hm.1 hj)).trans hu⟩
  have hX (j : Fin 3) : z.2 j ∈ Icc 1 (2*x) := mem_Icc.mpr
    ⟨(hd j).1.le,(mem_Icc.mp (Fintype.mem_piFinset.mp (mem_product.mp ha).2 j)).2.trans hu⟩
  have hg (j : Fin 3) := p_gate hx hm.1 hj (show 0 < z.2 j by exact (mem_Icc.mp (hX j)).1)
    (hd j).2
  have he (t : ℕ) : pPhi x t = finePhi x 0.2 t := by simp [pPhi,ExtP.Phi,finePhi]
  rw [Fin.prod_univ_three,he,he,he]
  exact congrArg (· * pSlot T x z.1 z.2)
    (opened_exact (l:=0.2) hx R hp (hX 0) (hX 1) (hX 2) (hg 0) (hg 1) (hg 2))

theorem q_gate (hx : 1 < x) (hu : 0 < u) (he : wt x u < a k) :
    ((1:ℕ):ℝ)*u < (x:ℝ)^a k := by
  rw [Nat.cast_one,one_mul]
  exact (Real.logb_lt_iff_lt_rpow (by exact_mod_cast hx : (1:ℝ) < x)
    (by exact_mod_cast hu : (0:ℝ) < u)).mp he

theorem q_opened_eq (k R : ℕ) (hx : 1 < x) (hu : m ≤ 2*x) :
    qThree k x m = qOpened k x R m := by
  unfold qThree qOpened triple
  refine sum_congr rfl fun u h₁ => sum_congr rfl fun v h₂ => ?_
  have h1 : u ∈ Icc 1 (2*x) := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h₁,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h₁).2)
      (Nat.mem_divisors.mp h₁).1).trans hu⟩
  have h2 : v ∈ Icc 1 (2*x) := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h₂,
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h₂).2)
      (Nat.mem_divisors.mp h₂).1).trans (Nat.div_le_self _ _)).trans hu⟩
  have h3 : m/u/v ∈ Icc 1 (2*x) := mem_Icc.mpr ⟨Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h₂).2)
      (Nat.mem_divisors.mp h₂).1) (Nat.pos_of_mem_divisors h₂),
    ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)).trans hu⟩
  by_cases hz : qColour k x u v (m/u/v) = 0
  · simp [hz]
  have g1 : wt x u < a k := by
    by_contra h; exact hz (ite_eq_right fun hu => h hu.2.2.2.1)
  have g2 : wt x v < a k := by
    by_contra h; exact hz (ite_eq_right fun hv => h hv.2.2.2.2.1)
  have g3 : wt x (m/u/v) < a k := by
    by_contra h; exact hz (ite_eq_right fun hw => h hw.2.2.2.2.2.1)
  exact congrArg (· * qColour k x u v (m/u/v))
    (opened_exact (l:=lam k) hx R (mem_Icc.mpr ⟨le_rfl,by omega⟩ : 1 ∈ Icc 1 (2*x))
      h1 h2 h3 (q_gate hx (mem_Icc.mp h1).1 g1)
      (q_gate hx (mem_Icc.mp h2).1 g2) (q_gate hx (mem_Icc.mp h3).1 g3))

#print axioms p_gate
#print axioms p_opened_eq
#print axioms q_opened_eq
end PrimeGap37.PreUX
