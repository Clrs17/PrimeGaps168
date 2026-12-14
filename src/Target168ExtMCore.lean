import Target168ExtDHigh

/-! target168_gateaudit_price.md §§5, 11–12. Shared algebra for the
original high parent simplices and their integer midpoint trees. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtM
noncomputable section
open PrimeGap37.GateAuditSpectrum
open Finset

variable {n depth : ℕ} {P d e c detZ : ℤ} {Z : intRows (n+1)} {units : ℕ}

theorem normalized_of_rows {d : ℤ} {Z : intRows (n+1)} (hd : 0 < d)
    (hz : ∀ i, ∑ j, Z i j = d) : normalized (scaleRows d Z) := by
  intro i
  simp only [scaleRows, scaleVec, ←sum_div, ←Int.cast_sum, hz]
  exact div_self (by exact_mod_cast hd.ne')

theorem tree_denom_pos (hp : 0 < P) (he : 0 < e) :
    0 < treeDenom (n+1) depth P e := by
  unfold treeDenom cubicDenom
  positivity

theorem parent_price (hd : 0 < d) (hp : 0 < P) (he : 0 < e)
    (hn : normalized (scaleRows d Z))
    (hdet : (fullMatrix (scaleRows d Z)).det = (detZ:ℝ) / (d^(n+1):ℤ))
    (hc : |detZ| * c * 10^14 ≤
      d^(n+1) * (n.factorial:ℤ) * treeDenom (n+1) depth P e * (units:ℤ)) :
    jac (scaleRows d Z) *
        (normVol n * ((c:ℝ) / treeDenom (n+1) depth P e)) ≤
      (units:ℝ) / 10^14 := by
  have hdd : (0:ℝ) < ((d^(n+1):ℤ):ℝ) := by
    exact_mod_cast pow_pos hd (n+1)
  have hden : (0:ℝ) < (treeDenom (n+1) depth P e:ℤ) := by
    exact_mod_cast tree_denom_pos (n:=n) (depth:=depth) hp he
  have hfact : (0:ℝ) < (n.factorial:ℝ) := by positivity
  have hc' : (|(detZ:ℝ)|) * (c:ℝ) * 10^14 ≤
      ((d^(n+1):ℤ):ℝ) * (n.factorial:ℝ) *
        (treeDenom (n+1) depth P e:ℤ) * (units:ℝ) := by
    exact_mod_cast hc
  rw [jac_full hn, hdet, abs_div, abs_of_pos hdd, normVol]
  rw [show (|(detZ:ℝ)| / ((d^(n+1):ℤ):ℝ)) *
        ((1 / (n.factorial:ℝ)) * ((c:ℝ) / (treeDenom (n+1) depth P e:ℤ))) =
      (|(detZ:ℝ)| * (c:ℝ)) /
        (((d^(n+1):ℤ):ℝ) * (n.factorial:ℝ) * (treeDenom (n+1) depth P e:ℤ)) by ring]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 10^14)).mpr
  convert hc' using 1
  ring

#print axioms normalized_of_rows
#print axioms tree_denom_pos
#print axioms parent_price
end
end PrimeGap37.ExtM
