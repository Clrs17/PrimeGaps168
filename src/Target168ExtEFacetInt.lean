import Target168ExtEClosed
/-! Private copy of the drafted geometry modules, moved into
PrimeGap37.ExtE so that the original PrimeGap37.GateAuditSpectrum
declarations can be loaded alongside this package. Definitions and
theorems are unchanged; only the namespace line differs.
Source: formal/Target168GateAuditSpectrumFacetInt.lean, formal/Target168GateAuditSpectrumFacetDual.lean
-/ 
section


/-! target168_gateaudit_price.md §15. Two integer products suffice
to certify the inverse coordinates without any matrix-inversion trust. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)


variable {d e : ℤ} {Z L : intRows (n+1)}

def FacetCheck (d e : ℤ) (Z L : intRows (n+1)) : Prop :=
  0 < d ∧ 0 < e ∧ (∀ i, ∑ j, Z i j = d) ∧
    (∀ i j, (∑ r, L i r * Z j r) = if j = i then e*d else 0) ∧
    (∀ i j, (∑ r, L r i * Z r j) = if i = j then e*d else 0)

instance facetDec (d e : ℤ) (Z L : intRows (n+1)) : Decidable (FacetCheck d e Z L) := by
  unfold FacetCheck
  infer_instance

theorem plane_int (l z : digs (n+1)) (d e : ℤ) :
    plane (scaleVec e l) (scaleVec d z) =
      ((∑ i, l i * z i : ℤ):ℝ)/(e*d:ℤ) := by
  simp only [plane,scaleVec,div_mul_div_comm,←sum_div,Int.cast_sum,Int.cast_mul]

theorem scale_int_unit (hd : 0 < d) (hz : ∀ i, ∑ j, Z i j = d) :
    normalized (scaleRows d Z) := by
  intro i
  simp only [scaleRows,scaleVec,←sum_div,←Int.cast_sum,hz]
  exact div_self (by exact_mod_cast hd.ne')

theorem check_ratio (hd : 0 < d) (he : 0 < e) (i j : Fin (n+1)) :
    ((if i = j then e*d else 0:ℤ):ℝ) / (e*d:ℤ) = if i = j then 1 else 0 := by
  split
  · exact div_self (by exact_mod_cast (mul_pos he hd).ne')
  simp

def asFacetCell (h : FacetCheck d e Z L) : FacetCell n where
  v := scaleRows d Z
  l := scaleRows e L
  norm := scale_int_unit h.1 h.2.2.1
  check := by
    intro i j
    rw [scaleRows,scaleRows,plane_int,h.2.2.2.1]
    exact check_ratio h.1 h.2.1 j i
  back := by
    intro i j
    have he : (∑ r, scaleRows e L r i * scaleRows d Z r j) =
        ((∑ r, L r i * Z r j:ℤ):ℝ) / (e*d:ℤ) := by
      simp only [scaleRows,scaleVec,div_mul_div_comm,←sum_div,Int.cast_sum,Int.cast_mul]
    rw [he,h.2.2.2.2]
    exact check_ratio h.1 h.2.1 i j

theorem facet_sign {u : digs (n+1)} {f : ℤ} (hf : 0 < f)
    (h : FacetCheck d e Z L) (i : Fin (n+1)) :
    loc (asFacetCell h) (scaleVec f u) i < 0 ↔ (∑ r, L i r * u r) < 0 := by
  change plane (scaleVec e (L i)) (scaleVec f u) < 0 ↔ _
  have hpos : (0:ℝ) < ((e*f:ℤ):ℝ) := by exact_mod_cast mul_pos h.2.1 hf
  rw [plane_int]
  constructor
  · intro hh
    by_contra hge
    have hge2 : (0:ℝ) ≤ ((∑ r, L i r * u r : ℤ):ℝ) := by exact_mod_cast (not_lt.mp hge)
    have hnn : 0 ≤ ((∑ r, L i r * u r : ℤ):ℝ) / ((e*f:ℤ):ℝ) := div_nonneg hge2 hpos.le
    linarith
  · intro hh
    exact div_neg_of_neg_of_pos (by exact_mod_cast hh) hpos

#print axioms plane_int
#print axioms scale_int_unit
#print axioms check_ratio
#print axioms facet_sign
end
end PrimeGap37.ExtE

end
section


/-! target168_gateaudit_price.md §15. Certify an entire empty
partial-rank branch by a nonnegative integer combination of its walls. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.ExtE
open PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)


variable {m : ℕ}
def wallsOf (H : Fin m → digs (n+1)) : Set (cube (n+1)) :=
  Set.range fun q => fun j => (H q j : ℝ)
def DualCheck (H : Fin m → digs (n+1)) (p : digs m) :=
  (∀ q, 0 ≤ p q) ∧ (∃ q, 0 < p q) ∧ (∀ j, ∑ q, p q * H q j ≤ 0)

instance dualDec (H : Fin m → digs (n+1)) (p : digs m) : Decidable (DualCheck H p) := by
  unfold DualCheck
  infer_instance

theorem dual_empty {H : Fin m → digs (n+1)} {p : digs m} (h : DualCheck H p)
    {z : cube (n+1)} (hz : ∀ j, 0 ≤ z j) : ¬openRoom (wallsOf H) z := by
  intro he
  have hpos (q : Fin m) : 0 < ∑ j, (H q j:ℝ) * z j :=
    he _ ⟨q,rfl⟩
  have hall : 0 < ∑ q, (p q:ℝ)*(∑ j, (H q j:ℝ)*z j) := by
    apply sum_pos'
    · exact fun q _ => mul_nonneg (by exact_mod_cast h.1 q) (hpos q).le
    obtain ⟨q,hq⟩ := h.2.1
    exact ⟨q,mem_univ _,mul_pos (by exact_mod_cast hq) (hpos q)⟩
  simp only [mul_sum,←mul_assoc] at hall
  rw [sum_comm] at hall
  apply hall.not_ge
  apply sum_nonpos
  intro j _
  rw [←sum_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h.2.2 j) (hz j)

theorem wall_eval {H : Fin m → digs (n+1)} (d : ℤ)
    (Z : digs (n+1)) (q : Fin m) :
    plane (fun j => (H q j:ℝ)) (scaleVec d Z) =
      ((∑ j, H q j * Z j : ℤ):ℝ)/d := by
  simp only [plane,scaleVec,←mul_div_assoc,←sum_div,Int.cast_sum,Int.cast_mul]

theorem weak_room_int {H : Fin m → digs (n+1)} {d : ℤ} (hd : 0 < d)
    (Z : digs (n+1)) (h : ∀ q, 0 ≤ ∑ j, H q j * Z j) :
    weakRoom (wallsOf H) (scaleVec d Z) := by
  rintro u ⟨q,rfl⟩
  rw [wall_eval (H:=H) d _ _]
  exact div_nonneg (by exact_mod_cast h q) (by exact_mod_cast hd.le)

#print axioms dual_empty
#print axioms wall_eval
#print axioms weak_room_int
end
end PrimeGap37.ExtE

end
