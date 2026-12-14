import Target168ExtYMain
import Target168ExtPCenters
import Target168ExtQ

/-! rough_inverse §§1–3. All legal columns, on exactly the Y interval. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert ExtY GateAuditCenter
open Helmert.Box (Owner)

def column (T : Test) (x : ℕ) (j : Fin 4) (m : ℕ) : ℝ :=
  match T with
  | .single (k+1) =>
    ![ExtQ.inversionNet (k+1) x m, ExtQ.markNet (k+1) x m,
      ExtQ.threeNet (k+1) x m, 0] j
  | _ => ![ExtP.u1R T x m, ExtP.u2R T x m, ExtP.r3R T x m, ExtP.middleR T x m] j

theorem legal_columns {T : Test} {j k x m : ℕ} (h : Legal T j k)
    (hx : 32768 ≤ x) (i : Owner) (hm : m ∈ interval i x) :
    label T x m = ∑ z, column T x z m := by
  have hs := Local.shift_bound i
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  have hl' : x ≤ m := by omega
  have hu' : m ≤ 2*x := by omega
  rw [Fin.sum_univ_four]
  cases T with
  | inner a d =>
    change label _ x m = ExtP.u1R (.inner a d) x m + ExtP.u2R (.inner a d) x m +
      ExtP.r3R (.inner a d) x m + ExtP.middleR (.inner a d) x m
    exact ExtP.label_identity _ ⟨h.2.2.1,h.2.2.2.1⟩ hx hl' hu'
  | last a =>
    exact ExtP.label_identity (.last a) h.2.2.2 hx hl' hu'
  | single a =>
    cases a with
    | zero => exact ExtP.label_identity (.single 0) rfl hx hl' hu'
    | succ a =>
      have hh : a+1 < 18 := h.2.2.2.1
      have hv := ExtQ.label_net_columns (Nat.succ_pos a) hh hx hl' (by exact_mod_cast hu')
      exact hv.trans (add_zero _).symm

/-- Zero extension before freezing the convolution. In particular any mass
leaving the physical interval is paid by the two-centre residual. -/
def original (T : Test) (i : Owner) (x m : ℕ) : ℝ :=
  if m ∈ interval i x then label T x m else 0

theorem original_split {T : Test} {j k x : ℕ} (h : Legal T j k)
    (hx : 32768 ≤ x) (i : Owner) (m : ℕ) :
    original T i x m =
      ∑ z, if m ∈ interval i x then column T x z m else 0 := by
  by_cases hm : m ∈ interval i x
  · simpa only [original, ite_eq_left hm] using legal_columns h hx i hm
  · simp [original,hm]

#print axioms legal_columns
#print axioms original_split
end PrimeGap37.PreX
end
