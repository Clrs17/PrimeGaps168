import Target168PreUXResidual
import Target168PreUXHeight

/-! Precision precedes the choice of cells. The two endpoints and
the repeated-prime pair marker use the same resolution. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert.Box (Owner)
open GateAuditCenter (Test)
variable {x j k : ℕ} {T : Test}

def resolution (e x : ℕ) := ⌈Real.log x^(e+2)⌉₊
def precision (e : ℕ) := (e+4)*3

theorem resolution_ge (e x : ℕ) : Real.log x^(e+2) ≤ resolution e x := Nat.le_ceil _

theorem resolution_size (e : ℕ) (hl : 12 ≤ Real.log x) :
    12 ≤ resolution e x ∧ (cap (resolution e x) x:ℝ) ≤ Real.log x^(e+4) := by
  let L := Real.log x
  let P := L^(e+2)
  have h12 : 12 ≤ L := hl
  have h1 : 1 ≤ L := by linarith
  have hL : L ≤ P := by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ e+2 by omega)
  have hP : 12 ≤ P := h12.trans hL
  have hr : (resolution e x:ℝ) ≤ P + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ P)).le
  have hx : (x:ℝ) ≠ 0 := by
    intro h
    rw [h,Real.log_zero] at hl
    norm_num at hl
  have h2 : Real.log (2*(x:ℝ)) ≤ L+1 := by
    rw [Real.log_mul (by norm_num) hx]
    unfold L
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h0 : 0 ≤ Real.log (2*(x:ℝ)) := by
    rw [Real.log_mul (by norm_num) hx]
    exact add_nonneg (Real.log_nonneg (by norm_num)) (by linarith)
  constructor
  · exact_mod_cast (hP.trans (resolution_ge e x))
  rw [cap]
  push_cast
  have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (resolution e x)) h0)
  refine (add_le_add (add_le_add_left hr _) (hf.trans (mul_le_mul hr h2 h0
    (by linarith)))).trans ?_
  rw [show e+4=e+2+2 by omega,pow_add]
  change P + 1 + 2 + (P+1)*(L+1) ≤ P*L^2
  nlinarith [mul_nonneg (by linarith : 0 ≤ P-1) (by linarith : 0 ≤ L),
    mul_nonneg (by linarith : 0 ≤ P) (by nlinarith : 0 ≤ L^2-2*L-6)]

theorem panel_size (hl : ExtY.Legal T j k) (i : Owner) (e : ℕ) :
    ∀ᶠ x : ℕ in atTop, 12 ≤ resolution e x ∧
      ((allKeys T i x (resolution e x)).card:ℝ) ≤ Real.log x ^ precision e := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 12),eventually_ge_atTop 1] with x hlog hx
  have h := resolution_size (x:=x) e hlog
  have hc := key_count i (head T x) (target T x) (resolution e x) (cutoff_range hl hx).2.2
  refine ⟨h.1,?_⟩
  rw [precision,pow_mul]
  exact le_trans (by exact_mod_cast hc) (pow_le_pow_left₀ (Nat.cast_nonneg _) h.2 _)

#print axioms resolution_ge
#print axioms resolution_size
#print axioms panel_size
end PrimeGap37.PreUX
