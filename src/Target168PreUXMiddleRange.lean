import Target168PreUXRemaining
import Target168PreUXHeight

/-! Read middle rows directly at the scheduled height, on actual
complementary divisors. No implicit restriction on the auxiliary modulus. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open RoughInner (wt mass)
open Helmert.Box (Owner)
variable {T : Test} {j k x m d e : ℕ} {i : Owner}

def middleK (T : Test) (x : ℕ) : Finset ℕ → ℝ :=
  match T with
  | .single (k+1) => qMiddleWeight (k+1) x
  | _ => pMiddleWeight T x

def middleEntry (T : Test) (x : ℕ) := middleSlot x (height T) (middleK T x)

theorem middleK_rough (hl : ExtY.Legal T j k) {F : Finset ℕ} (h : middleK T x F ≠ 0) :
    ∀ p ∈ F, (0.089:ℝ) < wt x p := by
  have hp (U : Test) (h0 : pMiddleWeight U x F ≠ 0) :
      ∀ p ∈ F, (0.089:ℝ) < wt x p := by
    by_contra he
    exact h0 (by simp [pMiddleWeight,he])
  cases T with
  | inner => exact hp _ h
  | last => exact hp _ h
  | single t =>
    cases t with
    | zero => exact hp _ h
    | succ t =>
      have ha : t+1 < 18 := hl.2.2.2.1
      have hb : ∀ p ∈ F, RoughLabel.lam (t+1) ≤ wt x p := by
        by_contra he
        exact h (by simp [middleK,qMiddleWeight,he])
      exact fun p hp => (RoughLabel.lambda_large ha).trans_le (hb p hp)

theorem middle_live (hl : ExtY.Legal T j k) (hx : 1 < x) (hd : d ∈ m.divisors)
    (hu : m ≤ 3*x) (h : middleEntry T x d (m/d) ≠ 0) :
    GateAuditSel.many x m ∧ target T x ≤ d ∧ target T x ≤ (m/d:ℕ) := by
  have hm := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have hd1 := Nat.pos_of_mem_divisors hd
  have he1 := Nat.div_pos (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1) hd1
  unfold middleEntry middleSlot at h
  simp only [complement_set hd] at h
  split at h
  next hh =>
    have hf : middleK T x m.primeFactors ≠ 0 := fun he => h (by rw [he,mul_zero])
    have hx1 : (1:ℝ) < x := by exact_mod_cast hx
    exact ⟨⟨hm,hu,(ExtP.strict_rough_iff hx).mpr (middleK_rough hl hf)⟩,
      (Real.le_logb_iff_rpow_le hx1 (by positivity : (0:ℝ) < d)).mp hh.1,
      (Real.le_logb_iff_rpow_le hx1 (by positivity : (0:ℝ) < (m/d:ℕ))).mp hh.2⟩
  exact (h rfl).elim

theorem middle_scale (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ m ∈ ExtY.interval i x, ∀ d ∈ m.divisors,
      middleEntry T x d (m/d) ≠ 0 →
      m.primeFactors.card ≤ 11 ∧ target T x ≤ d ∧ target T x ≤ (m/d:ℕ) ∧
      x ≤ d * (m/d) ∧ d * (m/d) ≤ 2*x := by
  filter_upwards [GateAuditSel.card_eventually,eventually_ge_atTop 32768] with x hc hx
  intro m hm d hd h
  obtain ⟨ha,hb⟩ := window_bounds hm (by omega)
  obtain ⟨he,h1,h2⟩ := middle_live hl (by omega) hd (by omega) h
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  exact ⟨hc _ he,h1,h2,ha,hb⟩

#print axioms middleK_rough
#print axioms middle_live
#print axioms middle_scale
end PrimeGap37.PreUX
