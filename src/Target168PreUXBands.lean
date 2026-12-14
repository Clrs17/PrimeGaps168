import Target168PreUXEdges
import Target168PreUXMass
import Target168PreWindow

/-! The only spill of the complete crossing family is charged twice,
at the two physical endpoints. Neither estimate depends on the key count. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert ExtY GateAuditFrozen RoughChoice UnifiedError PreX
open Helmert.Box (Owner)
open Harmonic (shift)
open GateAuditCenter (Test)
variable {x R n m j k : ℕ} {i : Owner} {T : Test} {F : ℕ → ℝ} {Z B : ℝ}

def band (i : Owner) (x R : ℕ) (hi : Bool) : Finset ℕ :=
  (Icc 1 (3*x)).filter fun n =>
    if hi then 2*x-168 + shift i < n ∧ (n:ℝ) - ((2*x-168 + shift i : ℕ):ℝ) ≤ 12/(R:ℝ)*x
    else n < x + shift i ∧ ((x + shift i : ℕ):ℝ) - n ≤ 12/(R:ℝ)*x

theorem band_span (hi : Bool) (hn : n ∈ band i x R hi) (hm : m ∈ band i x R hi) :
    (n:ℝ)-m ≤ 12/(R:ℝ)*x := by
  have h1 := (mem_filter.mp hn).2
  have h2 := (mem_filter.mp hm).2
  cases hi <;> simp only [Bool.false_eq_true,↓reduceIte] at h1 h2
  · have hu : (n:ℝ) < ((x + shift i : ℕ):ℝ) := by exact_mod_cast h1.1
    linarith [h2.2]
  have hl : ((2*x-168 + shift i : ℕ):ℝ) < m := by exact_mod_cast h2.1
  linarith [h1.2]

def spill (i : Owner) (x R : ℕ) (F : ℕ → ℝ) (Z B : ℝ) (n : ℕ) : ℝ :=
  -(∑ b ∈ keys i x R F Z B, value x R F Z B b n)

theorem spill_support (hx : 168 ≤ x) (hR : 4 ≤ R)
    (hn : n ∈ Icc 1 (3*x)) (ho : n ∉ interval i x)
    (hf : spill i x R F Z B n ≠ 0) : n ∈ band i x R false ∨ n ∈ band i x R true := by
  obtain ⟨b,hb,h⟩ := exists_ne_zero_of_sum_ne_zero (neg_ne_zero.mp hf)
  obtain ⟨m,hm,hs⟩ := box_overhang (G:=frozenAfter Z R (decode b).1)
    hR hx (decoded hb).2 h
  have h1 : ((x + shift i : ℕ):ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
  have h2 : (m:ℝ) ≤ ((2*x-168 + shift i : ℕ):ℝ) := by exact_mod_cast (mem_Icc.mp hm).2
  rw [interval,mem_Icc] at ho
  simp only [band,mem_filter,hn,true_and,Bool.false_eq_true,↓reduceIte]
  by_cases hlo : n < x+shift i
  · exact Or.inl ⟨hlo,by linarith [(abs_le.mp hs).1]⟩
  exact Or.inr ⟨by omega,by linarith [(abs_le.mp hs).2]⟩

theorem spill_paid (T : Test) (i : Owner) (j k : ℕ)
    (hl : Legal T j k) (r b A : ℕ) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x (r+3) b K → 1 ≤ Real.log x →
    ∀ (R : ℕ), Real.log x^(degree (r+3) b A+2) ≤ R → ∀ (F : ℕ → ℝ),
    (∀ d ∈ Icc 1 (3*x), |F d| ≤ divisorWeight r (Real.log x) d) →
    ∀ (Z B : ℝ) (hi : Bool) (ω : Colour x (Mass.W H x) i) (a : ℕ),
    Projects (root x) ω a →
    (∑ q ∈ moduli i j k x, weight q * absoluteError (band i x R hi)
      (spill i x R F Z B) q a) ≤ x/(Real.log x)^A := by
  filter_upwards [window_paid T i j k hl (r+3) b A K hk 12 (by norm_num)] with x hw
  intro hp hlog R hR F hF Z B hi ω a ha
  refine hw hp _ _ (filter_subset _ _) ?_ ?_ ω a ha
  · intro n hn
    have h := mem_Icc.mp (mem_filter.mp hn).1
    rw [spill,abs_neg]
    exact family_divisor hlog h.1 (fun d hd =>
      hF d (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd h.1,(Nat.le_of_dvd h.1 hd).trans h.2⟩)) Z B R i
  intro n hn m hm
  refine (band_span hi hn hm).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hl' := zero_lt_one.trans_le hlog
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    ((pow_le_pow_right₀ hlog (Nat.le_succ _)).trans hR)

#print axioms band_span
#print axioms spill_support
#print axioms spill_paid
end PrimeGap37.PreUX
