import Target168PreUXRepeated
import Target168PreUXFacePrice
import Target168PreUXBands

/-! Two end windows and the nonsquarefree piece of the actual
middle columns. The modulus weight and both centres are retained. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert GateAuditFrozen RoughChoice UnifiedError
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open Harmonic (shift)
open PreX (ProgressionMoment moduli weight divisorWeight degree)
variable {T : Test} {i : Owner} {x R m n j k : ℕ}

def midBad (T : Test) (i : Owner) (x R m : ℕ) :=
  if Squarefree m then 0 else -midGroup T i x R m

theorem mid_bad_paid (hl : ExtY.Legal T j k) (i : Owner) (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ),
    ExtY.Projects (root x) ω a → ∀ R : ℕ,
    (∑ q ∈ moduli i j k x, weight q *
      absoluteError (ExtY.interval i x) (midBad T i x R) q a) ≤ x/(Real.log x)^A := by
  let C := 1+|144*(2*middleCap T)|
  filter_upwards [rough_repeated_paid T i j k hl A 1 C (by unfold C; positivity),
    mid_group_bound hl i,eventually_ge_atTop 168] with x hp h hx
  intro ω a ha R
  have hs : ExtY.interval i x ⊆ Icc 1 (3*x) := by
    intro m hm
    obtain ⟨h1,h2⟩ := window_bounds hm hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  refine hp ω a ha _ _ hs ?_ ?_
  · intro m _
    rw [midBad,pow_one]
    split
    · rw [abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (by unfold C; positivity)
    rw [abs_neg]
    exact (h R m).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) (Nat.cast_nonneg _))
  intro m _ hm
  rw [midBad] at hm
  split at hm
  · exact (hm rfl).elim
  next hh =>
    rw [mid_flat] at hm
    obtain ⟨d,hd,hu⟩ := exists_ne_zero_of_sum_ne_zero (neg_ne_zero.mp hm)
    obtain ⟨s,_,hv⟩ := exists_ne_zero_of_sum_ne_zero hu
    exact ⟨kw_rough hd (left_ne_zero_of_mul hv),hh⟩

theorem middle_overhang (hx : 168 ≤ x) (hR : 4 ≤ R) (hn : n ∈ Icc 1 (3*x))
    (ho : n ∉ ExtY.interval i x) (hf : midGroup T i x R n ≠ 0) :
    n ∈ band i x R false ∨ n ∈ band i x R true := by
  obtain ⟨s,hs,h⟩ := exists_ne_zero_of_sum_ne_zero hf
  obtain ⟨m,d,⟨hm,_,hd,h1,h2,_⟩,_⟩ := live_witness hs
  have hy := (slot_mem h1).1
  have hz := (slot_mem h2).1
  have hh : d*(m/d) ∈ ExtY.interval i x := by rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
  have hb : (s.1.2,s.2.2) ∈ boxes i R x (normRun x R s.1.1.2) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hy).2 ▸ mem_cap R (mem_filter.mp hy).1,
      (mem_filter.mp hz).2 ▸ mem_cap R (mem_filter.mp hz).1⟩,d,hy,m/d,hz,hh,(slot_mem h1).2⟩
  obtain ⟨v,hv,hD⟩ := box_overhang (G:=normRun x R s.2.1.2) (n:=n)
    hR hx hb (right_ne_zero_of_mul h)
  have h3 : ((x + shift i : ℕ):ℝ) ≤ v := by exact_mod_cast (mem_Icc.mp hv).1
  have h4 : (v:ℝ) ≤ ((2*x-168 + shift i : ℕ):ℝ) := by exact_mod_cast (mem_Icc.mp hv).2
  rw [ExtY.interval,mem_Icc] at ho
  simp only [band,mem_filter,hn,true_and,Bool.false_eq_true,↓reduceIte]
  by_cases hlo : n < x+shift i
  · exact Or.inl ⟨hlo,by linarith [(abs_le.mp hD).1]⟩
  exact Or.inr ⟨by omega,by linarith [(abs_le.mp hD).2]⟩

theorem mid_band_paid (T : Test) (i : Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (b A : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x 4 b K →
    ∀ (R : ℕ), Real.log x^(degree 4 b A+2) ≤ R →
    ∀ (u : Bool) (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    (∑ q ∈ moduli i j k x, weight q *
      absoluteError (band i x R u) (fun n => -midGroup T i x R n) q a) ≤
        x/(Real.log x)^A := by
  filter_upwards [PreX.window_paid T i j k hl 4 b A K hK 12 (by norm_num),mid_group_bound hl i,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (max 1 (144*(2*middleCap T))))] with x hw hg hL
  intro hp R hR u ω a ha
  obtain ⟨hL,hC⟩ := max_le_iff.mp (show max 1 (144*(2*middleCap T)) ≤ Real.log x from hL)
  refine hw hp _ _ (filter_subset _ _) ?_ ?_ ω a ha
  · intro n hn
    rw [abs_neg]
    exact (hg R n).trans ((mul_le_mul_of_nonneg_left hC
      (Nat.cast_nonneg (α:=ℝ) n.divisors.card)).trans (tau4 (mem_Icc.mp (mem_filter.mp hn).1).1 hL))
  intro n hn m hm
  refine (band_span u hn hm).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hl' := zero_lt_one.trans_le hL
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    ((pow_le_pow_right₀ hL (Nat.le_succ _)).trans hR)

#print axioms mid_bad_paid
#print axioms middle_overhang
#print axioms mid_band_paid
end PrimeGap37.PreUX
