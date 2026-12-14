import Target168PreUXSlice

/-! Section 3, post-crossing marked branch. Uniform SW for every
actual prime window after reattaching p, with the original masks. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PeriodFront.Outer (supported shortSW)
open RoughLabel (a lam zeta)
open RoughInner (wt)
variable {x R k b c d n : ℕ} {V : Finset ℕ} {N Z : ℝ}

theorem portion_windows (hV : Set.OrdConnected (V : Set ℕ))
    (hp : ∀ p ∈ V, 0 < p ∧ Ycut x ≤ p) (W : ℕ → ℝ) (hW : ∀ n, |W n| ≤ 1)
    (hx : 1 ≤ Real.log x) (h : ∀ n ∈ slab R x c, (n:ℝ) ≤ 4*N) :
    PreU.HasWindows ℕ x N 4 1 3 (side (attachP (V.filter Nat.Prime) W) R x c) := by
  let L (n : ℕ) := lo (portion V x R c n)
  let U (n : ℕ) := hi (portion V x R c n)
  have hd (n : ℕ) (hn : n ∈ portions V x R c) : 0 < n :=
    (mem_Icc.mp (mem_filter.mp hn).1).1
  refine ⟨portions V x R c,id,fun n => W n,L,U,U,hd,?_,?_,fun _ _ => le_rfl,?_,
    attach_windows_sum hV (fun p h => (hp p h).1) W x R c⟩
  · exact fun n hn => (hp _ (mem_filter.mp (portion_ends hV hn).2.1).1).2
  · intro n hn
    rw [id,le_div_iff₀ (by exact_mod_cast hd n hn : (0:ℝ) < n),mul_comm]
    simpa only [Nat.cast_mul] using h _ (mem_filter.mp (portion_ends hV hn).2.1).2
  have hsum : ∑ n ∈ Icc 1 (2*x), (1:ℝ) / n ≤ 1 + Real.log (2*(x:ℝ)) := by
    simpa using sum_card_divisors_pow_div_le_log_pow 0 (2*x)
  have hx0 : (x:ℝ) ≠ 0 := by intro hh; rw [hh,Real.log_zero] at hx; linarith
  rw [Real.log_mul (by norm_num) hx0] at hsum
  calc
    _ ≤ ∑ n ∈ portions V x R c, (1:ℝ)/n := sum_le_sum fun n _ => by
      simpa only [id,Complex.norm_real,Real.norm_eq_abs] using
        div_le_div_of_nonneg_right (hW n) (Nat.cast_nonneg (α:=ℝ) n)
    _ ≤ ∑ n ∈ Icc 1 (2*x), (1:ℝ)/n := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by rw [Real.rpow_one]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

def markRange (k x R b : ℕ) :=
  (slab R x b).filter fun p => lam k ≤ wt x p ∧ wt x p < zeta k

theorem fibre_exact (k x R b : ℕ) : fibre k x R b = (markRange k x R b).filter Nat.Prime := by
  ext p
  simp only [fibre,marks,markRange,slab,mem_filter]
  tauto

theorem wt_mono {p q : ℕ} (hx : 1 < x) (hp : 0 < p) (hpq : p ≤ q) :
    wt x p ≤ wt x q :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (Nat.cast_le.mpr hpq))
    (Real.log_pos (by exact_mod_cast hx : (1:ℝ) < x)).le

theorem mark_connected (hx : 1 < x) :
    Set.OrdConnected (markRange k x R b : Set ℕ) := by
  constructor
  intro p hp q hq u hu
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
  obtain ⟨g1,g2,g3⟩ := mem_filter.mp hq
  have h4 := (mem_Icc.mp (mem_filter.mp h1).1).1
  exact mem_filter.mpr ⟨slab_between h1 g1 hu.1 hu.2,h2.trans (wt_mono hx h4 hu.1),
    (wt_mono hx (h4.trans hu.1) hu.2).trans_lt g3⟩

theorem rough_above (hx : 1 < x) (hx' : 200 ≤ Real.log x) {p : ℕ} (hp : 0 < p)
    (h : 0.089 ≤ wt x p) : Ycut x ≤ p := by
  have h0 : 0 < (p:ℝ) := by positivity
  have h1 := (le_div_iff₀ (Real.log_pos (by exact_mod_cast hx : (1:ℝ) < x))).mp h
  have h2 : Real.sqrt (Real.log x) ≤ 0.089 * Real.log x := by
    rw [Real.sqrt_le_iff]
    have hh := mul_nonneg (show 0 ≤ Real.log x by linarith) (show 0 ≤ Real.log x-200 by linarith)
    exact ⟨by linarith,by nlinarith⟩
  exact (Real.exp_le_exp.mpr (h2.trans h1)).trans_eq (Real.exp_log h0)

set_option maxHeartbeats 800000 in
theorem marked_sw (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (N : ℝ), (x:ℝ)^((1:ℝ)/8) ≤ N → N ≤ (x:ℝ)^2 →
    ∀ (k R b c d : ℕ) (Z : ℝ), k < 18 →
    supported x N (1/2) 4 1 3 (side (attachP (fibre k x R b) (frozenAfter Z R c)) R x d) →
    (∀ n ∈ slab R x d, (n:ℝ) ≤ 4*N) →
    shortSW x N A K 1 (side (attachP (fibre k x R b) (frozenAfter Z R c)) R x d) := by
  obtain ⟨K,hK,hf⟩ := PreU.all_windows ℕ (1/2) 4 1 1 3 A 3
    (by norm_num) (by norm_num) (by norm_num) hA
  refine ⟨K,hK,?_⟩
  filter_upwards [hf,eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 200)]
    with x hr hx hL
  intro N hl hu k R b c d Z hk hs hub
  change 200 ≤ Real.log x at hL
  apply hr N _ hl hu hs
  rw [fibre_exact]
  refine portion_windows (mark_connected hx) ?_ (frozenAfter Z R c) (by intro n; unfold frozenAfter; split <;> norm_num)
    (le_trans (by norm_num) hL) hub
  intro p hp
  obtain ⟨hp1,hp2,_⟩ := mem_filter.mp hp
  have hp3 := (mem_Icc.mp (mem_filter.mp hp1).1).1
  exact ⟨hp3,rough_above hx hL hp3 ((RoughLabel.lambda_large hk).le.trans hp2)⟩

#print axioms portion_windows
#print axioms fibre_exact
#print axioms mark_connected
#print axioms rough_above
#print axioms marked_sw
end PrimeGap37.PreUX
