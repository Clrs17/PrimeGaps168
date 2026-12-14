import Target168PreUXMarkSW
import Target168PreUXWordBound
import Target168PreUXMultiplicity

/-! Ordered middle: the first prime gives a literal large-prime
window with cofactor weight bounded by one, including repetitions. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PeriodFront.Outer (supported shortSW)
variable {x R b : ℕ}

theorem wide_connected (hx : 1 < x) :
    Set.OrdConnected (wideRange x R b : Set ℕ) := by
  constructor
  intro p hp q hq n hn
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  have h3 := (mem_Icc.mp (mem_filter.mp h1).1).1
  exact mem_filter.mpr ⟨slab_between h1 (mem_filter.mp hq).1 hn.1 hn.2,
    h2.trans_le (wt_mono hx h3 hn.1)⟩

theorem normalized_mass (x R n : ℕ) :
    wordMass x R n = ∑ r ∈ range 12, ∑ l ∈ words (cap R x) r, normRun x R l n := by
  refine sum_congr rfl fun r _ => ?_
  rw [wordSum,Finset.sum_div]
  refine sum_congr rfl fun l hl => ?_
  rw [normRun,words_len hl,mul_one]

theorem no_empty_run {l : List ℕ} {n : ℕ} (hn : 1 < n)
    (h : normRun x R l n ≠ 0) : l ≠ [] := by
  rintro rfl
  exact h (by simp [normRun,rundown,hn.ne'])

set_option maxHeartbeats 800000 in
theorem middle_sw (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (N : ℝ), (x:ℝ)^((1:ℝ)/8) ≤ N → N ≤ (x:ℝ)^2 →
    ∀ (R c : ℕ) (l : List ℕ), l ≠ [] →
    supported x N (1/2) 4 1 3 (side (normRun x R l) R x c) →
    (∀ n ∈ slab R x c, (n:ℝ) ≤ 4*N) →
    shortSW x N A K 1 (side (normRun x R l) R x c) := by
  obtain ⟨K,hK,hf⟩ := PreU.all_windows ℕ (1/2) 4 1 1 3 A 3
    (by norm_num) (by norm_num) (by norm_num) hA
  refine ⟨K,hK,?_⟩
  filter_upwards [hf,eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 200)]
    with x hr hx hL
  intro N hl hu R c l hn hs hub
  change 200 ≤ Real.log x at hL
  apply hr N _ hl hu hs
  cases l with
  | nil => exact (hn rfl).elim
  | cons b bs =>
    rw [norm_split,letters]
    refine portion_windows (wide_connected hx) ?_ _ (norm_tail x R bs)
      (le_trans (by norm_num) hL) hub
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    have hp3 := (mem_Icc.mp (mem_filter.mp hp1).1).1
    exact ⟨hp3,rough_above hx hL hp3 hp2.le⟩

#print axioms wide_connected
#print axioms normalized_mass
#print axioms no_empty_run
#print axioms middle_sw
end PrimeGap37.PreUX
