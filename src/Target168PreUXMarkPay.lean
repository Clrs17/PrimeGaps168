import Target168PreUXMarkCost
import Target168PreWindow

/-! Apply the original pair of centres to the two mark errors,
once each over the complete mark expansion. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert GateAuditFrozen RoughChoice UnifiedError
open PreX (ProgressionMoment divisorWeight weight moduli degree exceptional)
open GateAuditCenter (Test)
open RoughLabel (a)
variable {k x n : ℕ}

def gateSet (k x : ℕ) (δ : ℝ) : Finset ℕ := (Icc 1 (3*x)).filter fun d : ℕ =>
  |(d:ℝ)-(x:ℝ)^a k| ≤ δ*(x:ℝ)^a k

theorem gate_event (hk : k < 18) (D : ℕ) :
    ∀ᶠ x : ℕ in atTop, 4 ≤ Real.log x ∧
      2 / Real.log x^(D+1) ≤ 1/2 ∧ 1 ≤ (2/Real.log x^(D+1))*(x:ℝ)^a k ∧
      ∀ d ∈ gateSet k x (2/Real.log x^(D+1)), (d:ℝ) ≤ (x:ℝ)^(0.46:ℝ) := by
  have ha := ExtQ.a_bounds hk
  have hp : 0 < a k := by linarith [ha.1]
  have ht := (isLittleO_log_rpow_rpow_atTop ((D+1:ℕ):ℝ) hp).eventuallyLE
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hn.eventually ht,(Real.tendsto_log_atTop.comp hn).eventually
    (eventually_ge_atTop 4),((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).comp
      hn).eventually (eventually_ge_atTop 2),eventually_gt_atTop 1]
      with x hL hl hx2 hx
  change 4 ≤ Real.log x at hl
  change (2:ℝ) ≤ (x:ℝ)^(0.01:ℝ) at hx2
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hl1 : 1 ≤ Real.log x := by linarith
  have h0 := zero_lt_one.trans_le hl1
  have h4 : 4 ≤ Real.log x^(D+1) := hl.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hl1 (show 1 ≤ D+1 by omega))
  have hδ : 2 / Real.log x^(D+1) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _),
    Real.rpow_natCast] at hL
  have h1 : Real.log x^(D+1) ≤ (x:ℝ)^a k := (le_abs_self _).trans hL
  refine ⟨hl,hδ,?_,?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg x) (a k)]
  intro d hd
  have h := (abs_le.mp (mem_filter.mp hd).2).2
  have hh := mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg (Nat.cast_nonneg x) (a k))
  calc
    _ ≤ 2*(x:ℝ)^a k := by linarith [Real.rpow_nonneg (Nat.cast_nonneg x) (a k)]
    _ ≤ (x:ℝ)^(0.01:ℝ)*(x:ℝ)^a k := mul_le_mul_of_nonneg_right hx2 (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [ha.2])

theorem tau_weight (hn : 0 < n) (hl : 1 ≤ Real.log x) :
    tau n^2 * Real.log x ≤ divisorWeight 4 (Real.log x) n := by
  have ht : 1 ≤ tau n := PreX.tau_one hn
  exact mul_le_mul (pow_le_pow_right₀ ht (by norm_num : 2 ≤ 4))
    (by simpa only [pow_one] using pow_le_pow_right₀ hl (show 1 ≤ 4 by norm_num))
    (zero_le_one.trans hl) (by positivity)

set_option maxHeartbeats 1000000 in
theorem mark_paid (T : Test) (i : Box.Owner) (j l : ℕ)
    (hl : ExtY.Legal T j l) (hk : k < 18) (b A : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x 4 b K →
    ∀ (R : ℕ), 4 ≤ R → Real.log x^(degree 4 b A+2) ≤ R →
    ∀ (S : Finset ℕ), S ⊆ Icc 1 (3*x) →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (c : ℕ), ExtY.Projects (root x) ω c →
    (∑ q ∈ moduli i j l x, weight q * absoluteError S (hardMark k x R) q c) ≤
      x/(Real.log x)^A ∧
    (∑ q ∈ moduli i j l x, weight q * absoluteError S (softMark k x R) q c) ≤
      x/(Real.log x)^A := by
  obtain ⟨C,_,hC⟩ := hard_mark_le hk
  let D := degree 4 b A
  filter_upwards [PreX.coarse_paid (ι:=Unit) T i j l hl 4 b A 0 K 2 hK (by norm_num),
    PreX.scalar_paid T i j l hl 4 b A K hK (2*|slope k|) (by positivity),
    gate_event hk D,eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop C)] with x hh hs he hx hL
  intro hp R hR hr S hS ω c ha
  have h1 : 1 ≤ Real.log x := le_trans (by norm_num) he.1
  have h0 := zero_lt_one.trans_le h1
  have hd : 2/(R:ℝ) ≤ 2/Real.log x^(D+1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      ((pow_le_pow_right₀ h1 (Nat.le_succ _)).trans hr)
  constructor
  · apply hh hp univ (fun _ => gateSet k x (2/Real.log x^(D+1)))
      (fun _ => (x:ℝ)^a k) (2/Real.log x^(D+1)) S _ (by positivity)
      he.2.1 (by simp [D]) (by simp) (fun _ _ => ⟨by positivity,he.2.2.1⟩)
      (fun _ _ d h => ⟨(mem_filter.mp h).2,he.2.2.2 d h⟩) hS _ ω c ha
    intro n hn
    have h := mem_Icc.mp (hS hn)
    by_cases hj : jump x k R n
    · obtain ⟨f,hf,hf'⟩ := hj
      have hg : f ∈ gateSet k x (2/Real.log x^(D+1)) := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hf h.1,(Nat.le_of_dvd h.1 hf).trans h.2⟩,
          hf'.trans (mul_le_mul_of_nonneg_right hd (by positivity))⟩
      have hh' : ∃ d ∈ univ.biUnion (fun _ : Unit => gateSet k x (2/Real.log x^(D+1))),
          d ∣ n := ⟨f,mem_biUnion.mpr ⟨(),mem_univ _,hg⟩,hf⟩
      rw [exceptional,ite_eq_left hh',mul_one]
      exact (hC x hx R n).trans ((mul_le_mul_of_nonneg_left (show C ≤ Real.log x from hL)
        (sq_nonneg _)).trans (tau_weight h.1 h1))
    rw [hardMark,ite_eq_right hj,abs_zero]
    unfold exceptional divisorWeight
    split <;> positivity
  apply hs hp S _ hS _ ω c ha
  intro n hn
  have h := mem_Icc.mp (hS hn)
  have ht := (le_mul_of_one_le_right (sq_nonneg (tau n)) h1).trans (tau_weight h.1 h1)
  refine (soft_mark_le hx h1 hR).trans (mul_le_mul ht ?_ (by positivity)
    ((sq_nonneg _).trans ht))
  exact (mul_le_mul_of_nonneg_left hd (abs_nonneg (slope k))).trans_eq (by unfold D; ring)

#print axioms gate_event
#print axioms mark_paid
end PrimeGap37.PreUX
