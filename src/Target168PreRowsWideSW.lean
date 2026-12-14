import Target168PreThreeLow
import Target168PreRowsDirect
import Target168PreRowsCube
/-! Combine the original smooth-axis SW estimate over the occupied
slabs only. The product of two mesh axes is charged once, with the
same 3X cutoff as the tricolour column. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDirect
open PeriodFront.Outer
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
open PreThree (sample center)
set_option maxHeartbeats 1200000
variable {j l x R b c n m k e t : ℕ} {T : Test} {f g : ℕ → ℝ}
open PreThree (ShortTag liveLabel shortN fibreWeight signedCube clipped clip_mem clip_conv)
open ExtU
variable {u v w : ℕ} {D : Finset ShortTag} {N : ℝ}

def panels (x R : ℕ) (f : ℕ → ℝ) :=
  (range (PreUX.cap R x)).filter fun b => ∃ n ∈ slab R x b, f n ≠ 0

theorem panels_sum (R : ℕ) (hs : ∀ n, 0 < n → f n ≠ 0 → n ≤ 2*x) :
    clipped x f = ∑ b ∈ panels x R f, side f R x b := by
  ext n
  rw [Finsupp.finsetSum_apply]
  by_cases hn : n ∈ Icc 1 (3*x) ∧ f n ≠ 0
  · have h0 := (mem_Icc.mp hn.1).1
    have hm : n ∈ Icc 1 (2*x) := mem_Icc.mpr ⟨h0,hs n h0 hn.2⟩
    have hh : n ∈ slab R x (bin R n) := mem_filter.mpr ⟨hm,rfl⟩
    have hb : bin R n ∈ panels x R f :=
      mem_filter.mpr ⟨mem_cap R hm,n,hh,hn.2⟩
    rw [sum_eq_single_of_mem _ hb]
    · simp only [clipped,Finsupp.onFinset_apply,hn.1,ite_true,side_val,axis,hh]
    intro b _ hne
    have h' : n ∉ slab R x b := fun h => hne (mem_filter.mp h).2.symm
    rw [side_val,axis,ite_eq_right h',Complex.ofReal_zero]
  have hz : clipped x f n = 0 := Finsupp.notMem_support_iff.mp (fun h => hn (clip_mem h))
  rw [hz]
  symm
  refine sum_eq_zero fun b _ => ?_
  rw [side_val,axis]
  split
  next h =>
    have h' := mem_Icc.mp (mem_filter.mp h).1
    have h0 : f n = 0 := Classical.byContradiction (fun hf => hn
      ⟨mem_Icc.mpr ⟨h'.1,by omega⟩,hf⟩)
    rw [h0,Complex.ofReal_zero]
  exact Complex.ofReal_zero

theorem panels_size (f : ℕ → ℝ) (hL : 12 ≤ Real.log x) (hr : (R:ℝ) ≤ Real.log x^e) :
    ((panels x R f).card:ℝ) ≤ Real.log x^(e+4) := by
  have hR : R ≤ resolution e x := (Nat.cast_le (α:=ℝ)).mp
    (hr.trans ((pow_le_pow_right₀ (by linarith : 1 ≤ Real.log x) (show e ≤ e+2 by omega)).trans
      (resolution_ge e x)))
  have hc : PreUX.cap R x ≤ PreUX.cap (resolution e x) x := by
    unfold PreUX.cap
    refine Nat.add_le_add (by omega) (Nat.floor_mono ?_)
    have h1 : 1 ≤ (x:ℝ) := by
      by_contra! hx
      linarith [Real.log_nonpos (Nat.cast_nonneg x) hx.le]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) (Real.log_nonneg (by linarith))
  have hp : (panels x R f).card ≤ PreUX.cap R x :=
    (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  exact (Nat.cast_le.mpr (hp.trans hc)).trans (resolution_size e hL).2

theorem wide_sw (e k : ℕ) (A : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ (R t : ℕ) (g : ℕ → ℝ) (N : ℝ),
    4 ≤ R → (R:ℝ) ≤ Real.log x ^ e → 0 ≤ N → (x:ℝ)^(0.05:ℝ) ≤ center R t →
    bounded x k g →
    (∀ n, 0 < n → conv g (sample R t) n ≠ 0 → n ≤ 2*x ∧ (n:ℝ) ≤ 64*N) →
    shortSW x N A 32 1 (clipped x (conv g (sample R t))) := by
  filter_upwards [PreThree.sw_axis e k (A+((e+4:ℕ):ℝ)),(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 12)]
    with x hs hL
  change 12 ≤ Real.log x at hL
  have hlog : 0 < Real.log x := by linarith
  intro R t g N hR hr hN ht hg hsup q r a hq hv ha
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [panels_sum (x:=x) (f:=conv g (sample R t)) R (fun n hn h => (hsup n hn h).1),filter_finset_sum,fullDiscrepancy_finset_sum]
  refine (norm_sum_le _ _).trans ?_
  let P := panels x R (conv g (sample R t))
  have hb (b : ℕ) (h : b ∈ P) : shortSW x (32*N) (A+((e+4:ℕ):ℝ)) 1 1
      (side (conv g (sample R t)) R x b) := by
    obtain ⟨n,hn,he⟩ := (mem_filter.mp h).2
    have hn' := (hsup n (mem_Icc.mp (mem_filter.mp hn).1).1 he).2
    exact hs R t b (32*N) g (by omega) hr (by positivity) ht hg
      (fun _ h => slab_ub hR hn (by linarith : (n:ℝ) ≤ 2*(32*N)) h)
  refine (sum_le_sum (fun b h => hb b h q r a hq hv ha)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (panels_size _ hL hr) (by positivity)).trans_eq ?_
  rw [Real.rpow_add hlog,Real.rpow_natCast]
  field_simp

#print axioms panels_sum
#print axioms panels_size
#print axioms wide_sw
end PrimeGap37.PreDirect
end
