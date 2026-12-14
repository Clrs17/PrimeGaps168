import Target168PreWKeys
import Target168PreWPower
import Target168PreInterp
/-! rows §5. Convert the physical average at each s (80:1668--1672)
to the sixth component of PreRows.Global. M is the interval length,
not the cardinality of a chosen subset. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreW
open PreRows PreHit
variable {N e : ℕ} {ι : Type*}
set_option maxHeartbeats 1500000

def meanCost (G : ℕ+) (L : Key → Mat N) (s : ℕ+) : ℝ :=
  mass G L s / ((s.val*G.val).totient:ℝ)^2

theorem sixth_bound (G : ℕ+) (I : Finset ι) (σ : ι → Sample G.val e)
    (L : Key → Mat N) {H V U W M K : ℝ}
    (he : 0 < e) (hv : 0 < V) (hu : 0 < U) (hw : 0 < W) (hk : 0 ≤ K)
    (hG : W = G.val*V) (hh : H=U/W)
    (hs : ∀ i ∈ I, ((σ i).s.val:ℝ) ≤ 2*V)
    (hmean : ∀ s ∈ shared I σ,
      let r := s.val*G.val/e
      meanCost G L s ≤ K * (e:ℝ)^5 * ((r:ℝ)^3*M^4 + (r:ℝ)^2*M^6)) :
    sixth I σ L H V U ≤ 64*K * sixthCap W M e (es e G.val) := by
  have hes : 0 < (es e G.val:ℝ) := Nat.cast_pos.mpr (es_pos he G.val)
  refine (enlarge G I σ he L hv hu).trans ?_
  rw [← end_price hw hv hu hes hh]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let B := 32*K*W^2*(W^3*(e:ℝ)^2*M^4 + W^2*(e:ℝ)^3*M^6)
  refine le_trans (b:=∑ _s ∈ shared I σ, B) ?_ ?_
  · refine sum_le_sum fun s h => ?_
    have h1 := hmean s h
    dsimp only [meanCost] at h1
    have hφ := Nat.totient_pos.mpr (Nat.mul_pos s.property G.property)
    rw [div_le_iff₀ (by positivity),mul_comm _ (((s.val*G.val).totient:ℝ)^2)] at h1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    refine h1.trans (priced_mean (σ i).edvd ?_ hw hk)
    rw [hG]
    exact (mul_le_mul_of_nonneg_right (hs i hi) (Nat.cast_nonneg G.val)).trans_eq (by ring)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (shared_count I σ G.property he hv hs) (by unfold B; positivity)

#print axioms sixth_bound
end PrimeGap37.PreW
end
