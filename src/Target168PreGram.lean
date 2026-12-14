import Target168PreHit
import Target168PreRowsColumns
/-! rows §§2–4. Exact trace and density on the real fibres before
splitting the two degenerate sectors. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreRows ExtVRows

variable {N g e : ℕ}

def pair (v w : Fin N → ℂ) : ℝ := ‖dotProduct (star v) w‖ ^ 2

theorem pair_trace (v w : Fin N → ℂ) :
    (Matrix.vecMulVec v (star v) * Matrix.vecMulVec w (star w)).trace.re = pair v w := by
  rw [trace_vecMulVec_mul,Matrix.vecMulVec_mulVec,dotProduct_smul]
  have he : dotProduct (star w) v = star (dotProduct (star v) w) := by
    simp [dotProduct,star_sum,mul_comm]
  rw [he]
  change (dotProduct (star v) w * star (dotProduct (star v) w)).re = _
  rw [show ∀ z : ℂ, (z * star z).re = ‖z‖^2 by
    intro z
    rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]]
  rfl

theorem pair_sum {ι : Type*} (S : Finset ι) (X : ι → Fin N → ℂ) :
    ((gram S X)^2).trace.re = ∑ a ∈ S, ∑ b ∈ S, pair (X a) (X b) := by
  rw [sq,gram,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  exact sum_congr rfl fun b _ => pair_trace _ _

theorem fiber_pairs {ι : Type*} (I : Finset ι) (X : ι → Fin N → ℂ)
    {C0 H V U : ℝ} (hc : 0 < C0) (hh : 0 < H) (hv : 0 < V) (hu : 0 < U) :
    densityTrace I X C0 H V U =
    (∑ a ∈ I, ∑ b ∈ I, pair (X a) (X b)) / (V*U^2*C0^2*H^2) := by
  rw [densityTrace,sq (densityMat I X C0 H),densityMat,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.trace_smul,smul_eq_mul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.ofReal_re,← sq (gram I X), pair_sum]
  field_simp

theorem full_pairs {ι : Type*} (I : Finset ι) (σ : ι → Sample g e) (X : ι → Fin N → ℂ)
    {C0 H V U : ℝ} (hc : 0 < C0) (hh : 0 < H) (hv : 0 < V) (hu : 0 < U) :
    density I σ X C0 H V U =
    (∑ a ∈ I, ∑ b ∈ fiber I σ (group (σ a)), pair (X a) (X b)) /
      (V*U^2*C0^2*H^2) := by
  unfold density
  simp_rw [fiber_pairs _ _ hc hh hv hu]
  rw [← sum_div,← regroup I σ (fun a => ∑ b ∈ fiber I σ (group (σ a)), pair (X a) (X b))]
  congr 1
  refine sum_congr rfl fun t _ => sum_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2]

theorem mean_eq {ι : Type*} (I : Finset ι) (X : ι → Fin N → ℂ)
    {C0 H V U : ℝ} (hc : 0 < C0) (hh : 0 < H) (hv : 0 < V) (hu : 0 < U) :
    meanTrace I X C0 H V U = (∑ a ∈ I, rowNormSq (X a)) / (V*U^2*C0) := by
  have h : (gram I X).trace.re = ∑ a ∈ I, rowNormSq (X a) := by
    rw [gram,Matrix.trace_sum,Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec,Matrix.of_apply,Complex.re_sum,
      rowNormSq,Pi.star_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  rw [meanTrace,densityMat,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.ofReal_re,h]
  field_simp

#print axioms pair_trace
#print axioms pair_sum
#print axioms fiber_pairs
#print axioms full_pairs
#print axioms mean_eq
end PrimeGap37.PreHit
end
