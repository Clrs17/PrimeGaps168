import Target168PreGram
/-! Song--Yue 80:1672--1675. Conjugate by an eigenbasis of LL*.
Scalar three-factor Hölder on λᵢ³, Fᵢᵢ and Fᵢᵢ² is sufficient. -/
open Finset Matrix Unitary
open scoped Classical ComplexOrder
noncomputable section
namespace PrimeGap37.PreInterp
open PreRows ExtVRows
variable {N : ℕ}
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
set_option maxHeartbeats 1900000

theorem trace_conj (A : Mat N) (Q : unitary (Mat N)) :
    (conjStarAlgAut ℂ _ Q A).trace = A.trace := by
  rw [conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,one_mul]

theorem diag_sq {F : Mat N} (hf : F.PosSemidef) :
    (∑ i, (F i i).re^2) ≤ (F^2).trace.re := by
  rw [sq,← show F * Fᴴ = F * F from by rw [hf.isHermitian.eq],
      Matrix.trace,Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Complex.re_sum]
  have h (j : Fin N) : (F i j * Fᴴ j i).re = ‖F i j‖^2 := by
    rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simp_rw [h]
  exact (pow_le_pow_left₀ (Complex.nonneg_iff.mp hf.diag_nonneg).1
    (Complex.re_le_norm (F i i)) 2).trans
    (single_le_sum (fun j _ => sq_nonneg ‖F i j‖) (mem_univ i))

theorem trace_diag {F : Mat N} (hf : F.PosSemidef) (v : Fin N → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    (F * diagonal (fun i => (v i:ℂ))).trace.re ≤
      (((diagonal (fun i => (v i:ℂ)))^3).trace.re * F.trace.re *
        (F^2).trace.re) ^ (1/3 : ℝ) := by
  have h0 (i : Fin N) : 0 ≤ (F i i).re := (Complex.nonneg_iff.mp hf.diag_nonneg).1
  have h3 : ((diagonal (fun i => (v i:ℂ)))^3).trace.re = ∑ i, v i^3 := by
    rw [diagonal_pow,trace_diagonal,Complex.re_sum]
    exact sum_congr rfl (fun i _ => by rw [Pi.pow_apply,← Complex.ofReal_pow,Complex.ofReal_re])
  have ht : F.trace.re = ∑ i, (F i i).re := by rw [Matrix.trace,Complex.re_sum]; rfl
  rw [ht,h3,Matrix.trace,Complex.re_sum]
  refine le_trans ?_ ((holder_groups univ (fun i => v i^3) (fun i => (F i i).re)
    (fun i => (F i i).re^2) (fun i _ => pow_nonneg (hv i) 3)
    (fun i _ => h0 i) (fun i _ => sq_nonneg _)).trans ?_)
  · refine sum_le_sum fun i _ => le_of_eq ?_
    rw [diag_apply,mul_diagonal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have h := mul_nonneg (h0 i) (hv i)
    rw [show v i ^ 3 * (F i i).re * (F i i).re ^ 2 = ((F i i).re * v i)^3 by ring,
      ← Real.rpow_natCast_mul h]
    norm_num
  · have ha : 0 ≤ ∑ i, v i^3 := sum_nonneg fun i _ => pow_nonneg (hv i) 3
    have hb : 0 ≤ ∑ i, (F i i).re := sum_nonneg fun i _ => h0 i
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (diag_sq hf) (mul_nonneg ha hb)) (by norm_num)

theorem trace_interp {F B : Mat N} (hf : F.PosSemidef) (hb : B.PosSemidef) :
    (F * B).trace.re ≤ ((B^3).trace.re * F.trace.re * (F^2).trace.re)^(1/3:ℝ) := by
  let Q := star hb.isHermitian.eigenvectorUnitary
  let φ := conjStarAlgAut ℂ (Mat N) Q
  have hp : (φ F).PosSemidef := hf.mul_mul_conjTranspose_same (Q : Mat N)
  have hd : φ B = diagonal (fun i => (hb.isHermitian.eigenvalues i:ℂ)) :=
    hb.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have ht (A : Mat N) : (φ A).trace = A.trace := trace_conj _ _
  rw [← ht (F*B),← ht (B^3),← ht F,← ht (F^2),map_mul,map_pow,map_pow,hd]
  exact trace_diag hp _ hb.eigenvalues_nonneg

theorem density_pos {ι : Type*} (S : Finset ι) (X : ι → Fin N → ℂ)
    {C0 H : ℝ} (h : 0 < C0) : (densityMat S X C0 H).PosSemidef := by
  have hg : (gram S X).PosSemidef := by
    induction S using Finset.induction_on with
    | empty => simp only [ExtVRows.gram,sum_empty]; exact PosSemidef.zero
    | @insert i S hi ih =>
      rw [ExtVRows.gram,sum_insert hi]
      exact (posSemidef_vecMulVec_self_star _).add ih
  exact hg.smul (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity,Complex.ofReal_im _ |>.symm⟩)

theorem pointwise {ι : Type*} {g e : ℕ} (I : Finset ι) (σ : ι → Sample g e)
    (X : ι → Fin N → ℂ) (L : Key → Mat N) {C0 H : ℝ} (hc : 0 < C0) :
    Pointwise I σ X L C0 H := by
  have hp (b : Key) : (L b * (L b)ᴴ).PosSemidef := by
    simpa using (PosSemidef.one (n:=Fin N) (R:=ℂ)).mul_mul_conjTranspose_same (L b)
  have hf (b : Key) := density_pos (fiber I σ b) X (H:=H) hc
  refine ⟨fun b _ => (Complex.nonneg_iff.mp ((hp b).pow 3).trace_nonneg).1,
    fun b _ => (Complex.nonneg_iff.mp (hf b).trace_nonneg).1,
    fun b _ => (Complex.nonneg_iff.mp ((hf b).pow 2).trace_nonneg).1,?_⟩
  intro b _
  dsimp only
  rw [Matrix.mul_assoc]
  exact trace_interp (hf b) (hp b)

#print axioms diag_sq
#print axioms trace_interp
#print axioms density_pos
#print axioms pointwise
end PrimeGap37.PreInterp
end
