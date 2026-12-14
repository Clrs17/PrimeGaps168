import Target168PreRows
/-! 80:1668. An elementary binary bound on sixth powers used for one
local factor of the pinching product. The factor 32 per prime is
included in the final fixed-base exponential in ω(e). -/
noncomputable section
open Finset Matrix
open scoped Classical ComplexOrder
namespace PrimeGap37.PreShared
open PreW ExtSixthMean
variable {m n : Type*} [Fintype m] [Fintype n]
set_option maxHeartbeats 2200000

theorem cube_pos {A : Matrix m m ℂ} (ha : A.PosSemidef) : 0 ≤ cube A := by
  have h := (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same A).trace_nonneg).1
  rwa [ha.isHermitian.eq] at h

theorem cube_upper {A B : Matrix m m ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    cube (A+B) ≤ 4 * (cube A + cube B) := by
  have h := (Complex.nonneg_iff.mp
    ((ha.add hb).mul_mul_conjTranspose_same (A-B)).trace_nonneg).1
  rw [conjTranspose_sub,ha.isHermitian.eq,hb.isHermitian.eq] at h
  have h3 := trace_mul_cycle A A B
  have h4 := trace_mul_cycle A B A
  have h5 := trace_mul_cycle B B A
  have h6 := trace_mul_cycle B A B
  simp only [cube,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re] at h ⊢
  linarith only [h,congrArg Complex.re h3,congrArg Complex.re h4,
    congrArg Complex.re h5,congrArg Complex.re h6]

theorem sixth_triangle (A B : Matrix m n ℂ) :
    sixthTrace (A+B) ≤ 32 * (sixthTrace A + sixthTrace B) := by
  let X := A*Aᴴ + B*Bᴴ
  have hp : (A*Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have hq : (B*Bᴴ).PosSemidef := posSemidef_self_mul_conjTranspose B
  have h := cube_add (posSemidef_self_mul_conjTranspose (A+B))
    (posSemidef_self_mul_conjTranspose (A-B))
  have h' := (le_add_of_nonneg_right
    (cube_pos (posSemidef_self_mul_conjTranspose (A-B)))).trans h
  have hx : (A+B)*(A+B)ᴴ+(A-B)*(A-B)ᴴ = X+X := by
    simp only [X,conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.mul_add,
      Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [hx] at h'
  rw [cube_left,cube_left,cube_left]
  apply h'.trans
  apply (cube_upper (show X.PosSemidef from hp.add hq) (show X.PosSemidef from hp.add hq)).trans
  have hy : cube X ≤ 4 * (cube (A*Aᴴ)+cube (B*Bᴴ)) := cube_upper hp hq
  linarith only [hy]

theorem sixth_smul (c : ℂ) (A : Matrix m n ℂ) :
    sixthTrace (c • A) = ‖c‖^6 * sixthTrace A := by
  rw [cube_left,cube_left,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,show c*star c = (‖c‖^2:ℝ) by
      rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj]]
  simp only [cube,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Complex.re_ofReal_mul]
  ring

end PrimeGap37.PreShared
end

