import Target168SwitchLocal
import Target168PeriodFrontIncidence

/-! target168_periodfront_mode.md §1.  Conjugation of the precise 182 mode
(0,1) to the switched Kloosterman kernel, with both zero axes retained. -/
noncomputable section
open Finset PrimeGap37.SwitchLocal
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
namespace PrimeGap37.PeriodFront.Mode
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)

def U : Matrix F F ℂ := Matrix.of fun b x => ψ (b*x) / (Real.sqrt p : ℂ)

def row (A e g x : F) : ℂ := ∑ b : F, incidence A e g b * U b x

def piece (A e g : F) : Matrix F F ℂ :=
  Matrix.of fun b c => ψ g * conj (incidence A e g b) * incidence A e g c

def mode (A : F) := ∑ e : F, ∑ g : F, piece A e g

theorem row_dft {A e : F} (hA : A ≠ 0) (he : e ≠ 0) (g x : F) :
    row A e g x = ψ (-x*g/e) * kl (A*x/e^2) := by
  have hs : (∑ b : F, incidence A e g b * ψ (b*x)) =
      ∑ u : F, if u=0 then (0:ℂ) else ψ ((A/e^2)/u+x*(u-g/e)) := by
    refine Fintype.sum_equiv (Equiv.addRight (g/e)) _ _ ?_
    intro b
    change _ = if b+g/e = 0 then (0:ℂ) else ψ ((A/e^2)/(b+g/e)+x*(b+g/e-g/e))
    rw [incidence_slope he]
    simp only [neg_div,eq_neg_iff_add_eq_zero,sub_neg_eq_add,add_sub_cancel_right,
      ite_mul,zero_mul,← AddChar.map_add_eq_mul,mul_comm x b]
  have hp := (Fact.out : p.Prime).pos
  have hz : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne'
  simp only [row,U,Matrix.of_apply,← mul_div_assoc,← sum_div]
  rw [hs, complete _ _ _ (div_ne_zero hA (pow_ne_zero 2 he)),
      show (A/e^2)*x=A*x/e^2 by ring,show -x*(g/e)= -x*g/e by ring]
  field_simp

theorem conj_std (t : F) : conj (ψ t) = ψ (-t) := by
  have hchar : 0 < ringChar F := by
    rw [ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).pos
  rw [AddChar.starComp_apply hchar, AddChar.inv_apply]

theorem ortho (t : F) : ∑ y : F, ψ (t*y) = if t=0 then (p:ℂ) else 0 := by
  simpa only [ZMod.card,apply_ite,Nat.cast_zero,mul_comm t] using
    AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p)

theorem piece_dft (A e g x y : F) :
    (Uᴴ * piece A e g * U : Matrix F F ℂ) x y = ψ g * conj (row A e g x) * row A e g y := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,piece,Matrix.of_apply,
    Complex.star_def,row,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => by ring

theorem sum_row {A : F} (hA : A ≠ 0) (x y e : F) :
    (∑ g : F, ψ g * conj (row A e g x) * row A e g y) =
      if e=y-x then (p:ℂ)*kernel A x y else 0 := by
  by_cases he : e=0
  · subst e
    by_cases h : x=y
    · simp [row,incidence,kernel,h]
    simp [row,incidence,Ne.symm (sub_ne_zero.mpr (Ne.symm h))]
  have hr (g : F) : ψ g * conj (row A e g x) * row A e g y =
      ψ ((1+(x-y)/e)*g) * (kl (A*x/e^2)*kl (A*y/e^2)) := by
    rw [row_dft hA he,row_dft hA he,map_mul,kl_real,conj_std]
    rw [show (1+(x-y)/e)*g=g + -(-x*g/e) + -y*g/e by ring,
        AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    ring
  have hh : 1+(x-y)/e=0 ↔ e=y-x := by
    rw [← mul_eq_zero_iff_right he,add_mul,one_mul,div_mul_cancel₀ _ he]
    constructor <;> intro h <;> linear_combination h
  simp_rw [hr]
  rw [← sum_mul,ortho]
  simp only [hh]
  split
  · next heq =>
      subst e
      rw [kernel, Matrix.of_apply, ite_eq_right (Ne.symm (sub_ne_zero.mp he)),
          show (y-x)^2=(x-y)^2 by ring]
  · exact zero_mul _

theorem conjugation {A : F} (hA : A ≠ 0) : Uᴴ * mode A * U = (p:ℂ) • kernel A := by
  ext x y
  simp only [mode,Finset.mul_sum,Finset.sum_mul,Matrix.sum_apply,piece_dft,sum_row hA]
  simp

theorem fourier_unitary : U (p:=p) ∈ unitary (Matrix F F ℂ) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose]
  ext x y
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hs : (Real.sqrt p:ℂ)*(Real.sqrt p:ℂ)=(p:ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
    norm_cast
  have h (b : F) : conj (U b x) * U b y = ψ ((y-x)*b)/(p:ℂ) := by
    simp only [U,Matrix.of_apply,map_div₀,Complex.conj_ofReal,conj_std,
      div_mul_div_comm, hs, ← AddChar.map_add_eq_mul]
    ring_nf
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,h]
  rw [← sum_div,ortho,Matrix.one_apply]
  by_cases he : x=y
  · simp [he,hp]
  simp [he,sub_ne_zero.mpr (Ne.symm he)]

theorem mode_norm {A : F} (hA : A ≠ 0) : ‖mode A‖=(p:ℝ)*‖kernel A‖ := by
  have hU := fourier_unitary (p:=p)
  have hV : (U (p:=p))ᴴ ∈ unitary (Matrix F F ℂ) := by
    change star (U (p:=p)) ∈ unitary (Matrix F F ℂ)
    exact ⟨by rw [star_star];exact hU.2,by rw [star_star];exact hU.1⟩
  have eq := congrArg (fun m : Matrix F F ℂ => ‖m‖) (conjugation hA)

  rw [CStarRing.norm_mul_mem_unitary _ hU,CStarRing.norm_mem_unitary_mul _ hV,
      norm_smul,Complex.norm_natCast] at eq
  exact eq

/-- §3. CRT uses the same inverse on the original mode and the Fourier vector. -/
theorem crt_parameter (B m e x : F) (hm : m ≠ 0) :
    (m⁻¹*(B*m^2))*(m⁻¹*x)/e^2=B*x/e^2 := by
  rw [show (m⁻¹*(B*m^2))*(m⁻¹*x)=B*x by field_simp]

/-- Transfer of the quantitative constant, with the exact Euclidean operator norm. -/
theorem mode_bound {A : F} (hA : A ≠ 0)
    (h : ‖mode A‖ ≤ (p:ℝ)*(4*Real.sqrt p+3+Real.sqrt (2/p))) :
    ‖kernel A‖ ≤ 4*Real.sqrt p+3+Real.sqrt (2/p) := by
  rw [mode_norm hA] at h
  exact le_of_mul_le_mul_left h (show (0:ℝ)<p by exact_mod_cast (Fact.out : p.Prime).pos)

#print axioms crt_parameter
#print axioms mode_bound
#print axioms row_dft
#print axioms conj_std
#print axioms ortho
#print axioms piece_dft
#print axioms sum_row
#print axioms conjugation
#print axioms fourier_unitary
#print axioms mode_norm

end PrimeGap37.PeriodFront.Mode



