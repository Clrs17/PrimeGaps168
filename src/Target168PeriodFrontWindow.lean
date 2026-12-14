import Target168PeriodFrontMode
/-! target168_periodfront_window.md §§2–4.
Exact positive form with the actual 182 rows over ZMod M, before the window estimate.
The inverse in ψ_M and the real quotient in the slow phase are distinct. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace PrimeGap37.PeriodFront.Window

variable {M d : ℕ} [NeZero M] [NeZero d]
local notation "F" => ZMod M
local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod M) ℂ)
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod d) ℂ)

def R (A e g b : F) : ℂ := by
  classical
  exact if IsUnit (e*g + e^2*b) then ψ (A * (e*g + e^2*b)⁻¹) else 0

/-- The completed sum at zero shear, with the original unit mask. -/
def J (A e n : F) : ℂ :=
  (∑ b : F, R A e 0 b * ψ (b*n)) / (Real.sqrt M : ℂ)

/-- Equation (3) before splitting the modulus into primes. -/
theorem row_dft (A e g n : F) (he : IsUnit e) :
    (∑ b : F, R A e g b * ψ (b*n)) / (Real.sqrt M : ℂ) =
      ψ (-n*g*e⁻¹) * J A e n := by
  classical
  rw [J,← mul_div_assoc,mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (g*e⁻¹)) _ _ ?_
  intro b
  change _ = _ * (R A e 0 (b+g*e⁻¹) * ψ ((b+g*e⁻¹)*n))
  have h : e*0+e^2*(b+g*e⁻¹)=e*g+e^2*b := by
    linear_combination e*g*(ZMod.mul_inv_of_unit e he)
  have hr : R A e 0 (b+g*e⁻¹)=R A e g b := by
    unfold R
    simp only [h]
  rw [hr,mul_left_comm,← AddChar.map_add_eq_mul]
  rw [show -n*g*e⁻¹+(b+g*e⁻¹)*n=b*n by ring]

theorem prime_J {p : ℕ} [Fact p.Prime] (A e n : ZMod p) (hA : A≠0) (he : e≠0) :
    J A e n = PrimeGap37.SwitchLocal.kl (A*n/e^2) := by
  classical
  have hr (b : ZMod p) : R A e 0 b = incidence A e 0 b := by
    unfold R incidence
    simp only [isUnit_iff_ne_zero,ne_eq,ite_not,div_eq_mul_inv]
  have h := Mode.row_dft hA he 0 n
  simpa only [J,hr,Mode.row,Mode.U,Matrix.of_apply,← mul_div_assoc,← sum_div,
    mul_zero,zero_div,AddChar.map_zero_eq_one,one_mul] using h

def slow (M d g : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2*Real.pi*Complex.I*n*g/((M:ℂ)*d))

def angle (b : ZMod d) (i : ℕ) := b.val+d*i

theorem angle_cast (b : ZMod d) (i : ℕ) : (angle b i : ZMod d)=b := by
  simp [angle]

theorem angle_injective : Function.Injective
    (fun x : ZMod d × ℕ => angle x.1 x.2) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  change angle b i=angle c j at h
  have hb : b=c := by
    simpa only [angle_cast] using congrArg (fun z : ℕ => (z:ZMod d)) h
  subst c
  have hi := Nat.eq_of_mul_eq_mul_left (NeZero.pos d) (Nat.add_left_cancel h)
  rw [hi]

theorem angle_lt (b : ZMod d) {i L : ℕ} (hi : i<L) : angle b i<d*L := by
  calc
    _ < d*(i+1) := by rw [angle,mul_add,mul_one,add_comm (d*i)];exact Nat.add_lt_add_right b.val_lt _
    _ ≤ _ := Nat.mul_le_mul_left _ hi

omit [NeZero M] in
theorem inverse_witness (hd : d.Coprime M) :
    ∃ r s : ℤ, (M:ℤ)*r+d*s=1 ∧
      ((d:F)⁻¹=(s:F)) ∧ IsUnit (r:ZMod d) := by
  obtain ⟨r,s,h⟩ : ∃ r s : ℤ, (M:ℤ)*r+d*s=1 := by
    refine ⟨Nat.gcdA M d,Nat.gcdB M d,?_⟩
    rw [← Nat.gcd_eq_gcd_ab,hd.symm.gcd_eq_one,Nat.cast_one]
  refine ⟨r,s,h,ZMod.inv_eq_of_mul_eq_one M _ _ ?_,?_⟩
  · simpa using congrArg (fun t : ℤ => (t:F)) h
  · have he : (M:ZMod d)*r=1 := by
      simpa using congrArg (fun t : ℤ => (t:ZMod d)) h
    exact isUnit_of_mul_isUnit_right (he ▸ isUnit_one)

/-- Equation (4) for arbitrary signed n. -/
theorem phase {r s : ℤ} (h : (M:ℤ)*r+d*s=1) (hs : (d:F)⁻¹=(s:F))
    (b : ZMod d) (i : ℕ) (n : ℤ) :
    ψ (-(n:F)*angle b i*(d:F)⁻¹) * slow M d (angle b i) n =
    χ ((r:ZMod d)*b*n) := by
  let g := angle b i
  have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hc : (M:ℂ)*r+d*s=1 := by exact_mod_cast h
  have h₁ : -(n:F)*angle b i*(d:F)⁻¹ = ((-n*(g:ℤ)*s:ℤ):F) := by
    rw [hs]
    push_cast
    rfl
  have h₂ : (r:ZMod d)*b*n = ((r*(g:ℤ)*n:ℤ):ZMod d) := by
    push_cast
    rw [show (g:ZMod d)=b from angle_cast _ _]
  rw [h₁,h₂, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,slow,← Complex.exp_add]
  congr 1
  push_cast
  change 2*Real.pi*Complex.I*(-(n:ℂ)*g*s)/M+2*Real.pi*Complex.I*n*g/((M:ℂ)*d)
    = 2*Real.pi*Complex.I*((r:ℂ)*g*n)/d
  field_simp
  linear_combination -n*g*hc

theorem conj_std (t : F) : conj (ψ t) = ψ (-t) := by
  have hchar : 0 < ringChar F := by
    rw [ZMod.ringChar_zmod_n]
    exact NeZero.pos _
  rw [AddChar.starComp_apply hchar, AddChar.inv_apply]

theorem parseval (r : ZMod d) (hr : IsUnit r) (a : ZMod d → ℂ) :
    (∑ b : ZMod d, ‖∑ t : ZMod d, a t * χ (r*b*t)‖^2) =
      (d:ℝ)*∑ t : ZMod d, ‖a t‖^2 := by
  have hs (t u : ZMod d) :
      (∑ b : ZMod d, a t*χ (r*b*t)*conj (a u*χ (r*b*u))) =
          if u=t then (d:ℂ)*(a t*conj (a t)) else 0 := by
    have hh (b : ZMod d) : a t*χ (r*b*t)*conj (a u*χ (r*b*u)) =
        (a t*conj (a u))*χ (b*(r*(t-u))) := by
      rw [map_mul (starRingEnd ℂ),conj_std,show b*(r*(t-u))=r*b*t + -(r*b*u) by ring,
          AddChar.map_add_eq_mul]
      ring
    simp_rw [hh]
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d), ZMod.card]
    by_cases he : u=t
    · subst u
      simp [mul_comm]
    have hn : r*(t-u) ≠ 0 := fun h =>
      he (sub_eq_zero.mp (hr.mul_right_inj.mp (h.trans (mul_zero r).symm))).symm
    simp [he,hn]
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj',map_sum,sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  simp only [hs,sum_ite_eq',mem_univ,ite_true]

def bucket (S : Finset ℤ) (a : ℤ → ℂ) (t : ZMod d) :=
  ∑ n ∈ S, if (n:ZMod d)=t then a n else 0

theorem bucket_parseval (r : ZMod d) (hr : IsUnit r) (S : Finset ℤ) (a : ℤ → ℂ) :
    (∑ b : ZMod d, ‖∑ n ∈ S, a n * χ (r*b*n)‖^2) =
      (d:ℝ)*∑ t : ZMod d, ‖bucket S a t‖^2 := by
  rw [← parseval r hr]
  refine sum_congr rfl fun b _ => ?_
  simp only [bucket,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

def col (M d g : ℕ) [NeZero M] (S : Finset ℤ) (a : ℤ → ℂ) (b : ZMod M) : ℂ :=
  (∑ n ∈ S, a n * slow M d g n * ZMod.stdAddChar (b*(n:ZMod M))) / (Real.sqrt M : ℂ)

def applied (A : F) (d g : ℕ) (S : Finset ℤ) (a : ℤ → ℂ) :=
  ∑ b : F, R A d g b * col M d g S a b

omit [NeZero d] in
theorem applied_eq (A : F) (hd : d.Coprime M)
    (S : Finset ℤ) (a : ℤ → ℂ) (g : ℕ) :
    applied A d g S a =
      ∑ n ∈ S, a n * J A d n * (ψ (-(n:F)*g*(d:F)⁻¹) * slow M d g n) := by
  simp only [applied,col,← mul_div_assoc,← sum_div, mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [show (∑ b : F, R A d g b*(a n*slow M d g n*ψ (b*n))) =
      (a n*slow M d g n)*(∑ b : F, R A d g b*ψ (b*n)) by
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring]
  rw [mul_div_assoc,row_dft _ _ _ _ ((ZMod.isUnit_iff_coprime d M).mpr hd)]
  ring

/-- Equation (5), with the full L copies of every original Fourier value. -/
theorem positive_square (A : F) (hd : d.Coprime M)
    (S : Finset ℤ) (a : ℤ → ℂ) (L : ℕ) :
    (∑ i ∈ range L, ∑ b : ZMod d, ‖applied A d (angle b i) S a‖^2) =
      (L:ℝ)*d*∑ t : ZMod d, ‖bucket S (fun n => a n * J A d n) t‖^2 := by
  obtain ⟨r,s,h,hs,hr⟩ := inverse_witness hd
  simp_rw [applied_eq A hd, phase h hs]
  rw [show (∑ b : ZMod d, ‖∑ n ∈ S, a n*J A d n * χ ((r:ZMod d)*b*n)‖^2) =
      (d:ℝ)*∑ t : ZMod d, ‖bucket S (fun n => a n * J A d n) t‖^2 from
      bucket_parseval _ hr S (fun n => a n * J A d n)]
  simp [mul_assoc]

/-- §4. Exact amplification under the original Möbius term. -/
theorem peeled_ratio {N W P D a g c E₁ E₂ e j : ℝ} (hW : 0<W) (hP : 0<P)
    (hD : 0<D) (hN : 0<N) (ha : 1≤a) (hg : 1≤g) (hc : 1≤c)
    (h₁ : 1≤E₁) (h₂ : 1≤E₂) (he : 1≤e) (hj : 1≤j) (he' : e≤E₁*E₂) :
    N/(W*D) ≤ (P/(D*c^2*a*g*E₂)) / ((W*P/N*e/(c*a*g*(E₁*E₂))^2)/j) := by
  have h : 1≤j*a*g*E₁ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hj ha) hg) h₁
  have h' := he'.trans (le_mul_of_one_le_left (by positivity) h)
  field_simp
  nlinarith

theorem bucket_isometry (S : Finset ℤ) (a : ℤ → ℂ)
    (hi : Set.InjOn (fun n : ℤ => (n:F)) (S:Set ℤ)) :
    (∑ t : F, ‖bucket S a t‖^2) = ∑ n ∈ S, ‖a n‖^2 := by
  let f := fun n : ℤ => (n:F)
  have hb (n : ℤ) (hn : n∈S) : bucket S a (f n) = a n := by
    unfold bucket
    rw [sum_eq_single_of_mem n hn]
    · simp [f]
    intro m hm hmn
    exact ite_eq_right (fun h => hmn (hi hm hn h))
  calc
    _ = ∑ t ∈ S.image f, ‖bucket S a t‖^2 := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro t _ ht
      have h : bucket S a t=0 := by
        refine sum_eq_zero fun n hn => ?_
        exact ite_eq_right (fun h => ht (mem_image.mpr ⟨n,hn,h⟩))
      simp [h]
    _ = _ := by
      rw [sum_image hi]
      exact sum_congr rfl fun n hn => by rw [hb n hn]

theorem column_norm (S : Finset ℤ) (a : ℤ → ℂ)
    (hi : Set.InjOn (fun n : ℤ => (n:F)) (S:Set ℤ)) :
    (∑ b : F, ‖(∑ n ∈ S, a n * ψ (b*n)) / (Real.sqrt M : ℂ)‖^2) =
      ∑ n ∈ S, ‖a n‖^2 := by
  have hm : (M:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h := bucket_parseval (1:F) isUnit_one S a
  rw [bucket_isometry S a hi] at h
  simp only [one_mul] at h
  simp only [norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg M),← sum_div,h]
  field_simp

theorem angle_count {X Q : ℝ} (hx : 0<X) (hq : X≤Q) :
    let L := (⌊Q/X⌋₊:ℝ)
    1≤L ∧ Q≤2*X*L ∧ L*X≤Q := by
  have he : 1≤Q/X := (one_le_div hx).mpr hq
  have hl : 1≤(⌊Q/X⌋₊:ℝ) := by exact_mod_cast ((Nat.le_floor (by simpa only [Nat.cast_one] using he)) : 1≤⌊Q/X⌋₊)
  have hu := Nat.lt_floor_add_one (Q/X)
  have hd : Q/X≤2*(⌊Q/X⌋₊:ℝ) := by linarith
  refine ⟨hl,?_,(le_div_iff₀ hx).mp (Nat.floor_le (by linarith))⟩
  simpa only [mul_assoc,mul_comm X] using (div_le_iff₀ hx).mp hd

theorem angle_range {X : ℝ} (hx : 0<X) (b : ZMod d) {i L : ℕ} (hi : i<L)
    (hL : (L:ℝ)*X≤M) :
    (angle b i:ℝ)*X/((M:ℝ)*d) ∈ Set.Icc 0 1 := by
  have hm : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
  have hd : (0:ℝ)<d := by exact_mod_cast NeZero.pos d
  have h : (angle b i:ℝ)≤d*L := by exact_mod_cast (angle_lt b hi).le
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_right h hx.le).trans
    (by simpa only [mul_assoc,mul_comm (d:ℝ) (M:ℝ)] using
      mul_le_mul_of_nonneg_left hL hd.le)

theorem window_cost {Q D X L : ℝ} (hd : 0<D) (hx : D≤X)
    (hl : 1≤L) (hq : Q≤2*X*L) :
    (D^2*L + Q*Real.sqrt Q + Real.sqrt Q*(D+D*L))/(D*L) ≤
      D + 4*X*Real.sqrt Q/D := by
  rw [div_le_iff₀ (by positivity)]
  have hb : D+D*L≤2*X*L := by nlinarith
  have ha := mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg Q)
  have hc := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg Q)
  rw [add_mul,← mul_assoc (4*X*Real.sqrt Q/D),div_mul_cancel₀ _ hd.ne']
  nlinarith

#print axioms bucket_isometry
#print axioms column_norm
#print axioms angle_count
#print axioms angle_range
#print axioms window_cost
#print axioms row_dft
#print axioms prime_J
#print axioms angle_cast
#print axioms angle_injective
#print axioms angle_lt
#print axioms inverse_witness
#print axioms phase
#print axioms conj_std
#print axioms parseval
#print axioms bucket_parseval
#print axioms applied_eq
#print axioms positive_square
#print axioms peeled_ratio
end PrimeGap37.PeriodFront.Window



