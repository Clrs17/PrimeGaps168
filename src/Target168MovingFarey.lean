import Mathlib

/-!
The integer part of §1 and §2 of research/dhl38/target168_moving_farey.md.
Here j is the n of the original positive form in incidence_and_many_primes.tex,
a is the signed determinant, e is the row modulus, H encodes its additive twist.
The dual variable x is an integer, not the large asymptotic parameter.
-/

namespace PrimeGap37.MovingFarey

variable {q e j γ c B H A d z : ℤ}

/-- Exact change of variables on a primitive row, before the Fourier step. -/
theorem primitive_row (hc : e ∣ γ*c+1) (a : ℤ) :
    e ∣ j-γ*a ↔ e ∣ a+c*j := by
  constructor
  · intro h
    rw [show a+c*j = c*(j-γ*a)+(γ*c+1)*a by ring]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hc _)
  · intro h
    rw [show j-γ*a = (γ*c+1)*j-γ*(a+c*j) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hc _) (dvd_mul_of_dvd_right h _)

def freq (q e d z H m : ℤ) : ℤ := q*m-e*(d*z+H)

theorem freq_correction (hd : q ∣ e*d-1) (x : ℤ) :
    q ∣ x+e*(d*z+H) ↔ q ∣ x+z+e*H := by
  have h : q ∣ (e*d-1)*z := dvd_mul_of_dvd_left hd _
  constructor
  · intro hx
    convert dvd_sub hx h using 1
    ring
  · intro hx
    convert dvd_add hx h using 1
    ring

/-- On the original unit mask the transformed congruence determines one coset. -/
theorem pole_coset (hz : q ∣ (j+e*B)*z-A)
    (hu : IsCoprime q (j+e*B)) (x : ℤ) :
    q ∣ (j+e*B)*(x+e*H)+A ↔ q ∣ x+z+e*H := by
  constructor
  · intro hx
    apply hu.dvd_of_dvd_mul_left
    convert dvd_add hx hz using 1
    ring
  · intro hx
    convert dvd_sub (dvd_mul_of_dvd_right hx (j+e*B)) hz using 1
    ring

theorem mode_iff (hd : q ∣ e*d-1) (hz : q ∣ (j+e*B)*z-A)
    (hu : IsCoprime q (j+e*B)) (x : ℤ) :
    q ∣ (j+e*B)*(x+e*H)+A ↔ ∃ m, freq q e d z H m=x := by
  rw [pole_coset hz hu,← freq_correction hd]
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m, by rw [freq, ←hm]; ring⟩
  · rintro ⟨m,rfl⟩
    exact ⟨m,by rw [freq]; ring⟩

/-- No mode is dropped, even if the shifted congruence has a zero frequency. -/
noncomputable def modeEquiv (hq : q ≠ 0) (hd : q ∣ e*d-1) (hz : q ∣ (j+e*B)*z-A)
    (hu : IsCoprime q (j+e*B)) (H : ℤ) :
    ℤ ≃ {x : ℤ // q ∣ (j+e*B)*(x+e*H)+A} :=
  Equiv.ofBijective
    (fun m => ⟨freq q e d z H m, (mode_iff hd hz hu _).mpr ⟨m,rfl⟩⟩) (by
      constructor
      · intro m n h
        have u : freq q e d z H m = freq q e d z H n := congrArg Subtype.val h
        exact mul_left_cancel₀ hq (sub_left_inj.mp u)
      · intro x
        obtain ⟨m,hm⟩ := (mode_iff hd hz hu x.1).mp x.2
        exact ⟨m,Subtype.ext hm⟩)

/-- After the bijection the angular phase has numerator -c * q⁻¹ * j * x mod e. -/
theorem product_phase {b : ℤ} (hb : e ∣ b*q-1) (c j d z H m : ℤ) :
    -c*j*m ≡ -c*b*j*freq q e d z H m [ZMOD e] := by
  rw [Int.modEq_iff_dvd]
  convert dvd_add (dvd_mul_of_dvd_left hb (-c*j*m))
    (dvd_mul_right e (c*b*j*(d*z+H))) using 1
  unfold freq
  ring

/-- The original unit conditions are forced separately by the transformed product. -/
theorem product_units {x : ℤ} (hA : IsCoprime q A)
    (hx : q ∣ (j+e*B)*(x+e*H)+A) :
    IsCoprime q (j+e*B) ∧ IsCoprime q (x+e*H) := by
  obtain ⟨u,v,h⟩ := hA
  obtain ⟨k,hk⟩ := hx
  constructor
  · refine ⟨u+v*k,-v*(x+e*H),?_⟩
    linear_combination h - v*hk
  · refine ⟨u+v*k,-v*(j+e*B),?_⟩
    linear_combination h - v*hk

/-- At the unchanged primes the product equals -A, even for overlapping shifts. -/
theorem fixed_product {R W x : ℤ} (hB : R ∣ B) (hH : R ∣ H)
    (h : R*W ∣ (j+e*B)*(x+e*H)+A) : R ∣ j*x+A := by
  have h₁ := dvd_trans (dvd_mul_right R W) h
  convert dvd_sub h₁ (dvd_add (dvd_mul_of_dvd_right hB (e*x))
    (dvd_mul_of_dvd_right hH (e*(j+e*B)))) using 1
  ring

/-- Exact row test, including the quadratic term when the shifted parts meet. -/
theorem variable_product {R W x n b h : ℤ} (hr : R ≠ 0)
    (hn : j*x+A = R*n) (e : ℤ) :
    R*W ∣ (j+e*(R*b))*(x+e*(R*h))+A ↔
      W ∣ n+e*(b*x+h*j)+e^2*R*b*h := by
  rw [show (j+e*(R*b))*(x+e*(R*h))+A =
    R*(n+e*(b*x+h*j)+e^2*R*b*h) by linear_combination hn]
  exact mul_dvd_mul_iff_left hr

theorem disjoint_shifts {R W x n b h : ℤ} (hr : R ≠ 0)
    (hn : j*x+A = R*n) (hs : W ∣ R*b*h) (e : ℤ) :
    R*W ∣ (j+e*(R*b))*(x+e*(R*h))+A ↔ W ∣ n+e*(b*x+h*j) := by
  rw [variable_product hr hn]
  have hq : W ∣ e^2*R*b*h := by
    convert dvd_mul_of_dvd_right hs (e^2) using 1
    ring
  exact ⟨fun ha => by simpa using dvd_sub ha hq,fun ha => dvd_add ha hq⟩

theorem same_row {W n s l r : ℤ} (hs : IsCoprime W s)
    (hl : W ∣ n+l*s) (hr : W ∣ n+r*s) : l ≡ r [ZMOD W] := by
  rw [Int.modEq_iff_dvd]
  apply hs.dvd_of_dvd_mul_right
  convert dvd_sub hr hl using 1
  ring

/-- The angular frequency always retains the row unit from both CRT factors. -/
theorem lifted_angle {R W x n b : ℤ} (hn : j*x+A=R*n)
    (hb : e ∣ b*(R*W)-1) (c : ℤ) :
    -c*b*j*x = c*b*A-c*(b*R)*n ∧ (b*R)*W ≡ 1 [ZMOD e] := by
  constructor
  · linear_combination -c*b*hn
  · symm
    rwa [Int.modEq_iff_dvd,mul_assoc]

#print axioms primitive_row
#print axioms freq_correction
#print axioms pole_coset
#print axioms mode_iff
#print axioms product_phase
#print axioms product_units
#print axioms fixed_product
#print axioms variable_product
#print axioms disjoint_shifts
#print axioms same_row
#print axioms lifted_angle
end PrimeGap37.MovingFarey
