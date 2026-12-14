import Target168PreRowsCongr
import Target168PreRowsSectors

/-! Song--Yue 80:1638 on one actual slice. Lower cuts U ≤ 2u,2u' allow
the two dyadic shells for the original modulus and its divisor w. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A gamma Window)
variable {g e : ℕ} {V U C0 W : ℝ}
set_option maxHeartbeats 2500000

theorem modulus_scale (a b : Sample g e) (hu : 0 < U)
    (ha : U ≤ 2*a.u.val) (hb : U ≤ 2*b.u.val) :
    U^2 ≤ 4 * (gamma a b:ℝ)^2 * (r0 a b:ℝ) * (f a * (f b:ℝ)) * q a b := by
  have hf : 0 < f a := Nat.gcd_pos_of_pos_left _ a.u.property
  have hf' : 0 < f b := Nat.gcd_pos_of_pos_left _ b.u.property
  have hd : (D a b:ℝ) ≤ (r0 a b:ℝ) * (f a * (f b:ℝ)) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (r0_pos a b) (Nat.mul_pos hf hf')) (D_full_cost a b)
  calc
    U^2 ≤ 2*a.u.val * (2*b.u.val) := by rw [sq]; exact mul_le_mul ha hb hu.le (by positivity)
    _ = 4*(gamma a b:ℝ)^2 * (D a b:ℝ) * q a b := by
      rw [mul_assoc (4*_),← Nat.cast_mul,D_q,Nat.cast_mul,
        ← PreHit.gam_A a b,← PreHit.gam_A' a b,Nat.cast_mul,Nat.cast_mul]
      ring
    _ ≤ 4*(gamma a b:ℝ)^2 * (r0 a b * (f a * (f b:ℝ))) * q a b := by gcongr
    _ = _ := by ring

def height (a b : Sample g e) (U C0 W : ℝ) :=
  64*(C0/t a b)*e*U*(U^2/W)/((gamma a b:ℝ)^2 * W * r0 a b)
def width (a b : Sample g e) (C0 : ℝ) := 4*(C0/t a b)^2/r0 a b

theorem rectangle (a b : Sample g e) (he : 0 < e) (hu : 0 < U) (hc : 0 < C0)
    (hw : 0 < W) (ha : U ≤ 2*a.u.val) (hb : U ≤ 2*b.u.val) :
    4 * height a b U C0 W * width a b C0 / q a b ≤
    4096 * (C0/t a b)^3 * e * U * (f a * (f b:ℝ)) / (W^2 * r0 a b) := by
  have ht : 0 < (t a b:ℝ) := by exact_mod_cast t_pos a b
  have hγ : 0 < (gamma a b:ℝ) := by exact_mod_cast PreHit.gam_pos a b
  have hr : 0 < (r0 a b:ℝ) := by exact_mod_cast r0_pos a b
  have hq : 0 < (q a b:ℝ) := by exact_mod_cast q_pos a b
  let K := 1024*(C0/t a b)^3*e*U/((gamma a b:ℝ)^2*W^2*(r0 a b:ℝ)^2*q a b)
  calc
    _ = K*U^2 := by unfold height width K; field_simp; ring
    _ ≤ K*(4 * (gamma a b:ℝ)^2 * (r0 a b:ℝ) * (f a * (f b:ℝ)) * q a b) :=
      mul_le_mul_of_nonneg_left (modulus_scale a b hu ha hb) (by unfold K; positivity)
    _ = _ := by unfold K; field_simp; ring

structure Rect (V U C0 W : ℝ) (a b x y : Sample g e) : Prop where
  hs : group x = group y
  hsign : sameSign x y
  hx : Window V U C0 x
  hy : Window V U C0 y
  hw : W ≤ (x.s.val*g:ℕ)
  hsq : Squarefree (A x y*A y x)
  hγ : gamma x y = gamma a b
  ht : t x y = t a b
  hr : r0 x y = r0 a b
  hq : q a b = q x y

theorem slice_card {ι : Type*} (I : Finset ι) (a b : Sample g e) (x y : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W)
    (ha : U ≤ 2*a.u.val) (hb : U ≤ 2*b.u.val)
    (hrect : ∀ i ∈ I, Rect V U C0 W a b (x i) (y i))
    (hres : ∀ i ∈ I, ∀ j ∈ I, readDir (x i) (y i) (q a b) = readDir (x j) (y j) (q a b))
    (hsign : ∀ i ∈ I, ∀ j ∈ I,
      (0 ≤ direct (x i) (y i) ∧ 0 ≤ direct (x j) (y j)) ∨
      (direct (x i) (y i) ≤ 0 ∧ direct (x j) (y j) ≤ 0))
    (hsep : ∀ i ∈ I, ∀ j ∈ I,
      (direct (x i) (y i)).natAbs * denom (x j) (y j) =
      (direct (x j) (y j)).natAbs * denom (x i) (y i) → i = j) :
    (I.card:ℝ) ≤ 1 + 4096 * (C0/t a b)^3 * e * U * (f a * (f b:ℝ)) / (W^2 * r0 a b) := by
  have ht := t_pos a b
  have hγ := PreHit.gam_pos a b
  have hr := r0_pos a b
  have hH : 0 < height a b U C0 W := by unfold height; positivity
  have hB : 0 < width a b C0 := by unfold width; positivity
  apply le_trans _ (add_le_add_right (rectangle a b he hu hc hw ha hb) 1)
  apply direction_card I (fun i => (direct (x i) (y i)).natAbs) (fun i => denom (x i) (y i))
    hH hB (q_pos a b) (fun _ _ => denom_pos _ _) _ _ _ hsep
  · intro i hi
    have h := hrect i hi
    simpa only [height,h.ht,h.hγ,h.hr] using
      direct_bound _ _ hg he h.hs h.hsign h.hx h.hy hw h.hw
  · intro i hi
    have h := hrect i hi
    simpa only [width,h.ht,h.hr] using denom_bound _ _ h.hx h.hy
  · intro i hi j hj
    exact cross_mod _ _ _ _ (hrect i hi).hsq (hrect j hj).hsq
      (hrect i hi).hq (hrect j hj).hq (hres i hi j hj) (hsign i hi j hj)

end PrimeGap37.PreRegular
end

