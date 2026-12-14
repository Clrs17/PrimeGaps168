import Mathlib
/-! target168_periodfront_incidence.md §1, the original 182 incidence
matrix, the cleared quadratic, complete counts and Paley correlations. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "χ" => quadraticChar (ZMod p)

def incidence (A e g b : F) : ℂ :=
  if e*g+e^2*b=0 then 0 else ZMod.stdAddChar (A/(e*g+e^2*b))

theorem incidence_slope {e : F} (he : e ≠ 0) (A g b : F) :
    incidence A e g b = if b= -g/e then 0 else ZMod.stdAddChar ((A/e^2)/(b-(-g/e))) := by
  have h : e*g+e^2*b=e^2*(b-(-g/e)) := by
    field_simp
    ring
  have eq : e*g+e^2*b=0 ↔ b= -g/e := by
    rw [h,mul_eq_zero,or_iff_right (pow_ne_zero _ he),sub_eq_zero]
  unfold incidence
  simp only [eq]
  rw [h,div_div]

def coefA (x y u w : F) := u+w-x-y
def coefB (x y u w : F) := x*y-u*w
def coefC (x y u w : F) := (x+y)*u*w-(u+w)*x*y
def prod4 (x y u w : F) := (x-u)*(x-w)*(y-u)*(y-w)
def polePoly (x y u w z : F) :=
  coefA x y u w*z^2+2*coefB x y u w*z+coefC x y u w

theorem clear_poles {x y u w z : F} (hx : x ≠ z) (hy : y ≠ z)
    (hu : u ≠ z) (hw : w ≠ z) :
    1/(x-z)+1/(y-z)=1/(u-z)+1/(w-z) ↔ polePoly x y u w z=0 := by
  have hx' := sub_ne_zero.mpr hx
  have hy' := sub_ne_zero.mpr hy
  have hu' := sub_ne_zero.mpr hu
  have hw' := sub_ne_zero.mpr hw
  unfold polePoly coefA coefB coefC
  field_simp
  constructor <;> intro H <;> linear_combination H

theorem incidence_discriminant (x y u w : F) :
    coefB x y u w ^ 2-coefA x y u w*coefC x y u w = prod4 x y u w := by
  unfold coefA coefB coefC prod4
  ring

private theorem count_monic {a : F} (h : a ≠ 0) (b c : F) (hodd : ringChar F ≠ 2) :
    (#{z : F | a*z^2+2*b*z+c=0} : ℤ) = χ (b^2-a*c)+1 := by
  rw [←quadraticChar_card_sqrts hodd, Set.toFinset_ofPred]
  have H (z : F) : a*z^2+2*b*z+c=0 ↔ (a*z+b)^2=b^2-a*c := by
    rw [←mul_right_inj' h,mul_zero]
    constructor <;> intro G <;> linear_combination G
  congr 1
  refine card_nbij' (fun z => a*z+b) (fun z => (z-b)/a) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (H z).mp (mem_filter.mp hz).2⟩
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _, (H _).mpr ?_⟩
    rw [mul_div_cancel₀ _ h,sub_add_cancel]
    exact (mem_filter.mp hz).2
  · intro z _
    dsimp
    rw [add_sub_cancel_right,mul_div_cancel_left₀ _ h]
  · intro z _
    dsimp
    rw [mul_div_cancel₀ _ h,sub_add_cancel]

theorem count_finite_poly (hodd : ringChar F ≠ 2) {x y u w : F} (hd : prod4 x y u w ≠ 0) :
    (#{z : F | polePoly x y u w z=0} : ℤ) =
      χ (prod4 x y u w)+1-(if x+y=u+w then 1 else 0) := by
  have ha : coefA x y u w=0 ↔ x+y=u+w := by
    unfold coefA
    constructor <;> intro h <;> linear_combination -h
  by_cases h : coefA x y u w=0
  · have eq := incidence_discriminant x y u w
    rw [h,zero_mul,sub_zero] at eq
    have h2 : (2:F) ≠ 0 := by
      exact Ring.two_ne_zero hodd
    have hb : coefB x y u w ≠ 0 := by
      intro z
      apply hd
      rw [←eq,z,sq,zero_mul]
    have hc : χ (prod4 x y u w)=1 := (quadraticChar_one_iff_isSquare hd).mpr
      ⟨_,eq.symm.trans (pow_two _)⟩
    have he : (univ.filter fun z : F => polePoly x y u w z=0) =
        ({-coefC x y u w/(2*coefB x y u w)} : Finset F) := by
      ext z
      simp only [mem_filter_univ,mem_singleton,polePoly,h,zero_mul,zero_add,
        eq_div_iff (mul_ne_zero h2 hb)]
      constructor <;> intro G <;> linear_combination G
    rw [he,card_singleton, hc,ite_eq_left (ha.mp h)]
    norm_num
  · unfold polePoly
    rw [count_monic h _ _ hodd, incidence_discriminant, ite_eq_right (mt ha.mpr h),sub_zero]

theorem paley_distinct (hodd : ringChar F ≠ 2) {x y : F} (hxy : x ≠ y) :
    (∑ z : F, χ (x-z)*χ (y-z)) = -1 := by
  have h : (∑ z ∈ univ.erase (1:F), χ z) = -1 := by
    have h0 := quadraticChar_sum_zero hodd
    rw [←sum_erase_add _ _ (mem_univ (1:F)),map_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [←h]
  conv_lhs => rw [← sum_erase_add _ _ (mem_univ y),sub_self,
                  quadraticChar_zero,mul_zero,add_zero]
  let f (z : F) := (x-z)/(y-z)
  let g (t : F) := (x-t*y)/(1-t)
  have H {z : F} (h : z ≠ y) : f z ≠ 1 := by
    unfold f
    rw [Ne,div_eq_iff (sub_ne_zero.mpr (Ne.symm h)),one_mul]
    exact fun bad => hxy (by linear_combination bad)
  have K {t : F} (h : t ≠ 1) : g t ≠ y := by
    unfold g
    rw [Ne,div_eq_iff (sub_ne_zero.mpr (Ne.symm h))]
    intro eq
    exact hxy (by linear_combination eq)
  refine sum_nbij' f g ?_ ?_ ?_ ?_ ?_
  · exact fun _ hz => mem_erase.mpr ⟨H (mem_erase.mp hz).1,mem_univ _⟩
  · exact fun _ ht => mem_erase.mpr ⟨K (mem_erase.mp ht).1,mem_univ _⟩
  · intro z hz
    have hy := (mem_erase.mp hz).1
    have hy' := sub_ne_zero.mpr (Ne.symm hy)
    unfold g
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm (H hy)))]
    unfold f
    field_simp
    ring
  · intro t ht
    have h1 := (mem_erase.mp ht).1
    have h1' := sub_ne_zero.mpr (Ne.symm h1)
    unfold f
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm (K h1)))]
    unfold g
    field_simp
    ring
  · intro z hz
    have hy := sub_ne_zero.mpr (Ne.symm (mem_erase.mp hz).1)
    have hsq : χ ((y-z)^2)=1 := (quadraticChar_one_iff_isSquare (pow_ne_zero 2 hy)).mpr
      ⟨_,pow_two _⟩
    rw [←map_mul,show (x-z)*(y-z)=f z*(y-z)^2 by unfold f; field_simp,
      map_mul,hsq,mul_one]

theorem paley_gram (hodd : ringChar F ≠ 2) (x y : F) :
    (∑ z : F, χ (x-z)*χ (y-z)) = (if x=y then (p:ℤ) else 0)-1 := by
  by_cases h : x=y
  · subst y
    rw [ite_eq_left rfl]
    have e (z : F) : χ (x-z)*χ (x-z) = if z=x then (0:ℤ) else 1 := by
      split
      next h => simp [h]
      next h =>
        have hne := sub_ne_zero.mpr (Ne.symm h)
        rw [←map_mul,quadraticChar_one_iff_isSquare (mul_ne_zero hne hne)]
        exact ⟨_,rfl⟩
    simp_rw [e]
    rw [←sum_erase_add _ _ (mem_univ x),ite_eq_left rfl,add_zero]
    have eq : (∑ z ∈ univ.erase x, if z=x then (0:ℤ) else 1) =
        ∑ _z ∈ univ.erase x, (1:ℤ) :=
      sum_congr rfl (fun _ hz => ite_eq_right (mem_erase.mp hz).1)
    rw [eq,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ x),card_univ,
      ZMod.card,Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one]
  · rw [ite_eq_right h,zero_sub]
    exact paley_distinct hodd h

#print axioms incidence_slope
#print axioms clear_poles
#print axioms incidence_discriminant
#print axioms count_finite_poly
#print axioms paley_distinct
#print axioms paley_gram
end PrimeGap37.PeriodFront
