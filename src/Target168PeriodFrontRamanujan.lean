import Mathlib

/-! target168_periodfront_gram.md §4. The primitive ramification t
and Möbius factor f are kept before applying Cauchy to the original
scalar. These lemmas hold for every coherent unit class. -/
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical
namespace PrimeGap37.PeriodFront.Gram

variable {f E : ℕ}

def fstPart (h : f.Coprime E) (χ : AddChar (ZMod (f*E)) ℂ) :
    AddChar (ZMod f) ℂ where
  toFun x := χ ((ZMod.chineseRemainder h).symm (x,0))
  map_zero_eq_one' := by
    change χ ((ZMod.chineseRemainder h).symm 0) = 1
    simp
  map_add_eq_mul' x y := by
    rw [show ((x+y,0):ZMod f × ZMod E) = (x,0)+(y,0) by simp,
      map_add,AddChar.map_add_eq_mul]

def sndPart (h : f.Coprime E) (χ : AddChar (ZMod (f*E)) ℂ) :
    AddChar (ZMod E) ℂ where
  toFun x := χ ((ZMod.chineseRemainder h).symm (0,x))
  map_zero_eq_one' := by
    change χ ((ZMod.chineseRemainder h).symm 0) = 1
    simp
  map_add_eq_mul' x y := by
    rw [show ((0,x+y):ZMod f × ZMod E) = (0,x)+(0,y) by simp,
      map_add,AddChar.map_add_eq_mul]

theorem fst_injective (h : f.Coprime E) {χ : AddChar (ZMod (f*E)) ℂ}
    (hc : Function.Injective χ) : Function.Injective (fstPart h χ) := by
  intro x y H
  exact congrArg Prod.fst ((ZMod.chineseRemainder h).symm.injective (hc H))

theorem snd_injective (h : f.Coprime E) {χ : AddChar (ZMod (f*E)) ℂ}
    (hc : Function.Injective χ) : Function.Injective (sndPart h χ) := by
  intro x y H
  exact congrArg Prod.snd ((ZMod.chineseRemainder h).symm.injective (hc H))

theorem crt_factor [NeZero f] [NeZero E] (h : f.Coprime E)
    (χ : AddChar (ZMod (f*E)) ℂ) (G : ZMod E → ℂ) :
    (∑ u : ZMod (f*E), if IsUnit u then χ u * G ((ZMod.chineseRemainder h u).2) else 0) =
      (∑ a : ZMod f, if IsUnit a then fstPart h χ a else 0) *
      (∑ b : ZMod E, if IsUnit b then sndPart h χ b * G b else 0) := by
  rw [← Equiv.sum_comp (ZMod.chineseRemainder h).symm.toEquiv,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have hd : χ ((ZMod.chineseRemainder h).symm (a,b)) = fstPart h χ a * sndPart h χ b := by
    change _ = χ ((ZMod.chineseRemainder h).symm (a,0)) * χ ((ZMod.chineseRemainder h).symm (0,b))
    rw [← AddChar.map_add_eq_mul,← map_add]
    simp
  simp only [RingEquiv.toEquiv_eq_coe,RingEquiv.coe_toEquiv, RingEquiv.apply_symm_apply,
    MulEquiv.isUnit_map,Prod.isUnit_iff,hd]
  by_cases ha : IsUnit a <;> by_cases hb : IsUnit b <;> simp [ha,hb,mul_assoc]

theorem sum_prime {p : ℕ} [Fact p.Prime] (χ : AddChar (ZMod p) ℂ)
    (hc : Function.Injective χ) :
    (∑ a : ZMod p, if IsUnit a then χ a else 0) = -1 := by
  have hn : χ ≠ 1 := by
    intro h
    exact zero_ne_one (hc (show χ 0 = χ 1 by rw [h]; rfl))
  have hs := AddChar.sum_eq_zero_of_ne_one hn
  rw [← sum_erase_add _ _ (mem_univ (0:ZMod p)),AddChar.map_zero_eq_one] at hs
  rw [← sum_erase_add _ _ (mem_univ (0:ZMod p))]
  simp only [isUnit_iff_ne_zero,ne_eq,not_true_eq_false,ite_false,add_zero]
  rw [← eq_neg_of_add_eq_zero_left hs]
  exact sum_congr rfl (fun _ hx => ite_eq_left (mem_erase.mp hx).1)

theorem ramanujan (n : ℕ) [nz : NeZero n] (hn : Squarefree n) (χ : AddChar (ZMod n) ℂ)
    (hc : Function.Injective χ) :
    (∑ a : ZMod n, if IsUnit a then χ a else 0) = (μ n:ℂ) := by
  induction n using induction_on_primes generalizing nz with
  | zero => exact (hn.ne_zero rfl).elim
  | one =>
    have h0 : (0:ZMod 1)=1 := Subsingleton.elim _ _
    have hterms : ∀ a : ZMod 1, (if IsUnit a then χ a else 0) = 1 := by
      intro a
      rw [show a=0 from Subsingleton.elim _ _,
        ite_eq_left (show IsUnit (0:ZMod 1) by rw [h0]; exact isUnit_one)]
      simp
    simp_rw [hterms]
    simp
  | prime_mul p n hp ih =>
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero n := ⟨hn.of_mul_right.ne_zero⟩
    have h := Nat.coprime_of_squarefree_mul hn
    have hr := crt_factor h χ (fun _ => 1)
    simp only [mul_one] at hr
    rw [hr,sum_prime _ (fst_injective h hc),ih hn.of_mul_right _ (snd_injective h hc),
      isMultiplicative_moebius.map_mul_of_coprime h,moebius_apply_prime hp]
    push_cast
    rfl

/-- Exact collapse of the f-component. The residue class read by the
remaining physical sum is only the second projection modulo E. -/
theorem remove_f [NeZero f] [NeZero E] (h : f.Coprime E)
    (hf : Squarefree f) (χ : AddChar (ZMod (f*E)) ℂ) (hc : Function.Injective χ)
    (G : ZMod E → ℂ) :
    (μ f:ℂ) * (∑ u : ZMod (f*E),
      if IsUnit u then χ u * G ((ZMod.chineseRemainder h u).2) else 0) =
      (∑ b : ZMod E, if IsUnit b then sndPart h χ b * G b else 0) := by
  rw [crt_factor h,ramanujan f hf _ (fst_injective h hc),← mul_assoc,← sq]
  have hx : (μ f:ℂ)^2=1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hf
  rw [hx,one_mul]

theorem scalar_injective {n : ℕ} [NeZero n] (a : ZMod n) (ha : IsUnit a) :
    Function.Injective ((ZMod.stdAddChar : AddChar (ZMod n) ℂ).mulShift a) := by
  intro x y hh
  have hx : a*x=a*y := ZMod.injective_stdAddChar hh
  exact ha.mul_right_inj.mp hx

theorem zero_trace [NeZero E] (hE : Squarefree E) (χ : AddChar (ZMod E) ℂ)
    (hc : Function.Injective χ) (J : ZMod E) (C : ℂ) :
    (∑ b : ZMod E, if IsUnit b then χ b * (if (0:ZMod E) = b*J then C else 0)
      else 0) = if J = 0 then (μ E:ℂ)*C else 0 := by
  by_cases h : J=0
  · rw [ite_eq_left h,← ramanujan E hE _ hc,sum_mul]
    refine sum_congr rfl fun b _ => ?_
    simp [h,ite_mul]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun b _ => ?_
    by_cases hb : IsUnit b
    · have hne : (0:ZMod E) ≠ b*J := by
        intro hh
        exact h (hb.mul_right_inj.mp (by rw [← hh,mul_zero]))
      simp [hne]
    simp [hb]

theorem scaled_line {t f : ℤ} (ht : t ≠ 0) (hf : f ≠ 0) (E J Y γ : ℤ) :
    t*f*Y ≡ t*γ*(f*J) [ZMOD t*f*E] ↔ Y ≡ γ*J [ZMOD E] := by
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  rw [show t*γ*(f*J)-t*f*Y = t*f*(γ*J-Y) by ring,
    mul_dvd_mul_iff_left (mul_ne_zero ht hf)]

theorem scaled_phase {m : ℕ} (A B t f E J Y ti fi ei zi : ZMod m)
    (ht : t*ti=1) (hf : f*fi=1) :
    A*(t*f*Y)*(ti*fi*ei)*(fi*zi) = (A*fi)*Y*ei*zi ∧
      f*J+B*(t*f*E) = f*(J+t*B*E) := by
  constructor
  · linear_combination A*Y*f*fi^2*ei*zi*ht + A*Y*fi*ei*zi*hf
  · ring

#print axioms fst_injective
#print axioms snd_injective
#print axioms crt_factor
#print axioms sum_prime
#print axioms ramanujan
#print axioms remove_f
#print axioms scalar_injective
#print axioms zero_trace
#print axioms scaled_line
#print axioms scaled_phase
end PrimeGap37.PeriodFront.Gram



