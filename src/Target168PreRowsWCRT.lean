import Target168PreRowsWCube
/-! CRT on the true units, including a modulus-one factor. -/
noncomputable section
open Finset
namespace PrimeGap37.PreShared
open PreW
variable {w r e p : ℕ}
set_option maxHeartbeats 1200000

def down (hd : r ∣ w) : Unit w →* Unit r :=
  Units.map (ZMod.castHom hd (ZMod r)).toMonoidHom

theorem down_val (hd : r ∣ w) (t : Unit w) :
    (down hd t).val = ZMod.castHom hd (ZMod r) t.val := rfl

theorem down_down (hp : p ∣ r) (hr : r ∣ w) (t : Unit w) :
    down hp (down hr t) = down (hp.trans hr) t := by
  apply Units.ext
  rw [down_val,down_val,down_val,← RingHom.comp_apply,ZMod.castHom_comp]

theorem split_inj (hc : Nat.Coprime r e) :
    Function.Injective (fun t : Unit (r*e) =>
      (down (dvd_mul_right r e) t,down (dvd_mul_left e r) t)) := by
  intro x y he
  have h1 := congrArg (fun a : Unit r × Unit e => a.1.val) he
  have h2 := congrArg (fun a : Unit r × Unit e => a.2.val) he
  have h3 : (RingHom.fst (ZMod r) (ZMod e)).comp (ZMod.chineseRemainder hc).toRingHom =
      ZMod.castHom (dvd_mul_right r e) (ZMod r) := RingHom.ext_zmod _ _
  have h4 : (RingHom.snd (ZMod r) (ZMod e)).comp (ZMod.chineseRemainder hc).toRingHom =
      ZMod.castHom (dvd_mul_left e r) (ZMod e) := RingHom.ext_zmod _ _
  apply Units.ext
  apply (ZMod.chineseRemainder hc).injective
  apply Prod.ext
  · change ZMod.castHom _ (ZMod r) x.val = ZMod.castHom _ (ZMod r) y.val at h1
    rw [← h3] at h1
    exact h1
  · change ZMod.castHom _ (ZMod e) x.val = ZMod.castHom _ (ZMod e) y.val at h2
    rw [← h4] at h2
    exact h2

theorem split_sum [NeZero r] [NeZero e] (hc : Nat.Coprime r e)
    (F : Unit r → Unit e → ℝ) :
    ∑ t : Unit (r*e), F (down (dvd_mul_right r e) t) (down (dvd_mul_left e r) t) =
      ∑ a, ∑ b, F a b := by
  let f := fun t : Unit (r*e) => (down (dvd_mul_right r e) t,down (dvd_mul_left e r) t)
  have h : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨split_inj hc,by rw [Fintype.card_prod]; simp only [PreW.Unit,ZMod.card_units_eq_totient,
      Nat.totient_mul hc]⟩
  exact (Fintype.sum_equiv (Equiv.ofBijective f h) _ (fun u => F u.1 u.2)
    (fun _ => rfl)).trans (Fintype.sum_prod_type _)

theorem quotient_sum [NeZero e] (F : Unit e → ℝ) :
    ∑ i : Unit e, ∑ j : Unit e, F (i/j) = (e.totient:ℝ) * ∑ t, F t := by
  rw [sum_comm]
  have h (j : Unit e) : ∑ i, F (i/j) = ∑ t, F t :=
    Fintype.sum_equiv (Equiv.divRight j) _ _ (fun _ => rfl)
  simp_rw [h,sum_const,card_univ,nsmul_eq_mul]
  rw [ZMod.card_units_eq_totient]

end PrimeGap37.PreShared
end
