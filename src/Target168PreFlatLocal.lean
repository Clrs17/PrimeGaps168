import Target168PreFlatPerturb
/-! Rank two estimate with the same two roots and two independent
short labels, including all zero extensions. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

theorem uncorrected_zero [hp : Fact p.Prime] : uncorrected p 0 = 0 := by
  simp [uncorrected,hp.out]

theorem corrected_sum [hp : Fact p.Prime] {B : ℝ} (hb : 0 ≤ B)
    (hw : WeilTwo) (hf : FKM B) (a b r s m n : ZMod p)
    (ha : a ≠ 0) (hb' : b ≠ 0) (hr : a*s ≠ b*r) (hn : n ≠ m) :
    ‖∑ k : ZMod p, squareLocal (corrAt p (r+a*k) m)
      (corrAt p (s+b*k) m) (corrAt p (r+a*k) n)
      (corrAt p (s+b*k) n)‖ ≤ (108+B) * Real.sqrt p := by
  let F := fun k : ZMod p => squareLocal (corrAt p (r+a*k) m)
    (corrAt p (s+b*k) m) (corrAt p (r+a*k) n) (corrAt p (s+b*k) n)
  let G := fun k : ZMod p => squareLocal (uncorrected p ((r+a*k)/m))
    (uncorrected p ((s+b*k)/m)) (uncorrected p ((r+a*k)/n))
    (uncorrected p ((s+b*k)/n))
  have h : ‖∑ k, G k‖ ≤ B * Real.sqrt p := by
    by_cases hm : m = 0
    · simp [G,hm,squareLocal,uncorrected_zero]; positivity
    by_cases hn' : n = 0
    · simp [G,hn',squareLocal,uncorrected_zero]; positivity
    exact hf p a b r s m n ha hb' hr hm hn' hn
  refine (norm_le_norm_sub_add (∑ k, F k) (∑ k, G k)).trans ?_
  rw [← sum_sub_distrib,add_mul]
  refine add_le_add ((norm_sum_le _ _).trans ?_) h
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  refine (sum_le_sum (fun k _ => corrected_four hw (r+a*k) (s+b*k) m n)).trans ?_
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_div_cancel₀ _
    (zero_lt_one.trans_le h1).ne']
  exact le_mul_of_one_le_right (by norm_num) (Real.one_le_sqrt.mpr h1)
#print axioms corrected_sum

end PrimeGap37.PreFlat
end

