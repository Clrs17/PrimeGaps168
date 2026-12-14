import Target168PreFlatRoots
import Target168PreFlatFixed
import Target168PreFlatLocal
/-! Apply FKM only on the normal locus of the actual line.
When a short label vanishes modulo p the corrected column vanishes. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

open PeriodFront.Window
theorem good_prime [hp : Fact p.Prime] {B : ℝ} (hb : 0 ≤ B)
    (hw : WeilTwo) (hf : FKM B) (a b : Sample g e) (J : Roots)
    (ρ : UnitAt (modulus a)) (τ : UnitAt (modulus b))
    (ha : Squarefree a.u.val) (hb' : Squarefree b.u.val)
    (hla : leg a (modulus a) J ρ) (hlb : leg b (modulus b) J τ)
    (hp' : p ∣ gamma a b) (r s z : ℤ) (m n : ℕ)
    (hz : (A b a:ℤ)*r - (A a b:ℤ)*s = ((a.s.val*g:ℕ):ℤ)*z)
    (hn : ¬p ∣ z.natAbs) (hΔ : ¬p ∣ ((m:ℤ)-n).natAbs)
    (hF : ¬p ∣ f a * f b) :
    ‖prime_transform p (lineFour a b J r s m n) 0‖ ≤ (108+B)*Real.sqrt p := by
  have hγ : p ∣ gamma b a := by rw [gamma,Nat.gcd_comm]; exact hp'
  obtain ⟨hd,hu⟩ := good_gam a b ha hp' (fun h => hF (dvd_mul_of_dvd_left h _))
  obtain ⟨hd',hv⟩ := good_gam b a hb' hγ (fun h => hF (dvd_mul_of_dvd_right h _))
  have hc := lead_ne a J ρ hla hd
  have hc' := lead_ne b J τ hlb hd'
  have hne : (n : ZMod p) ≠ m := by
    intro he
    have h : (Int.cast ((m:ℤ)-n) : ZMod p) = 0 := by simp [he]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact hΔ (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h)
  rw [loc_sum]
  simp only [lineFour,vary,entry,hd,hd',ite_true,mul_add,← mul_assoc]
  exact corrected_sum hb hw hf _ _ _ _ _ _ (mul_ne_zero hc hu) (mul_ne_zero hc' hv)
    (separate a b hp' r s z hz hn _ _ hc hc') hne

theorem bad_prime [hp : Fact p.Prime] (hw : WeilTwo)
    (a b : Sample g e) (J : Roots) (r s : ℤ) (m n : ℕ) :
    ‖prime_transform p (lineFour a b J r s m n) 0‖ ≤ 81*(p:ℝ) := by
  rw [loc_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ _k : ZMod p, (3:ℝ)*3*3*3) ?_ ?_
  · refine sum_le_sum fun k _ => ?_
    rw [lineFour,sq_norm]
    unfold vary
    exact mul_le_mul (mul_le_mul (mul_le_mul (entry_bound hw _ _ _ _)
      (entry_bound hw _ _ _ _) (norm_nonneg _) (by norm_num)) (entry_bound hw _ _ _ _)
      (norm_nonneg _) (by norm_num)) (entry_bound hw _ _ _ _) (norm_nonneg _) (by norm_num)
  · rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    exact le_of_eq (by ring)
#print axioms good_prime
#print axioms bad_prime

end PrimeGap37.PreFlat
end
