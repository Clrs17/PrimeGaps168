import Target168PreRowsLocal
import Target168PreRowsMultiplicity
/-! Recover the reduced residue coordinatewise from the two physical labels.
A common family of units j is fixed before comparing the observations. -/
noncomputable section
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A z)
variable {g e p m : ℕ}
set_option maxHeartbeats 1800000

theorem q_swap (a b : Sample g e) : q b a = q a b := by
  unfold q D
  rw [mul_comm (A b a),show t b a = t a b from Nat.gcd_comm _ _,mul_comm (coeff b a)]

theorem direct_swap (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) :
    direct b a = direct a b := by
  have hs' : sameSign b a := by
    exact hsign.imp (fun h => h.symm) (fun h => h.symm)
  have h1 : h b a = -h a b := by
    have hd : 0 < a.s.val*g/e :=
      Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos a.s.property hg) a.edvd) he
    have hd' := det_h b a hg he hs.symm hs'
    rw [← show a.s.val = b.s.val from congrArg Prod.fst hs] at hd'
    apply mul_left_cancel₀ (show ((a.s.val*g/e : ℕ):ℤ) ≠ 0 by exact_mod_cast hd.ne')
    rw [hd',mul_neg,det_h a b hg he hs hsign,numerator,numerator,neg_sub]
  have h2 : z b a = -z a b := by
    have hd := PreHit.det_z b a hg he hs.symm
    rw [← show a.s.val = b.s.val from congrArg Prod.fst hs] at hd
    apply mul_left_cancel₀ (show ((a.s.val*g : ℕ):ℤ) ≠ 0 by
      exact_mod_cast (Nat.mul_pos a.s.property hg).ne')
    rw [hd,mul_neg,PreHit.det_z a b hg he hs,PreHit.num,PreHit.num,neg_sub]
  apply mul_left_cancel₀ (show (r0 a b:ℤ) ≠ 0 by exact_mod_cast (r0_pos a b).ne')
  rw [direct,direct,← mul_assoc,← mul_assoc,r0_hr a b hg he hs hsign,
    show r0 a b = r0 b a from Nat.mul_comm _ _,r0_hr b a hg he hs.symm hs',h1,h2,neg_mul_neg]

theorem ratio_swap [Fact p.Prime] (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b) :
    ratio b a p = ratio a b p := by
  rw [ratio,ratio,direct_swap a b hg he hs hsign,show denom b a = denom a b from Nat.mul_comm _ _]

theorem leg_dvd (a b : Sample g e) (hsq : Squarefree (A a b*A b a))
    (hp : p ∣ q a b) (hA : p ∣ A a b) : p ∣ a.u.val / f a := by
  have hd : p ∣ a.u.val := hA.trans (PreHit.gam_A a b ▸ dvd_mul_left _ _)
  have hw := (a.coprimeU.coprime_dvd_left hd).coprime_dvd_right a.edvd
  have hc : Nat.Coprime p a.c₀.natAbs := by
    rw [← t_coeff a b]
    exact ((q_cop a b hsq).coprime_dvd_left hp).coprime_dvd_right
      (Nat.mul_dvd_mul_left _ (dvd_mul_right _ _))
  have hf : Nat.Coprime p (f a) :=
    (hw.mul_right hc).coprime_dvd_right (Nat.gcd_dvd_right _ _)
  apply hf.dvd_of_dvd_mul_left
  rwa [Nat.mul_div_cancel' (show f a ∣ a.u.val from Nat.gcd_dvd_left _ _)]

def leg (a : Sample g e) (n : ℕ+) (j : ∀ p : ℕ, (ZMod p)ˣ) (ρ : UnitAt n) :=
  n.val = a.u.val / f a ∧ ∀ p : ℕ, p.Prime → ∀ hp : p ∣ n.val,
    rowEq a ((j p).val) (ZMod.castHom hp (ZMod p) ρ.val)

def Seen (a b : Sample g e) (m : ℕ) (n : ℕ+ × ℕ+) (j : ∀ p : ℕ, (ZMod p)ˣ) (ρ : Both n) :=
  group a = group b ∧ sameSign a b ∧ m = q a b ∧ Squarefree (A a b*A b a) ∧
    leg a n.1 j ρ.1 ∧ leg b n.2 j ρ.2

theorem physical_left [hp' : Fact p.Prime] (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group a = group b) (hsign : sameSign a b)
    (hsq : Squarefree (A a b*A b a)) (hp : p ∣ q a b) (hA : p ∣ A a b)
    {n : ℕ+} {j : ∀ p : ℕ, (ZMod p)ˣ} {ρ : UnitAt n} (hl : leg a n j ρ) :
    ∃ hd : p ∣ n.val, (j p).val * ratio a b p =
    ZMod.castHom hd (ZMod p) ρ.val * (sign a:ZMod p) * e^2 * t a b *
      (((a.u.val/p:ℕ):ZMod p)*(A b a:ZMod p))^2 := by
  have hd : p ∣ n.val := by rw [hl.1]; exact leg_dvd a b hsq hp hA
  exact ⟨hd, observed a b hg he hs hsign hsq hp hA _ _ (hl.2 p hp'.out hd)⟩

abbrev Dir (m : ℕ) := ∀ p : {p // p ∈ m.primeFactors}, ZMod p.val
def readDir (a b : Sample g e) (m : ℕ) : Dir m :=
  fun p =>
    letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    ratio a b p.val

end PrimeGap37.PreRegular
end

