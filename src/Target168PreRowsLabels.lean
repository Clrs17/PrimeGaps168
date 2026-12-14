import Target168PreRowsDyadScale
/-! Construct both unit labels by CRT from the exact prime-wise
phase at c=e c₀. No free row parameter remains. -/
noncomputable section
open Finset
namespace PrimeGap37.PreMoving
open PreRows PreRegular PreShared
variable {g e p : ℕ}
set_option maxHeartbeats 2500000

theorem label_prime (a : Sample g e) (j : Coherent) (he : 0 < e)
    (hs : Squarefree a.u.val) [hp : Fact p.Prime] (hd : p ∣ (modulus a).val) :
    let z := PreFlat.leading a j p * a.v.val
    z ≠ 0 ∧ rowEq a (j p).val z := by
  have hu : p ∣ a.u.val := (f_modulus a) ▸ hd.trans (dvd_mul_left _ _)
  have hv := ((ZMod.isUnit_iff_coprime a.v.val p).mpr
    (a.coprimeUV.coprime_dvd_left hu).symm).ne_zero
  have hw := ((ZMod.isUnit_iff_coprime (a.s.val*g) p).mpr
    (a.coprimeU.coprime_dvd_left hu).symm).ne_zero
  have hh : Squarefree ((a.u.val/p)*p) := by rw [Nat.div_mul_cancel hu]; exact hs
  have hr := ((ZMod.isUnit_iff_coprime (a.u.val/p) p).mpr
    (Nat.coprime_of_squarefree_mul hh)).ne_zero
  have hec : Nat.Coprime p (e*a.c₀.natAbs) :=
    (Nat.coprime_div_gcd_of_squarefree hs
      (mul_ne_zero he.ne' (Int.natAbs_pos.mpr a.nonzero).ne')).coprime_dvd_left hd
  have h₀ := ((ZMod.isUnit_iff_coprime e p).mpr (hec.coprime_dvd_right (dvd_mul_right _ _)).symm).ne_zero
  have hc : (a.c₀:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have h' : p ∣ a.c₀.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr h
    have hh := (hec.coprime_dvd_right (h'.trans (dvd_mul_left _ _))).gcd_eq_one
    rw [Nat.gcd_self] at hh
    exact hp.out.ne_one hh
  have hden := mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ hc) (pow_ne_zero 2 hw)) (pow_ne_zero 2 hr)
  dsimp only [PreFlat.leading,rowEq]
  exact ⟨mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (j p).ne_zero) (inv_ne_zero hden)) hv,
    by rw [mul_right_comm,mul_assoc (-(j p).val),inv_mul_cancel₀ hden,mul_one]⟩

theorem units_crt (n : ℕ+) (z : ∀ p : ℕ, ZMod p)
    (h : ∀ p : ℕ, p.Prime → p ∣ n.val → z p ≠ 0) :
    ∃ u : UnitAt n, ∀ p : ℕ, p.Prime → ∀ hd : p ∣ n.val,
      ZMod.castHom hd (ZMod p) u.val = z p := by
  let b := Nat.chineseRemainderOfFinset (fun p => (z p).val) id n.val.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun i hi k hk h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hk)).mpr h)
  have hc (p : ℕ) (hp : p.Prime) (hd : p ∣ n.val) : (b.val : ZMod p) = z p := by
    let _ : Fact p.Prime := ⟨hp⟩
    rw [(ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (b.property p (Nat.mem_primeFactors.mpr ⟨hp,hd,n.property.ne'⟩)),ZMod.natCast_zmod_val]
  have hb : Nat.Coprime b.val n.val := by
    apply Nat.coprime_of_dvd
    intro p hp h₁ h₂
    exact h p hp h₂ ((hc p hp h₂).symm.trans ((ZMod.natCast_eq_zero_iff _ p).mpr h₁))
  refine ⟨atUnit n.val b.val,fun p hp hd => ?_⟩
  rw [at_val hb,map_natCast,hc p hp hd]

theorem label_exists (a : Sample g e) (j : Coherent) (he : 0 < e)
    (hs : Squarefree a.u.val) :
    ∃ u : UnitAt (modulus a), leg a (modulus a) j u := by
  obtain ⟨u,hu⟩ := units_crt (modulus a) (fun p => PreFlat.leading a j p * a.v.val)
    (fun p hp hd => by
      let _ : Fact p.Prime := ⟨hp⟩
      exact (label_prime a j he hs hd).1)
  refine ⟨u,rfl,fun p hp hd => ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  rw [hu p hp hd]
  exact (label_prime a j he hs hd).2

def label (a : Sample g e) (j : Coherent) (he : 0 < e) : UnitAt (modulus a) :=
  if h : Squarefree a.u.val then (label_exists a j he h).choose else 1

theorem label_leg (a : Sample g e) (j : Coherent) (he : 0 < e) (h : Squarefree a.u.val) :
    leg a (modulus a) j (label a j he) := by
  rw [label,dite_eq_left h]
  exact (label_exists a j he h).choose_spec

end PrimeGap37.PreMoving
end
