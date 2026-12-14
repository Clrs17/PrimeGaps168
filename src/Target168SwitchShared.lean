import Target168SwitchLift

/-! Explicit shared-prime matrix in target168_switch_divisor.md §5.
The signed complementary divisor has arbitrary prime-power factors. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace PrimeGap37.SwitchLocal

def sharedAt (p : ℕ) (η r u : ZMod p) : ℂ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    if u^2 = 0 then 0 else
    kl (η*r/u^2) * conj (kl (η*r/u^2))
  else 0

def shared (a e : ℕ) (η : ∀ p, ZMod p)
    (r : ZMod a) (i j : ZMod e) : ℂ :=
  ∏ p ∈ e.primeFactors, sharedAt p (η p) r.val ((i.val:ZMod p) - j.val)

theorem remainder_eq {z n m : ℤ} {d : ℕ} (hd : n-m=z*d) :
    (n:ZMod z.natAbs) = (m:ZMod z.natAbs) := by
  symm
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,hd]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (dvd_refl _)) _

theorem signed_quotient_sq {z n m : ℤ} {d : ℕ} (hz : z ≠ 0) (hd : n-m=z*d) :
    (n/(z.natAbs:ℤ)-m/(z.natAbs:ℤ))^2 = (d:ℤ)^2 := by
  have hr := (ZMod.intCast_eq_intCast_iff' _ _ _).mp (remainder_eq hd)
  have hh : (z.natAbs:ℤ) * (n/(z.natAbs:ℤ) - m/(z.natAbs:ℤ)) = z*d := by
    linear_combination Int.emod_add_mul_ediv n z.natAbs -
      Int.emod_add_mul_ediv m z.natAbs - hr + hd
  have h : (z.natAbs:ℤ)^2 ≠ 0 := pow_ne_zero 2 (by simpa using hz)
  apply mul_left_cancel₀ h
  rw [←mul_pow,hh,mul_pow,Int.natCast_natAbs,sq_abs]

theorem shared_eq {z n m : ℤ} {d e : ℕ} [NeZero z.natAbs] [NeZero e]
    (η : ∀ p, ZMod p) (hz : z ≠ 0) (he : e ∣ z.natAbs) (hd : n-m=z*d) :
    shared z.natAbs e η (n:ZMod z.natAbs)
      ((n/(z.natAbs:ℤ):ℤ):ZMod e) ((m/(z.natAbs:ℤ):ℤ):ZMod e) =
    unitProduct e.primeFactors η n m d := by
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hP,hpe,_⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hP⟩
  have hpa := hpe.trans he
  have hnm : (n:ZMod p) = (m:ZMod p) := by
    rw [← val_mod hpa n,← val_mod hpa m,remainder_eq hd]
  have hsq : ((↑(n/(z.natAbs:ℤ)) : ZMod p) - ↑(m/(z.natAbs:ℤ)))^2 = (d:ZMod p)^2 := by
    simpa only [Int.cast_pow,Int.cast_sub,Int.cast_natCast] using
      congrArg (fun x : ℤ => (x:ZMod p)) (signed_quotient_sq hz hd)
  rw [sharedAt,dite_eq_left hP,masked,dite_eq_left hP,val_mod hpa,val_mod hpe,val_mod hpe,hsq,hnm]
  simp

/-- Pointwise identity at a signed row. Only positive d is needed for
the initial smooth cutoff. No cancellation has been used. -/
theorem actual_packet {M : ℕ} (η : ∀ p, ZMod p) (hM : Squarefree M)
    {z n m : ℤ} {d : ℕ} (hz : z ≠ 0) (hd : n-m=z*d)
    [NeZero z.natAbs] [NeZero (M.gcd z.natAbs)] [NeZero (M/M.gcd z.natAbs)] :
    let a := z.natAbs
    let e := M.gcd a
    let N := M/e
    let A := crtEntry N.primeFactors (fun p => η p * (z:ZMod p)^2) (m:=N)
    unitProduct M.primeFactors η n m d =
      packet (shared a e η) A (addr a e N n) (addr a e N m) := by
  dsimp only [packet,addr]
  rw [ite_eq_left (remainder_eq hd),shared_eq η hz (Nat.gcd_dvd_right _ _) hd,
    decompose_shared η hM hz hd]

theorem shared_le {a e : ℕ} (η : ∀ p, ZMod p)
    (hw : ∀ (p : ℕ) [Fact p.Prime] (u : ZMod p), ‖kl u‖ ≤ 2)
    (r : ZMod a) (i j : ZMod e) : ‖shared a e η r i j‖ ≤ 4 ^ e.primeFactors.card := by
  unfold shared
  rw [norm_prod]
  calc
    _ ≤ ∏ _p ∈ e.primeFactors, (4:ℝ) := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
      have hP := (Nat.mem_primeFactors.mp hp).1
      have : Fact p.Prime := ⟨hP⟩
      rw [sharedAt,dite_eq_left hP]
      split
      · simp
      · rw [norm_mul,RCLike.norm_conj,←sq]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hw p _) 2).trans_eq (by norm_num)
    _ = _ := by rw [prod_const]

#print axioms remainder_eq
#print axioms signed_quotient_sq
#print axioms shared_eq
#print axioms actual_packet
#print axioms shared_le
end PrimeGap37.SwitchLocal
