import Target168PreTriple

/-! rough_initial §1. Exact product congruence for the two unit centres,
including non-invertible factors. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PrePoisson
open RoughInitial
variable {q : ℕ} [NeZero q]
set_option maxHeartbeats 1000000

def atom (n : ℕ) (c : ℂ) (u : Root q) : ℂ :=
  if (n : ZMod q) = (u : ZMod q) then c else 0

theorem raw_atom (A : Root q) (a b c : ℕ) (x y z : ℂ) :
    raw A (atom a x) (atom b y) (atom c z) =
      if ((a*b*c:ℕ) : ZMod q) = (A : ZMod q) then x*y*z else 0 := by
  by_cases hp : ((a*b*c:ℕ) : ZMod q) = (A : ZMod q)
  · rw [ite_eq_left hp]
    have hc := (ZMod.isUnit_iff_coprime _ _).mp (hp.symm ▸ A.isUnit :
      IsUnit ((a*b*c : ℕ) : ZMod q))
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left] at hc
    let u := ZMod.unitOfCoprime a hc.1.1
    let v := ZMod.unitOfCoprime b hc.1.2
    let w := ZMod.unitOfCoprime c hc.2
    have ha : (a : ZMod q) = (u : ZMod q) := (ZMod.coe_unitOfCoprime _ _).symm
    have hb : (b : ZMod q) = (v : ZMod q) := (ZMod.coe_unitOfCoprime _ _).symm
    have hz : (c : ZMod q) = (w : ZMod q) := (ZMod.coe_unitOfCoprime _ _).symm
    have eq : A / (u*v) = w := by
      suffices ha' : A = u*v*w by rw [ha', mul_comm (u*v), mul_div_cancel_right]
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, ← ha, ← hb, ← hz]
      simpa only [Nat.cast_mul] using hp.symm
    unfold raw
    rw [sum_eq_single u]
    · rw [sum_eq_single v]
      · simp [atom,eq,ha,hb,hz]
      · intro t _ ht
        have he : (b:ZMod q) ≠ (t:ZMod q) := fun e => ht (Units.ext (e.symm.trans hb))
        simp [atom,he]
      · simp
    · intro t _ ht
      have he : (a:ZMod q) ≠ (t:ZMod q) := fun e => ht (Units.ext (e.symm.trans ha))
      simp [atom,he]
    · simp
  · rw [ite_eq_right hp]
    unfold raw
    refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
    unfold atom
    split_ifs with ha hb hc
    · exfalso
      apply hp
      rw [Nat.cast_mul, Nat.cast_mul,ha,hb,hc,← Units.val_mul,← Units.val_mul,
        mul_div_cancel _ _]
    all_goals simp

theorem mean_atom (a b c : ℕ) (x y z : ℂ) :
    (∑ A : Root q, raw A (atom a x) (atom b y) (atom c z)) =
      if (a*b*c).Coprime q then x*y*z else 0 := by
  simp_rw [raw_atom]
  by_cases hu : (a*b*c).Coprime q
  · rw [ite_eq_left hu]
    let r := ZMod.unitOfCoprime _ hu
    have h : ((a*b*c:ℕ):ZMod q) = (r : ZMod q) := (ZMod.coe_unitOfCoprime _ hu).symm
    rw [sum_eq_single r]
    · rw [ite_eq_left h]
    · exact fun t _ ht => ite_eq_right (fun e => ht (Units.ext (e.symm.trans h)))
    · simp
  · rw [ite_eq_right hu]
    refine sum_eq_zero fun t _ => ite_eq_right fun he => hu ?_
    rw [← ZMod.isUnit_iff_coprime,he]
    exact t.isUnit

theorem dev_atom (a m : ℕ) (ha : a.Coprime q) (hm : m.Coprime q)
    (r s t : ℕ) (x y z : ℂ) :
    dev (ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime m hm) (atom r x) (atom s y) (atom t z) =
    ((if Nat.ModEq q (m*(r*s*t)) a then (1:ℂ) else 0) -
      (if (m*(r*s*t)).Coprime q then 1/(q.totient:ℂ) else 0)) * (x*y*z) := by
  have he : ((r*s*t:ℕ):ZMod q) =
      ((ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime m hm : Root q) : ZMod q) ↔
      Nat.ModEq q (m*(r*s*t)) a := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul m (r*s*t)]
    have h1 : ∀ u : ZMod q, (m:ZMod q)*u = (a:ZMod q) ↔
        u = ((ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime m hm : Root q) : ZMod q) := by
      intro u
      let M := ZMod.unitOfCoprime m hm
      let A := ZMod.unitOfCoprime a ha
      have he' : (M : ZMod q) * ((A / M : Root q) : ZMod q) = (a:ZMod q) := by
        rw [← Units.val_mul, mul_div_cancel _ _]
        exact ZMod.coe_unitOfCoprime _ _
      rw [← show (M:ZMod q) = (m:ZMod q) from ZMod.coe_unitOfCoprime _ _,← he']
      exact M.isUnit.mul_right_inj
    exact (h1 _).symm
  rw [dev,raw_atom,mean_atom]
  have hu : (m*(r*s*t)).Coprime q ↔ (r*s*t).Coprime q :=
    Nat.coprime_mul_iff_left.trans (and_iff_right hm)
  simp only [he,hu]
  split_ifs <;> ring

#print axioms raw_atom
#print axioms mean_atom
#print axioms dev_atom
end PrimeGap37.PrePoisson
end
