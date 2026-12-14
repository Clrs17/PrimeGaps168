import Target168PeriodFrontFingerprint
import Target168PeriodFrontLift

/-! target168_periodfront_window.md §14. The original B, l = E L and k.
The complete character is taken at modulus c e L with L = M d. -/
noncomputable section
open Finset PrimeGap182Audit
namespace PrimeGap37.PeriodFront.Window

abbrev Points := ∀ p, ZMod p

/-- Original inverse phase and its pole mask at each p dividing L. -/
def polar (L d c E : ℕ) (A ρ : Points) (B : ℤ) : PrimeData := fun p x =>
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    if x+ρ p*(d:ZMod p)=0 then 0 else
      ZMod.stdAddChar ((A p * (B:ZMod p) / ((c:ZMod p)*(((E*L)/p:ℕ):ZMod p))) / (x+ρ p*(d:ZMod p)))
  else 0

def amplitude (c e m : ℕ) {p : ℕ} (A : ZMod p) :=
  A * ((c:ZMod p)^2 * e * (m:ZMod p)^2)⁻¹

def shift_piece (p c e m : ℕ) (ρ : ZMod p) (k : ℤ) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    ZMod.stdAddChar (-((k:ZMod p)/((c:ZMod p)*(e:ZMod p)*(m:ZMod p)))*ρ)
  else 0

def piece (L d c e : ℕ) (A ρ : Points) (B' k : ℤ) (p : ℕ) :=
  prime_factor p (amplitude c e (L/p) (A p)) 1 ((B'*k:ℤ):ZMod p) *
    shift_piece p c e (L/p) (ρ p * d) k

theorem shifted_completion {p : ℕ} [Fact p.Prime] (u v τ : ZMod p) (hu : u≠0) :
    (∑ x : ZMod p, (if x+τ=0 then (0:ℂ) else ZMod.stdAddChar (u/(x+τ))) *
      ZMod.stdAddChar (x*v)) =
    (Real.sqrt p:ℂ) * PrimeGap37.SwitchLocal.kl (u*v) * ZMod.stdAddChar (-v*τ) := by
  rw [← PrimeGap37.SwitchLocal.complete u v τ hu]
  refine Fintype.sum_equiv (Equiv.addRight τ) _ _ ?_
  intro x
  change _ = if x+τ=0 then 0 else ZMod.stdAddChar (u/(x+τ)+v*((x+τ)-τ))
  by_cases hx : x+τ=0
  · simp [hx]
  rw [ite_eq_right hx,ite_eq_right hx,add_sub_cancel_right,mul_comm v x,AddChar.map_add_eq_mul]

theorem unit_at {L p z : ℕ} [Fact p.Prime] (hp : p∣L) (hz : z.Coprime L) :
    (z:ZMod p)≠0 :=
  isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime z p).mpr (hz.of_dvd_right hp))

theorem unit_at_int {L p : ℕ} [Fact p.Prime] (hp : p∣L) {z : ℤ}
    (hz : L.Coprime z.natAbs) : (z:ZMod p)≠0 := by
  intro he
  have h := Nat.dvd_gcd hp (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he))
  rw [hz.gcd_eq_one] at h
  exact (Fact.out : p.Prime).not_dvd_one h

theorem cancel_common {L E c p : ℕ} [Fact p.Prime] (hp : p∣L)
    (hE : E.Coprime L) {B : ℤ} (hB : (E:ℤ)∣B) (A : ZMod p) :
    A * B / (c*((E*L/p:ℕ):ZMod p)) =
      A * ((B/(E:ℤ):ℤ):ZMod p) / (c*((L/p:ℕ):ZMod p)) := by
  have he : (B:ZMod p) = E * ((B/(E:ℤ):ℤ):ZMod p) := by
    rw [← Int.cast_natCast,← Int.cast_mul,Int.mul_ediv_cancel' hB]
  have hu := unit_at hp hE
  rw [Nat.mul_div_assoc _ hp,Nat.cast_mul,he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination (A * ((B/(E:ℤ):ℤ):ZMod p) * ((L/p:ℕ):ZMod p)⁻¹ * (c:ZMod p)⁻¹) *
    (mul_inv_cancel₀ hu)

theorem complete_prime {L d c e E p : ℕ} [NeZero (c*e*L)] [Fact p.Prime] (hp : p∣L)
    (hL : Squarefree L) (hE : E.Coprime L) (hC : (c*e).Coprime L)
    (A ρ : Points) (hA : IsUnit (A p)) {B : ℤ} (hB : (E:ℤ)∣B)
    (hb : L.Coprime (B/(E:ℤ)).natAbs) (k : ℤ) :
    prime_transform p (polar L d c E A ρ B) (scaled p (k:ZMod (c*e*L))) =
      (Real.sqrt p:ℂ) * piece L d c e A ρ (B/E) k p := by
  have hpr := (Fact.out : p.Prime)
  have hc := unit_at hp (hC.of_dvd_left (dvd_mul_right c e))
  have he := unit_at hp (hC.of_dvd_left (dvd_mul_left e c))
  have hm := isUnit_iff_ne_zero.mp (complement_unit hL hp)
  have hu : A p*((B/(E:ℤ):ℤ):ZMod p)/(c*((L/p:ℕ):ZMod p))≠0 :=
    div_ne_zero (mul_ne_zero (isUnit_iff_ne_zero.mp hA) (unit_at_int hp hb)) (mul_ne_zero hc hm)
  have hv : scaled p (k:ZMod (c*e*L)) =
      (k:ZMod p)/(c*(e:ZMod p)*((L/p:ℕ):ZMod p)) := by
    rw [scaled,red_int (dvd_mul_of_dvd_right hp (c*e)),Nat.mul_div_assoc _ hp,
      Nat.cast_mul,Nat.cast_mul,div_eq_mul_inv,mul_comm]
  simp only [prime_transform,dite_eq_left hpr,polar,cancel_common hp hE hB,hv]
  rw [shifted_completion _ _ _ hu]
  have hfactor := PrimeGap37.SwitchLocal.fixed_factor (A p) ((B/(E:ℤ):ℤ):ZMod p)
    (k:ZMod p) _ _ _ 1 hc he hm one_ne_zero
  simp only [mul_one,one_pow,div_one] at hfactor
  rw [hfactor]
  simp only [piece,shift_piece,prime_factor,dite_eq_left hpr,one_pow,inv_one,mul_one,
    amplitude,Int.cast_mul,div_eq_mul_inv,mul_assoc]

def fixed_coeff (M c e : ℕ) (A : Points) (p : ℕ) :=
  amplitude c e (M/p) (A p)

def moving_coeff (M c e : ℕ) (A : Points) (d p : ℕ) :=
  amplitude c e (M*(d/p)) (A p)

def fixed_shift (M c e : ℕ) (ρ : Points) (k : ℤ) :=
  ∏ p ∈ M.primeFactors, shift_piece p c e (M/p) (ρ p) k

theorem shift_norm (M c e : ℕ) (ρ : Points) (k : ℤ) : ‖fixed_shift M c e ρ k‖=1 := by
  rw [fixed_shift,norm_prod]
  refine prod_eq_one fun p hp => ?_
  simp only [shift_piece,dite_eq_left (Nat.prime_of_mem_primeFactors hp),
    ZMod.stdAddChar_apply,Circle.norm_coe]

theorem fixed_piece {M d p : ℕ} [Fact p.Prime] (hd : d.Coprime M) (hp : p∣M)
    (c e : ℕ) (A ρ : Points) (B' k : ℤ) :
    piece (M*d) d c e A ρ B' k p =
      prime_factor p (fixed_coeff M c e A p) d ((B'*k:ℤ):ZMod p) *
        shift_piece p c e (M/p) (ρ p) k := by
  have hpr := (Fact.out : p.Prime)
  have hu := unit_at hp hd
  have hm : M*d/p=M/p*d := by rw [Nat.mul_comm M d,Nat.mul_div_assoc d hp,Nat.mul_comm]
  simp only [piece,hm,prime_factor,dite_eq_left hpr,shift_piece,fixed_coeff,
    amplitude,Nat.cast_mul,one_pow,div_one]
  rw [PrimeGap37.SwitchLocal.fixed_shift _ _ _ _ _ _ hu]
  simp only [mul_pow,mul_inv_rev,div_eq_mul_inv]
  congr 2
  ring

theorem moving_piece {M d p : ℕ} [Fact p.Prime] (hp : p∣d)
    (c e : ℕ) (A ρ : Points) (B' k : ℤ) :
    piece (M*d) d c e A ρ B' k p =
      prime_factor p (moving_coeff M c e A d p) 1 ((B'*k:ℤ):ZMod p) := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hp
  simp only [piece,shift_piece,dite_eq_left (Fact.out : p.Prime),Nat.mul_div_assoc M hp,
    hz,mul_zero,AddChar.map_zero_eq_one,mul_one,moving_coeff]

theorem split_pieces {M d : ℕ} (hd : d.Coprime M) (c e : ℕ) (A ρ : Points) (B' k : ℤ) :
    (∏ p ∈ (M*d).primeFactors, piece (M*d) d c e A ρ B' k p) =
      fixed_shift M c e ρ k * (local_sum d (moving_coeff M c e A d) 1 (B'*k) *
        local_sum M (fixed_coeff M c e A) d (B'*k)) := by
  have hM : (∏ p ∈ M.primeFactors, piece (M*d) d c e A ρ B' k p) =
      local_sum M (fixed_coeff M c e A) d (B'*k) * fixed_shift M c e ρ k := by
    rw [local_sum,fixed_shift,← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact fixed_piece hd (Nat.dvd_of_mem_primeFactors hp) c e A ρ B' k
  have hd' : (∏ p ∈ d.primeFactors, piece (M*d) d c e A ρ B' k p) =
      local_sum d (moving_coeff M c e A d) 1 (B'*k) := by
    refine prod_congr rfl fun p hp => ?_
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    simpa only [Nat.cast_one] using
      moving_piece (M:=M) (Nat.dvd_of_mem_primeFactors hp) c e A ρ B' k
  rw [hd.symm.primeFactors_mul,prod_union hd.symm.disjoint_primeFactors,hM,hd']
  ring

theorem sqrt_product {L : ℕ} (hL : Squarefree L) :
    (∏ p ∈ L.primeFactors, (Real.sqrt p:ℂ)) = (Real.sqrt L:ℂ) := by
  rw [← Complex.ofReal_prod,← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p),
    ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hL]

#print axioms shifted_completion
#print axioms unit_at
#print axioms unit_at_int
#print axioms cancel_common
#print axioms complete_prime
#print axioms shift_norm
#print axioms fixed_piece
#print axioms moving_piece
#print axioms split_pieces
#print axioms sqrt_product
end PrimeGap37.PeriodFront.Window



