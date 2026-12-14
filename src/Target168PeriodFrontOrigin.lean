import Target168PeriodFrontPhysical

/-! target168_periodfront_bilinear.md §§5, 11.
The determinant phase from both physical CRT progressions. -/
noncomputable section
open Finset PrimeGap182Audit
open scoped ComplexConjugate
namespace PrimeGap37.PeriodFront.Window

def atPrime (p : ℕ) (z : ZMod p) : ℂ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    ZMod.stdAddChar z
  else 0

theorem split_char {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (z : ZMod (m*n)) :
    ZMod.stdAddChar z = ZMod.stdAddChar (incidenceCRTScaledLeft h z) *
      ZMod.stdAddChar (incidenceCRTScaledRight h z) := by
  simpa only [one_mul,map_one] using add_split h 1 z

theorem char_factors {L : ℕ} [NeZero L] (hL : Squarefree L) (z : ZMod L) :
    ZMod.stdAddChar z = ∏ p ∈ L.primeFactors, atPrime p (scaled p z) := by
  have aux : ∀ L : ℕ, ∀ [NeZero L], Squarefree L → ∀ t : ZMod L,
      ZMod.stdAddChar t = ∏ p ∈ L.primeFactors, atPrime p (scaled p t) := by
    refine induction_on_primes ?_ ?_ ?_
    · intro _
      exact False.elim (NeZero.ne 0 rfl)
    · intro _ _ t
      rw [Subsingleton.elim t 0, AddChar.map_zero_eq_one,Nat.primeFactors_one,prod_empty]
    intro p n hp ih _ hpn t
    let : NeZero n := ⟨hpn.of_mul_right.ne_zero⟩
    let : Fact p.Prime := ⟨hp⟩
    have hc := Nat.coprime_of_squarefree_mul hpn
    rw [split_char hc,ih hpn.of_mul_right,hc.primeFactors_mul,
      prod_union hc.disjoint_primeFactors,hp.primeFactors,prod_singleton,scaled_left hc]
    have he (u : ZMod p) : atPrime p u = ZMod.stdAddChar u := by
      rw [atPrime,dite_eq_left hp]
    rw [he]
    refine congrArg (_*·) ?_
    refine prod_congr rfl fun q hq => ?_
    let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    rw [scaled_nested hc (Nat.dvd_of_mem_primeFactors hq)]
  exact aux L hL z

theorem char_level {c L : ℕ} [NeZero c] [NeZero L] (h : c.Coprime L) (hL : Squarefree L)
    (z : ℤ) :
    ZMod.stdAddChar (z:ZMod (c*L)) = ZMod.stdAddChar ((L:ZMod c)⁻¹*(z:ZMod c)) *
       ∏ p ∈ L.primeFactors, atPrime p (((c*(L/p):ℕ):ZMod p)⁻¹*(z:ZMod p)) := by
  rw [split_char h,char_factors hL]
  have he : incidenceCRTScaledLeft h (z:ZMod (c*L)) = (L:ZMod c)⁻¹*(z:ZMod c) := by
    rw [incidenceCRTScaledLeft,map_intCast]
  rw [he]
  refine congrArg (_*·) ?_
  refine prod_congr rfl fun p hp => ?_
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hd' := dvd_mul_of_dvd_right hd c
  have hz : reduced p (z:ZMod (c*L))=(z:ZMod p) := by
    have he := map_intCast (ZMod.castHom hd' (ZMod p)) z
    rw [ZMod.castHom_apply,ZMod.cast_eq_val] at he
    exact he
  rw [scaled_nested h hd,scaled,hz,Nat.mul_div_assoc _ hd]

theorem raise_char {P a Q : ℕ} [NeZero P] [NeZero Q] (h : P*a=Q) (z : ℤ) :
    ZMod.stdAddChar (z:ZMod P)=ZMod.stdAddChar ((z*a:ℤ):ZMod Q) := by
  have hp : (P:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have ha : (a:ℂ)≠0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (h.trans_ne (NeZero.ne _)))
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,←h]
  push_cast
  congr 1
  field_simp

def numerator (a b : ℕ) (h₁ h₂ y₁ y₂ : ℤ) := h₁*y₁*a-h₂*y₂*b

theorem long_chars {P Q a b K : ℕ} [NeZero P] [NeZero Q] [NeZero K]
    (hp : P*a=K) (hq : Q*b=K) (h₁ h₂ y₁ y₂ : ℤ) :
    ZMod.stdAddChar ((h₁*y₁:ℤ):ZMod P)*conj (ZMod.stdAddChar ((h₂*y₂:ℤ):ZMod Q)) =
      ZMod.stdAddChar ((numerator a b h₁ h₂ y₁ y₂):ZMod K) := by
  rw [raise_char hp,raise_char hq,numerator,Int.cast_sub,sub_eq_add_neg,
    AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]

theorem owner_leg {P a c L p : ℕ} [Fact p.Prime]
    (hp : p∣L) (hP : P*a=c*L) {y A n : ZMod p} (hy : p∣P → y*n=A) :
    (a:ZMod p)*y*n=(a:ZMod p)*A := by
  have hd : p∣P*a := hP.symm ▸ (dvd_mul_of_dvd_right hp c)
  rcases (Fact.out : p.Prime).dvd_mul.mp hd with h|h
  · rw [mul_assoc,hy h]
  · rw [(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_mul,zero_mul,zero_mul]

theorem owner_numer {P Q a b c L p : ℕ} [Fact p.Prime]
    (hp : p∣L) (hP : P*a=c*L) (hQ : Q*b=c*L) (hab : a.Coprime b)
    (h₁ h₂ y₁ y₂ : ℤ) {A n : ZMod p} (hA : IsUnit A)
    (hy : p∣P → (y₁:ZMod p)*n=A) (hz : p∣Q → (y₂:ZMod p)*n=A) :
    n≠0 ∧ (numerator a b h₁ h₂ y₁ y₂:ZMod p)*n=A*((h₁*a-h₂*b:ℤ):ZMod p) := by
  have h1 := owner_leg hp hP hy
  have h2 := owner_leg hp hQ hz
  constructor
  · intro hn
    have hn' : ¬p∣P := fun h => (isUnit_iff_ne_zero.mp hA) (by rw [←hy h,hn,mul_zero])
    have hn'' : ¬p∣Q := fun h => (isUnit_iff_ne_zero.mp hA) (by rw [←hz h,hn,mul_zero])
    have hpa := ((Fact.out : p.Prime).dvd_mul.mp
      (show p∣P*a from hP.symm ▸ dvd_mul_of_dvd_right hp c)).resolve_left hn'
    have hpb := ((Fact.out : p.Prime).dvd_mul.mp
      (show p∣Q*b from hQ.symm ▸ dvd_mul_of_dvd_right hp c)).resolve_left hn''
    exact (Fact.out : p.Prime).not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  · unfold numerator
    push_cast
    linear_combination (h₁:ZMod p)*h1-(h₂:ZMod p)*h2

theorem actual_chars {P Q a b c L d : ℕ} [NeZero P] [NeZero Q] [NeZero c] [NeZero L]
    (hP : P*a=c*L) (hQ : Q*b=c*L) (hab : a.Coprime b)
    (hc : c.Coprime L) (hL : Squarefree L) (h₁ h₂ y₁ y₂ n : ℤ)
    (A ρ : Points) (hA : ∀ p ∈ L.primeFactors, IsUnit (A p))
    (hy : ∀ p ∈ L.primeFactors, p∣P → (y₁:ZMod p)*((n:ZMod p)+ρ p*d)=A p)
    (hz : ∀ p ∈ L.primeFactors, p∣Q → (y₂:ZMod p)*((n:ZMod p)+ρ p*d)=A p) :
    ZMod.stdAddChar ((h₁*y₁:ℤ):ZMod P)*conj (ZMod.stdAddChar ((h₂*y₂:ℤ):ZMod Q)) =
      ZMod.stdAddChar ((L:ZMod c)⁻¹*(numerator a b h₁ h₂ y₁ y₂:ZMod c)) *
      ∏ p ∈ L.primeFactors, polar L d c 1 A ρ (h₁*a-h₂*b) p (n:ZMod p) := by
  rw [long_chars hP hQ,char_level hc hL]
  refine congrArg (_*·) ?_
  refine prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hpr⟩
  obtain ⟨hn,he⟩ := owner_numer (Nat.dvd_of_mem_primeFactors hp) hP hQ hab
    h₁ h₂ y₁ y₂ (hA p hp) (hy p hp) (hz p hp)
  rw [polar,dite_eq_left hpr,ite_eq_right hn,atPrime,dite_eq_left hpr,one_mul,Nat.cast_mul]
  congr 1
  rw [←he,div_eq_mul_inv,div_eq_mul_inv]
  calc
    _ = ((numerator a b h₁ h₂ y₁ y₂:ZMod p)*(((c:ZMod p)*(L/p:ℕ))⁻¹)) *
          (((n:ZMod p)+ρ p*d)*((n:ZMod p)+ρ p*d)⁻¹) := by rw [mul_inv_cancel₀ hn,mul_one,mul_comm]
    _ = _ := by ring

#print axioms split_char
#print axioms char_factors
#print axioms char_level
#print axioms raise_char
#print axioms long_chars
#print axioms owner_leg
#print axioms owner_numer
#print axioms actual_chars
end PrimeGap37.PeriodFront.Window
