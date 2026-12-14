import Target168PeriodFrontProgression
import Target168PeriodFrontOrigin

/-! target168_periodfront_opening.md §7. The owners are fixed before the d-sum.
Their values on cross-primes c are never used. -/
noncomputable section
open Finset PrimeGap37.PeriodFront.Window
open scoped ComplexConjugate
namespace PrimeGap37.PeriodFront.Opening

def localRoot (u v a b₁ b₂ : ℕ) : Points :=
  fun p => if p∣u then (b₁:ZMod p) else if p∣v then (b₂:ZMod p) else (a:ZMod p)

def localShift (v r₀ : ℕ) (ℓ : ℤ) : Points :=
  fun p => if p∣v then (ℓ:ZMod p)*r₀ else 0

structure Leg (u v r q₁ q₂ a b₁ b₂ n₁ n₂ : ℕ) : Prop where
  first : q₁∣u
  second : q₂∣v
  ar : a.Coprime r
  left : b₁.Coprime q₁
  right : b₂.Coprime q₂
  guard : good q₁ q₂ r b₁ b₂ n₁ n₂

variable {p L u v r r₀ d c q₁ q₂ q₃ q₄ y a b₁ b₂ n₁ n₂ : ℕ} {ℓ : ℤ}

theorem leg_unit {t w n : ℕ} (hp : p∣t) (ht : w.Coprime t)
    (he : Nat.ModEq t (y*n) w) :
    IsUnit (w:ZMod p) ∧ (y:ZMod p)*n=(w:ZMod p) := by
  refine ⟨(ZMod.isUnit_iff_coprime _ _).mpr (ht.of_dvd_right hp),?_⟩
  simpa only [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff _ _ p).mpr (he.of_dvd hp)

theorem leg_shift (hr : r=d*r₀) (hn : (n₂:ℤ)=(n₁:ℤ)+ℓ*r) (p : ℕ) :
    (n₂:ZMod p)=(n₁:ZMod p)+(ℓ:ZMod p)*r₀*d := by
  have h := congrArg (fun z : ℤ => (z:ZMod p)) hn
  rw [hr] at h
  push_cast at h
  rw [h]
  ring

theorem separate_colours {χ : ℕ → Bool} {i j : ℕ}
    (hl : ∀ t ∈ L.primeFactors, t∣u → χ t=true)
    (hr : ∀ t ∈ L.primeFactors, t∣v → χ t=false)
    (hi : i∣u) (hj : j∣v) (hp : p∈L.primeFactors) (hpi : p∣i) :
    ¬p∣j := by
  intro hpj
  have ht := hl p hp (dvd_trans hpi hi)
  rw [hr p hp (dvd_trans hpj hj)] at ht
  contradiction

theorem local_leg [NeZero q₁] [NeZero q₂] [NeZero r]
    (h : Leg u v r q₁ q₂ a b₁ b₂ n₁ n₂)
    (hu : u.Coprime r) (hv : v.Coprime r) (hx : p∣u → ¬p∣v)
    (hr : r=d*r₀) (hn : (n₂:ℤ)=(n₁:ℤ)+ℓ*r)
    (hpr : p.Prime) (hp : p∣r*Nat.lcm q₁ q₂) :
    IsUnit (localRoot u v a b₁ b₂ p) ∧
    (root q₁ q₂ r a b₁ b₂ n₁ n₂:ZMod p) *
        ((n₁:ZMod p)+localShift v r₀ ℓ p*d) = localRoot u v a b₁ b₂ p := by
  obtain ⟨_,_,ha,hb,_,hb'⟩ := root_solves
    (hu.of_dvd_left h.first) (hv.of_dvd_left h.second) h.ar h.left h.right h.guard
  rcases hpr.dvd_mul.mp hp with h0|h0
  · have hpu : ¬p∣u := fun h' => hpr.not_dvd_one (hu.gcd_eq_one ▸ Nat.dvd_gcd h' h0)
    have hpv : ¬p∣v := fun h' => hpr.not_dvd_one (hv.gcd_eq_one ▸ Nat.dvd_gcd h' h0)
    rw [localRoot,ite_eq_right hpu,ite_eq_right hpv,localShift,ite_eq_right hpv,zero_mul,add_zero]
    exact leg_unit h0 h.ar ha
  rcases hpr.dvd_mul.mp (dvd_trans h0 (Nat.lcm_dvd_mul _ _)) with h1|h2
  · have hpu := dvd_trans h1 h.first
    rw [localRoot,ite_eq_left hpu,localShift,ite_eq_right (hx hpu),zero_mul,add_zero]
    exact leg_unit h1 h.left hb
  · have hpv := dvd_trans h2 h.second
    have hpu : ¬p∣u := fun h' => hx h' hpv
    rw [localRoot,ite_eq_right hpu,ite_eq_left hpv,localShift,ite_eq_left hpv,←leg_shift hr hn]
    exact leg_unit h2 h.right hb'

theorem paired_chars {P Q A B : ℕ} [NeZero P] [NeZero Q] [NeZero c] [NeZero L]
    [NeZero q₁] [NeZero q₂] [NeZero q₃] [NeZero q₄] [NeZero r]
    (h : Leg u v r q₁ q₂ a b₁ b₂ n₁ n₂) (h' : Leg u v r q₃ q₄ a b₁ b₂ n₁ n₂)
    (hu : u.Coprime r) (hv : v.Coprime r)
    (hx : ∀ p∈L.primeFactors, p∣u → ¬p∣v)
    (hr : r=d*r₀) (hn : (n₂:ℤ)=(n₁:ℤ)+ℓ*r)
    (he : P=r*Nat.lcm q₁ q₂) (he' : Q=r*Nat.lcm q₃ q₄)
    (hP : P*A=c*L) (hQ : Q*B=c*L) (hab : A.Coprime B)
    (hc : c.Coprime L) (hL : Squarefree L) (h₁ h₂ : ℤ) :
    let y : ℤ := root q₁ q₂ r a b₁ b₂ n₁ n₂
    let y' : ℤ := root q₃ q₄ r a b₁ b₂ n₁ n₂
    ZMod.stdAddChar ((h₁*y:ℤ):ZMod P)*conj (ZMod.stdAddChar ((h₂*y':ℤ):ZMod Q)) =
      ZMod.stdAddChar ((L:ZMod c)⁻¹*(numerator A B h₁ h₂ y y':ZMod c)) *
      ∏ p ∈ L.primeFactors,
        polar L d c 1 (localRoot u v a b₁ b₂) (localShift v r₀ ℓ) (h₁*A-h₂*B) p ((n₁:ℤ):ZMod p) := by
  intro y y'
  have hy (p : ℕ) (hp : p∈L.primeFactors) (ht : p∣P) :=
    local_leg h hu hv (hx p hp) hr hn (Nat.prime_of_mem_primeFactors hp) (he ▸ ht)
  have hz (p : ℕ) (hp : p∈L.primeFactors) (ht : p∣Q) :=
    local_leg h' hu hv (hx p hp) hr hn (Nat.prime_of_mem_primeFactors hp) (he' ▸ ht)
  refine actual_chars (d:=d) hP hQ hab hc hL h₁ h₂ y y' (n₁:ℤ)
    (localRoot u v a b₁ b₂) (localShift v r₀ ℓ) ?_ ?_ ?_
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) c
    rcases hpr.dvd_mul.mp (show p∣P*A by rw [hP]; exact hd) with hu'|hu'
    · exact (hy p hp hu').1
    rcases hpr.dvd_mul.mp (show p∣Q*B by rw [hQ]; exact hd) with hv'|hv'
    · exact (hz p hp hv').1
    exact False.elim (hpr.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hu' hv'))
  · intro p hp ht
    simpa only [y,Int.cast_natCast] using (hy p hp ht).2
  · intro p hp ht
    simpa only [y',Int.cast_natCast] using (hz p hp ht).2

#print axioms leg_unit
#print axioms leg_shift
#print axioms separate_colours
#print axioms local_leg
#print axioms paired_chars
end PrimeGap37.PeriodFront.Opening


