import Target168PeriodFrontOuterPeriod
import Target168PeriodFrontOwner

/-! research/dhl37/target168_periodfront_outer.md §§19–20. All owner and period
conditions on both selected whole legs are deduced from the actual
cells. On a prime of c the two colours need not be disjoint. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront.Outer
open Opening

def owner₁ (t t' : Entry) := t.1.1*t'.1.1
def owner₂ (t t' : Entry) := t.2.1*t'.2.1

structure Side (G u v c L r q₁ q₂ : ℕ) : Prop where
  first : q₁∣u
  second : q₂∣v
  base : q₁.gcd q₂=c
  full : r*Nat.lcm q₁ q₂ ∣ c*L
  ambient : c*L∣G
  outside : u.Coprime r ∧ v.Coprime r
  split : ∀ p ∈ L.primeFactors, p∣u → ¬p∣v

variable {S : Finset Member} {G : ℕ} {V : Member → ℕ}
  {χ : Palette G} {o y : Label} {t t' : Entry} {dual : Bool}
  {p u v c L r q₁ q₂ : ℕ}

theorem incompatible (h : Held V S G) (ht : t ∈ cells S χ dual V o y)
    (ht' : t' ∈ cells S χ dual V o y)
    (hp : p.Prime) (hc : ¬p∣o.1) (h₁ : p∣t.1.1) (h₂ : p∣t'.2.1) : False := by
  obtain ⟨he,hχ,ho,_⟩ := row_facts ht
  obtain ⟨he',hχ',ho',_⟩ := row_facts ht'
  have hf : p ∣ first t := by
    have heq : o.1*first t=t.1.1 := by
      rw [← ho,first,cross,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    exact (hp.dvd_mul.mp (show p ∣ o.1*first t by rw [heq]; exact h₁)).resolve_left hc
  have hs : p ∣ second t' := by
    have heq : o.1*second t'=t'.2.1 := by
      rw [← ho',second,cross,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact (hp.dvd_mul.mp (show p ∣ o.1*second t' by rw [heq]; exact h₂)).resolve_left hc
  have hcop := cross_coprime h.pos (h.first_dvd he) (h.positive he').1 hχ hχ'
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hf hs)

theorem outside_coprime (h : Held V S G) (ht : t ∈ cells S χ dual V o y) :
    t.1.1.Coprime y.1 ∧ t.2.1.Coprime y.1 := by
  obtain ⟨he,_,_,hr,hr'⟩ := row_facts ht
  obtain ⟨h₁,h₂,_⟩ := mem_entries.mp he
  exact ⟨hr ▸ Nat.coprime_of_squarefree_mul (h.primes _ h₁),
    hr' ▸ Nat.coprime_of_squarefree_mul (h.primes _ h₂)⟩

theorem pair_sides (h : Held V S G) (ht : t ∈ cells S χ dual V o y)
    (ht' : t' ∈ cells S χ dual V o y) :
    Side G (owner₁ t t') (owner₂ t t') o.1 (joined dual V y t t') y.1 t.1.1 t.2.1 ∧
    Side G (owner₁ t t') (owner₂ t t') o.1 (joined dual V y t t') y.1 t'.1.1 t'.2.1 := by
  have hu := outside_coprime h ht
  have hv := outside_coprime h ht'
  have hco : (owner₁ t t').Coprime y.1 ∧ (owner₂ t t').Coprime y.1 :=
    ⟨hu.1.mul_left hv.1,hu.2.mul_left hv.2⟩
  have hs (p : ℕ) (hp : p ∈ (joined dual V y t t').primeFactors)
      (h₁ : p∣owner₁ t t') (h₂ : p∣owner₂ t t') : False := by
    have hc := (divides_joined h ht ht' hp).2
    have hpr := Nat.prime_of_mem_primeFactors hp
    rcases hpr.dvd_mul.mp h₁ with ha|ha <;> rcases hpr.dvd_mul.mp h₂ with hb|hb
    · exact incompatible h ht ht hpr hc ha hb
    · exact incompatible h ht ht' hpr hc ha hb
    · exact incompatible h ht' ht hpr hc ha hb
    · exact incompatible h ht' ht' hpr hc ha hb
  have hd := (joined_valid h ht ht').2
  obtain ⟨_,_,hc,hr,_⟩ := row_facts ht
  obtain ⟨_,_,hc',hr',_⟩ := row_facts ht'
  refine ⟨⟨dvd_mul_right _ _,dvd_mul_right _ _,hc,?_,hd,hco,hs⟩,
    ⟨dvd_mul_left _ _,dvd_mul_left _ _,hc',?_,hd,hco,hs⟩⟩
  · rw [←joined_eq h ht ht',←hr]
    exact Nat.dvd_lcm_left _ _
  · rw [←joined_eq h ht ht',←hr']
    exact Nat.dvd_lcm_right _ _

theorem Side.divides (h : Side G u v c L r q₁ q₂) :
    r ∣ G ∧ q₁ ∣ G ∧ q₂ ∣ G ∧ c ∣ G ∧ L ∣ G := by
  have h' := dvd_trans h.full h.ambient
  exact ⟨dvd_trans (dvd_mul_right _ _) h',
    dvd_trans (dvd_mul_of_dvd_right (Nat.dvd_lcm_left _ _) r) h',
    dvd_trans (dvd_mul_of_dvd_right (Nat.dvd_lcm_right _ _) r) h',
    dvd_trans (dvd_mul_right _ _) h.ambient,dvd_trans (dvd_mul_left _ _) h.ambient⟩

theorem Side.leg (h : Side G u v c L r q₁ q₂) {a i j n m : ℕ}
    (ha : a.Coprime G) (hi : i.Coprime G) (hj : j.Coprime G) (hg : good q₁ q₂ r i j n m) :
    Leg u v r q₁ q₂ a i j n m :=
  ⟨h.first,h.second,ha.of_dvd_right h.divides.1,hi.of_dvd_right h.divides.2.1,
    hj.of_dvd_right h.divides.2.2.1,hg⟩

#print axioms incompatible
#print axioms outside_coprime
#print axioms pair_sides
#print axioms Side.divides
#print axioms Side.leg
end PrimeGap37.PeriodFront.Outer

