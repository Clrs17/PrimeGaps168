import PrimeGaps186
import Target168PeriodFrontOuterWhole

/-! research/dhl37/target168_periodfront_outer.md §19. Actual joint period, including
the repeated common part c. Uses PrimeGap186.squarefree_lcm_pair
from the vendor 4.35 source at lines 8533–8538. -/
noncomputable section
open Finset PrimeGap186
namespace PrimeGap37.PeriodFront.Outer

def joined (dual : Bool) (V : Member → ℕ) (y : Label) (t t' : Entry) :=
  y.1*y.2.1*y.2.2*Nat.lcm (column dual V t) (column dual V t')

def raiseBy (w w' : ℕ) := w'/Nat.gcd w w'

variable {S : Finset Member} {G : ℕ} {V : Member → ℕ}
  {χ : Palette G} {o y : Label} {t t' : Entry} {dual : Bool}

theorem period_eq {t : Entry} (ht : t ∈ entries S) :
    period t = Nat.lcm (t.1.1*t.1.2) (t.2.1*t.2.2) := by
  rw [← (mem_entries.mp ht).2.2,Nat.lcm_mul_right,period,mul_comm]

theorem period_valid (h : Held V S G) (ht : t ∈ entries S) :
    Squarefree (period t) ∧ period t ∣ G := by
  obtain ⟨h₁,h₂,_⟩ := mem_entries.mp ht
  rw [period_eq ht]
  exact ⟨squarefree_lcm_pair (h.primes _ h₁) (h.primes _ h₂),
    Nat.lcm_dvd (h.total _ h₁) (h.total _ h₂)⟩

theorem joined_eq (h : Held V S G) (ht : t ∈ cells S χ dual V o y)
    (ht' : t' ∈ cells S χ dual V o y) :
    Nat.lcm (period t) (period t') = o.1*joined dual V y t t' := by
  rw [row_period h ht,row_period h ht',Nat.lcm_mul_left,joined,mul_assoc]

theorem joined_valid (h : Held V S G) (ht : t ∈ cells S χ dual V o y)
    (ht' : t' ∈ cells S χ dual V o y) :
    Squarefree (o.1*joined dual V y t t') ∧ o.1*joined dual V y t t'∣G := by
  obtain ⟨hs,hg⟩ := period_valid h (row_facts ht).1
  obtain ⟨hs',hg'⟩ := period_valid h (row_facts ht').1
  rw [←joined_eq h ht ht']
  exact ⟨squarefree_lcm_pair hs hs',Nat.lcm_dvd hg hg'⟩

theorem mul_raise (w w' : ℕ) : w*raiseBy w w' = Nat.lcm w w' := by
  rw [raiseBy,← Nat.mul_div_assoc w (Nat.gcd_dvd_right w w'),Nat.lcm_eq_mul_div]

theorem raises_coprime {w w' : ℕ} (hw : 0<w) :
    (raiseBy w w').Coprime (raiseBy w' w) := by
  rw [raiseBy,raiseBy,Nat.gcd_comm w' w]
  exact (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left w' hw)).symm

theorem column_pos (h : Held V S G) (ht : t ∈ entries S) (dual : Bool) :
    0<column dual V t := Nat.mul_pos (h.vpos dual ht).1 (h.vpos dual ht).2

theorem raised_period (h : Held V S G) (ht : t ∈ cells S χ dual V o y)
    (ht' : t' ∈ cells S χ dual V o y) :
    period t * raiseBy (column dual V t) (column dual V t') = o.1*joined dual V y t t' ∧
    period t' * raiseBy (column dual V t') (column dual V t) = o.1*joined dual V y t t' ∧
    (raiseBy (column dual V t) (column dual V t')).Coprime
       (raiseBy (column dual V t') (column dual V t)) := by
  refine ⟨?_,?_,raises_coprime (column_pos h (row_facts ht).1 dual)⟩
  · rw [row_period h ht,mul_assoc,mul_raise,joined,mul_assoc]
  · rw [row_period h ht',mul_assoc,mul_raise,Nat.lcm_comm,joined,mul_assoc]

theorem divides_joined (h : Held V S G) (ht : t ∈ cells S χ dual V o y)
    (ht' : t' ∈ cells S χ dual V o y) {p : ℕ}
    (hp : p ∈ (joined dual V y t t').primeFactors) :
    p∣G ∧ ¬ p∣o.1 := by
  obtain ⟨hs,hg⟩ := joined_valid h ht ht'
  have h₀ := Nat.dvd_of_mem_primeFactors hp
  refine ⟨dvd_trans (dvd_mul_of_dvd_right h₀ o.1) hg,fun h₁ => ?_⟩
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
    ((Nat.coprime_of_squarefree_mul hs).gcd_eq_one ▸ Nat.dvd_gcd h₁ h₀)

#print axioms period_eq
#print axioms period_valid
#print axioms joined_eq
#print axioms joined_valid
#print axioms mul_raise
#print axioms raises_coprime
#print axioms column_pos
#print axioms raised_period
#print axioms divides_joined
#print axioms PrimeGap186.squarefree_lcm_pair
end PrimeGap37.PeriodFront.Outer
