import Target168PeriodFrontOuterLine

/-! research/dhl37/target168_periodfront_outer.md §22. The c-edge and all E masks
are kept when expanding the finite short sum. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront.Outer
open Opening Window

variable {o y : Label} {V : Member → ℕ} {dual : Bool} {t t' : Entry}
    {M d s E : ℕ} {ℓ k k' : ℤ}

theorem short_split [NeZero o.1]
    (hr : d*s=y.1) (hl : joined dual V y t t'=E*(M*d))
    (hc : E.Coprime (M*d)) (hb : (E:ℤ)∣detPair dual V t t' k k')
    (N C : ℝ) (φ : ℝ → ℝ) (a i j : ℕ) (ℓ : ℤ) :
    shortSum dual V o y t t' N C φ a i j ℓ k k' =
      ∑ b ∈ lines o.1 y.1 i j ℓ,
        face o.1 (E*(M*d):ℕ) y.1 b i j ℓ (detPair dual V t t' k k') *
          ∑ S ∈ E.primeFactors.powerset, (-1:ℂ)^S.card *
            lineSum o.1 b M d E (localRoot (owner₁ t t') (owner₂ t t') a i j)
              (localShift (owner₂ t t') s ℓ) (detPair dual V t t' k k') S N C φ := by
  let A := localRoot (owner₁ t t') (owner₂ t t') a i j
  let ρ := localShift (owner₂ t t') s ℓ
  let B := detPair dual V t t' k k'
  have he (n : ℕ) : physical dual V o y t t' a i j n ℓ k k' =
      face o.1 (E*(M*d):ℕ) y.1 n i j ℓ B * residual o.1 (E*(M*d)) d 1 A ρ B n := by
    rw [physical_d hr,hl]
    rfl
  have hx (n : ℕ) := (he n).trans (split_entry hc hb A ρ y.1 i j n ℓ)
  simp only [shortSum,hx,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [lineSum,mul_sum,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  dsimp only [A,ρ,B]
  ring

theorem actual_split {G : ℕ} {T : Finset Member} {χ : Palette G}
    (h : Held V T G) (ht : t ∈ cells T χ dual V o y)
    (ht' : t' ∈ cells T χ dual V o y) (hr : d*s=y.1)
    (hl : joined dual V y t t'=E*(M*d))
    (he : (detPair dual V t t' k k').natAbs.gcd (joined dual V y t t')=E) :
    0<E ∧ E.Coprime (M*d) ∧ o.1.Coprime (E*(M*d)) ∧ Squarefree (M*d) ∧
      (E:ℤ)∣detPair dual V t t' k k' ∧
      M.Coprime (detPair dual V t t' k k'/(E:ℤ)).natAbs ∧
      d.Coprime (detPair dual V t t' k k'/(E:ℤ)).natAbs ∧
      E*(M*d) = d*s*y.2.1*y.2.2*Nat.lcm (column dual V t) (column dual V t') := by
  have hs := (joined_valid h ht ht').1
  rw [hl] at hs he
  have hp := Nat.pos_of_ne_zero hs.of_mul_right.of_mul_left.ne_zero
  obtain ⟨hu,hv,hw⟩ := (full_gcd hp M d _).mp he
  exact ⟨hp,Nat.coprime_of_squarefree_mul hs.of_mul_right,Nat.coprime_of_squarefree_mul hs,
    hs.of_mul_right.of_mul_right,hu,hv,hw,by rw [hr,←hl]; rfl⟩

#print axioms short_split
#print axioms actual_split
#print axioms PrimeGap37.PeriodFront.Window.all_masks
#print axioms PrimeGap37.PeriodFront.Window.full_gcd
end PrimeGap37.PeriodFront.Outer

