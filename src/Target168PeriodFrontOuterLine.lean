import Target168PeriodFrontOuterEnergy
import Target168PeriodFrontMasks

/-! research/dhl37/target168_periodfront_outer.md §22. A sum over the original lines,
not over all c residues. Crossing c=1 is included. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PeriodFront.Outer
open Opening Window

variable {c r n b L d s E M i j : ℕ} {ℓ B : ℤ}

theorem face_visible [NeZero c]
    (h : face c L r n i j ℓ B ≠ 0) : n%c∈lines c r i j ℓ := by
  have hz : (i:ZMod c)*((n:ZMod c)+(ℓ:ZMod c)*r)=(j:ZMod c)*n := by
    by_contra he
    exact h (by simp [face,he])
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (NeZero.pos _)),?_⟩
  rw [Int.modEq_iff_dvd,←level_zero]
  push_cast
  linear_combination hz

theorem face_lines [NeZero c] (L r n i j : ℕ) (ℓ B : ℤ) :
    face c L r n i j ℓ B =
      ∑ b ∈ lines c r i j ℓ, if (n:ZMod c)=(b:ZMod c) then face c L r b i j ℓ B else 0 := by
  have he (b : ℕ) (hb : b ∈ lines c r i j ℓ) :
      (n:ZMod c)=(b:ZMod c) ↔ n%c=b := by
    rw [ZMod.natCast_eq_natCast_iff]
    change n%c=b%c ↔ _
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)]
  have hr : ((n%c:ℕ):ZMod c)=(n:ZMod c) :=
    (ZMod.natCast_eq_natCast_iff _ _ c).mpr (Nat.mod_modEq n c)
  symm
  rw [sum_eq_single (n%c)]
  · rw [hr,ite_eq_left rfl]
  · intro b hb hne
    exact ite_eq_right (fun h => hne ((he b hb).mp h).symm)
  · intro hm
    have hz : face c L r n i j ℓ B=0 := by
      by_contra h
      exact hm (face_visible h)
    rw [hr,hz,ite_self]

def residual (c L d E : ℕ) (A ρ : Points) (B : ℤ) (n : ℕ) :=
  ∏ p ∈ L.primeFactors, polar L d c E A ρ B p (n:ZMod p)

def lineTest (c b d : ℕ) (ρ : Points) (S : Finset ℕ) (n : ℕ) :=
  (n:ZMod c)=(b:ZMod c) ∧ ∀ p∈S, (n:ZMod p)+ρ p*d=0

def lineSum (c b M d E : ℕ) (A ρ : Points) (B : ℤ) (S : Finset ℕ)
    (N C : ℝ) (φ : ℝ → ℝ) :=
  ∑ n ∈ Icc 1 (top C N), (φ (n/N):ℂ) *
    (if lineTest c b d ρ S n then residual c (M*d) d E A ρ B n else 0)

theorem split_entry [NeZero c] (h : E.Coprime (M*d)) (hb : (E:ℤ)∣B)
    (A ρ : Points) (r i j n : ℕ) (ℓ : ℤ) :
    face c (E*(M*d):ℕ) r n i j ℓ B * residual c (E*(M*d)) d 1 A ρ B n =
      ∑ b ∈ lines c r i j ℓ, face c (E*(M*d):ℕ) r b i j ℓ B *
        ∑ S ∈ E.primeFactors.powerset, (-1:ℂ)^S.card *
          (if lineTest c b d ρ S n then residual c (M*d) d E A ρ B n else 0) := by
  have he := all_masks h hb c d A ρ (n:ℤ)
  simp only [Int.cast_natCast] at he
  rw [face_lines,residual,he,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul,mul_sum,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases hp : (n:ZMod c)=(b:ZMod c) <;>
    by_cases hz : ∀ p∈S, (n:ZMod p)+ρ p*d=0 <;>
    simp [hp,hz,lineTest,residual]

#print axioms face_visible
#print axioms face_lines
#print axioms split_entry
end PrimeGap37.PeriodFront.Outer


