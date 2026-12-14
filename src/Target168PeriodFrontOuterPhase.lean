import Target168PeriodFrontOuterGuard

/-! research/dhl37/target168_periodfront_outer.md §20. The numerator on c is reduced
using the same first comparison residue twice. Both missing unit
branches are kept in the resulting equality of first-wave products. -/
noncomputable section
open Finset
open scoped ComplexConjugate SchwartzMap Classical
namespace PrimeGap37.PeriodFront.Outer
open Opening Window

def edgePhase (c : ℕ) [NeZero c] (L i j n m : ℕ) (B : ℤ) :=
  if edge c i j n m then
    ZMod.stdAddChar ((L:ZMod c)⁻¹*((B:ZMod c)*(i:ZMod c)*(n:ZMod c)⁻¹))
  else 0

variable {G u v c L q₁ q₂ q₃ q₄ a i j r n m d s A B : ℕ} {ℓ : ℤ}

theorem wave_regular [NeZero (r*Nat.lcm q₁ q₂)] (hg : good q₁ q₂ r i j n m)
    (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a : ℕ) (h : ℤ) :
    firstWave M ψ a i j h q₁ q₂ r n m =
      sample (r*Nat.lcm q₁ q₂) M ψ h *
        ZMod.stdAddChar ((h*(root q₁ q₂ r a i j n m:ℤ):ℤ):ZMod (r*Nat.lcm q₁ q₂)) := by
  rw [firstWave,dite_eq_left (NeZero.ne (r*Nat.lcm q₁ q₂)),ite_eq_left hg]
  push_cast
  rw [mul_comm (h:ZMod (r*Nat.lcm q₁ q₂))]

theorem wave_bad (hg : ¬good q₁ q₂ r i j n m) (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a : ℕ) (h : ℤ) :
    firstWave M ψ a i j h q₁ q₂ r n m=0 := by
  by_cases hp : r*Nat.lcm q₁ q₂≠0
  · rw [firstWave,dite_eq_left hp,ite_eq_right hg]
  rw [firstWave,dite_eq_right hp]

theorem paired_wave [NeZero q₁] [NeZero q₂] [NeZero q₃] [NeZero q₄]
    [NeZero r] [NeZero c] [NeZero L]
    (h : Side G u v c L r q₁ q₂) (h' : Side G u v c L r q₃ q₄)
    (ha : a.Coprime G) (hi : i.Coprime G) (hj : j.Coprime G)
    (hr : r=d*s) (hn : (m:ℤ)=(n:ℤ)+ℓ*r)
    (hP : r*Nat.lcm q₁ q₂*A=c*L) (hQ : r*Nat.lcm q₃ q₄*B=c*L)
    (hab : A.Coprime B) (hc : c.Coprime L) (hL : Squarefree L)
    (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (h₁ h₂ : ℤ) :
    firstWave M ψ a i j h₁ q₁ q₂ r n m * conj (firstWave M ψ a i j h₂ q₃ q₄ r n m) =
      (sample (r*Nat.lcm q₁ q₂) M ψ h₁ * conj (sample (r*Nat.lcm q₃ q₄) M ψ h₂)) *
       (edgePhase c L i j n m (h₁*A-h₂*B) *
        poleProduct L d c u v a i j s ℓ (h₁*A-h₂*B) n) := by
  let : NeZero (r*Nat.lcm q₁ q₂) :=
    ⟨Nat.mul_ne_zero (NeZero.ne r) (Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂))⟩
  let : NeZero (r*Nat.lcm q₃ q₄) :=
    ⟨Nat.mul_ne_zero (NeZero.ne r) (Nat.lcm_ne_zero (NeZero.ne q₃) (NeZero.ne q₄))⟩
  by_cases hg : good q₁ q₂ r i j n m ∧ good q₃ q₄ r i j n m
  · have hx := paired_chars (P:=r*Nat.lcm q₁ q₂) (Q:=r*Nat.lcm q₃ q₄)
      (h.leg ha hi hj hg.1) (h'.leg ha hi hj hg.2) h.outside.1 h.outside.2
      h.split hr hn rfl rfl hP hQ hab hc hL h₁ h₂
    have hz : (numerator A B h₁ h₂ (root q₁ q₂ r a i j n m)
        (root q₃ q₄ r a i j n m):ZMod c) =
        ((h₁*A-h₂*B:ℤ):ZMod c)*(i:ZMod c)*(n:ZMod c)⁻¹ := by
      unfold numerator
      push_cast
      rw [h.edge_root ha hi hj hg.1,h'.edge_root ha hi hj hg.2]
      ring
    rw [wave_regular hg.1,wave_regular hg.2,map_mul,mul_mul_mul_comm]
    refine congrArg (_*·) (hx.trans ?_)
    simp only [edgePhase,ite_eq_left (h.edge_of_good hg.1),hz,poleProduct,Int.cast_natCast]
  · have ht : edgePhase c L i j n m (h₁*A-h₂*B) *
        poleProduct L d c u v a i j s ℓ (h₁*A-h₂*B) n=0 := by
      by_cases he : edge c i j n m
      · have hz : poleProduct L d c u v a i j s ℓ (h₁*A-h₂*B) n = 0 := by
          by_contra hz
          exact hg ⟨h.good_of_poles hr hn he hz,h'.good_of_poles hr hn he hz⟩
        rw [hz,mul_zero]
      rw [edgePhase,ite_eq_right he,zero_mul]
    rw [ht,mul_zero]
    by_cases h₁' : good q₁ q₂ r i j n m
    · rw [wave_bad (fun h₂' => hg ⟨h₁',h₂'⟩),map_zero,mul_zero]
    rw [wave_bad h₁',zero_mul]

#print axioms wave_regular
#print axioms wave_bad
#print axioms paired_wave
#print axioms PrimeGap37.PeriodFront.Opening.paired_chars
end PrimeGap37.PeriodFront.Outer

