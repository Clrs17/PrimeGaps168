import Target168PeriodFrontOpening
import Target168PeriodFrontPoisson

/-! target168_periodfront_opening.md §2.
Periodisation of the original mixed fibre with a compact nonnegative long cutoff. -/
noncomputable section
open Finset PrimeGap186 PrimeGap37.PeriodFront.Window
open scoped SchwartzMap FourierTransform

namespace PrimeGap37.PeriodFront.Opening

def sampled (sm : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) : Prop :=
  ∀ j : ℤ, ψ ((j:ℝ)/M) = if 0≤j ∧ j.toNat ∈ sm then (w j.toNat:ℂ) else 0

theorem sampled_nat {sm : Finset ℕ} {w : ℕ → ℝ} {M : ℝ} {ψ : 𝓢(ℝ,ℂ)}
    (hs : sampled sm w M ψ) {n : ℕ} (hn : n∈sm) : ψ ((n:ℝ)/M) = (w n:ℂ) := by
  simpa only [Int.cast_natCast,Int.toNat_natCast,Int.natCast_nonneg,hn,true_and,ite_true]
    using hs (n:ℤ)

theorem sampled_progression {sm : Finset ℕ} {w : ℕ → ℝ} {M : ℝ} {ψ : 𝓢(ℝ,ℂ)}
    (hs : sampled sm w M ψ) {P : ℕ} [NeZero P] (y : ZMod P) :
    progression P M ψ y =
      ∑ m ∈ sm.filter (fun m => Nat.ModEq P m y.val), (w m:ℂ) := by
  let S := sm.filter (fun m => Nat.ModEq P m y.val)
  let j (m : ℕ) : ℤ := ((m:ℤ)-y.val)/P
  let i (k : ℤ) : ℤ := (y.val:ℤ)+P*k
  have hp : (P:ℤ)≠0 := Int.natCast_ne_zero.mpr (NeZero.ne _)
  have hleft (m : ℕ) (hm : m ∈ S) : i (j m) = (m:ℤ) := by
    have hd := Nat.modEq_iff_dvd.mp (mem_filter.mp hm).2.symm
    dsimp only [i,j]
    rw [Int.mul_ediv_cancel' hd]
    ring
  have hinj : Set.InjOn j (S: Set ℕ) := by
    intro m hm n hn he
    exact_mod_cast ((hleft m hm).symm.trans ((congrArg i he).trans (hleft n hn)))
  have hi (k : ℤ) : ψ (((y.val:ℝ)+P*(k:ℝ))/M) = ψ (((i k):ℝ)/M) := by
    simp only [i,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [progression,tsum_eq_sum (s:=S.image j)]
  · rw [sum_image hinj]
    refine sum_congr rfl fun m hm => ?_
    rw [hi,hleft m hm,Int.cast_natCast,sampled_nat hs (mem_filter.mp hm).1]
  · intro k hk
    rw [hi,hs,ite_eq_right]
    rintro ⟨hpos,hm⟩
    have hm' : ((i k).toNat:ℤ)=i k := Int.toNat_of_nonneg hpos
    have hcong : Nat.ModEq P (i k).toNat y.val := by
      apply Nat.ModEq.symm
      rw [Nat.modEq_iff_dvd,hm']
      exact ⟨k,by simp only [i,add_sub_cancel_left]⟩
    apply hk
    refine mem_image.mpr ⟨(i k).toNat,mem_filter.mpr ⟨hm,hcong⟩,?_⟩
    dsimp only [j]
    rw [hm']
    dsimp only [i]
    rw [add_sub_cancel_left,Int.mul_ediv_cancel_left _ hp]

def good (q₁ q₂ r b₁ b₂ n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime (q₁*r) ∧ n₂.Coprime (q₂*r) ∧ Nat.ModEq r n₁ n₂ ∧
  Nat.ModEq (q₁.gcd q₂) (b₁*n₂) (b₂*n₁)

def solves (q₁ q₂ r a b₁ b₂ n₁ n₂ y : ℕ) : Prop :=
  y < r * Nat.lcm q₁ q₂ ∧ y.Coprime (r * Nat.lcm q₁ q₂) ∧
  Nat.ModEq r (y*n₁) a ∧ Nat.ModEq q₁ (y*n₁) b₁ ∧
  Nat.ModEq r (y*n₂) a ∧ Nat.ModEq q₂ (y*n₂) b₂

def root (q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ) : ℕ := by
  classical
  exact if h : ∃ y, solves q₁ q₂ r a b₁ b₂ n₁ n₂ y then h.choose else 0

variable {q₁ q₂ r a b₁ b₂ n₁ n₂ : ℕ}

theorem root_solves [NeZero q₁] [NeZero q₂] [NeZero r]
    (h₁ : q₁.Coprime r) (h₂ : q₂.Coprime r) (ha : a.Coprime r)
    (hb : b₁.Coprime q₁) (hb' : b₂.Coprime q₂) (hg : good q₁ q₂ r b₁ b₂ n₁ n₂) :
    solves q₁ q₂ r a b₁ b₂ n₁ n₂ (root q₁ q₂ r a b₁ b₂ n₁ n₂) := by
  have hex : ∃ y, solves q₁ q₂ r a b₁ b₂ n₁ n₂ y :=
    (mixedFiber_progression_residue_exists_unique q₁ q₂ r a b₁ b₂ n₁ n₂
      h₁ h₂ ha hb hb' hg.1 hg.2.1 hg.2.2.1 hg.2.2.2).exists
  rw [root,dite_eq_left hex]
  exact hex.choose_spec

theorem mixed_progression [NeZero q₁] [NeZero q₂] [NeZero r]
    {P : ℕ} [NeZero P] (hP : P = r * Nat.lcm q₁ q₂)
    {sm : Finset ℕ} {w : ℕ → ℝ} {M : ℝ} {ψ : 𝓢(ℝ,ℂ)} (hs : sampled sm w M ψ)
    (h₁ : q₁.Coprime r) (h₂ : q₂.Coprime r) (ha : a.Coprime r)
    (hb : b₁.Coprime q₁) (hb' : b₂.Coprime q₂) (hg : good q₁ q₂ r b₁ b₂ n₁ n₂) :
    progression P M ψ (root q₁ q₂ r a b₁ b₂ n₁ n₂:ZMod P) =
      (mixedFiberMass sm w q₁ q₂ r a b₁ b₂ n₁ n₂:ℂ) := by
  subst P
  let y := root q₁ q₂ r a b₁ b₂ n₁ n₂
  obtain ⟨hy,_,hyr,hy₁,_,hy₂⟩ := root_solves h₁ h₂ ha hb hb' hg
  have he := (mixedFiberMass_progression_fourier sm w q₁ q₂ r a b₁ b₂ n₁ n₂
    h₁ h₂ ha hb hb' hg.1 hg.2.1 hg.2.2.1 y hyr hy₁ hy₂).1
  rw [sampled_progression hs,ZMod.val_natCast,Nat.mod_eq_of_lt hy,
    mixedFiberMass,he,Complex.ofReal_sum]

#print axioms sampled_nat
#print axioms sampled_progression
#print axioms root_solves
#print axioms mixed_progression
#print axioms PrimeGap186.mixedFiber_progression_residue_exists_unique
#print axioms PrimeGap186.mixedFiber_badGuard_zero
#print axioms PrimeGap186.mixedFiberMass_progression_fourier
end PrimeGap37.PeriodFront.Opening

