import Target168PreAxis
/-! rough_initial §1: identify the original positive integers in a fixed
unit residue with the Z-lattice in axis_poisson, including both endpoints. -/
open Finset
open scoped Classical FourierTransform ContDiff
noncomputable section
namespace PrimeGap37.PrePoisson
open RoughInitial ExtV
variable {q : ℕ} [NeZero q]

def axisSum (F : ℝ → ℂ) (N : ℝ) (S : Finset ℕ) (u : Root q) : ℂ :=
  ∑ n ∈ S, if (n : ZMod q) = (u : ZMod q) then F ((n:ℝ)/N) else 0

def supported (F : ℝ → ℂ) (N : ℝ) (S : Finset ℕ) : Prop :=
  ∀ z : ℤ, F ((z:ℝ)/N) ≠ 0 → ∃ n ∈ S, (n : ℤ) = z

theorem positive_support {F : ℝ → ℂ} {N c C : ℝ} (hN : 0 < N) (hc : 0 < c)
    (h : ∀ t, F t ≠ 0 → c ≤ t ∧ t ≤ C) :
    supported F N (Icc 1 ⌊C*N⌋₊) := by
  intro z hz
  obtain ⟨hl,hu⟩ := h _ hz
  have hp := (lt_div_iff₀ hN).mp (hc.trans_le hl)
  rw [zero_mul] at hp
  have hpos : 0 < z := by exact_mod_cast hp
  refine ⟨z.toNat,mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩,by omega⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
  exact (div_le_iff₀ hN).mp hu

theorem axis_lattice (F : ℝ → ℂ) (N : ℝ) (S : Finset ℕ)
    (hS : supported F N S) (u : Root q) : axisSum F N S u = lattice F N u := by
  let r : ℤ := ((u : ZMod q).val : ℤ)
  let I : Finset ℕ := S.filter fun n : ℕ => (n : ZMod q) = (u : ZMod q)
  let idx := fun n : ℕ => ((n:ℤ)-r)/(q:ℤ)
  have hr : (r : ZMod q) = (u : ZMod q) := by simp [r]
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hrec : ∀ n ∈ I, r + (q:ℤ) * idx n = (n : ℤ) := by
    intro n hn
    have hd : (q : ℤ) ∣ (n:ℤ) - r := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub,hr, Int.cast_natCast]
      exact (mem_filter.mp hn).2.symm
    rw [show idx n = ((n:ℤ)-r)/(q:ℤ) from rfl, Int.mul_ediv_cancel' hd]
    ring
  have hinj : Set.InjOn idx I := by
    intro n hn m hm hnm
    have he := hrec n hn
    rw [hnm,hrec m hm] at he
    omega
  unfold axisSum lattice
  rw [← sum_filter,tsum_eq_sum (s := I.image idx)]
  · rw [sum_image hinj]
    refine sum_congr rfl fun n hn => ?_
    have he := congrArg (Int.cast : ℤ → ℝ) (hrec n hn)
    simp only [r,Int.cast_add,Int.cast_mul,Int.cast_natCast] at he
    rw [he]
  · intro k hk
    by_contra hne
    have hn : F (((r+(q:ℤ)*k:ℤ):ℝ)/N) ≠ 0 := by
      simpa only [r,Int.cast_add,Int.cast_mul,Int.cast_natCast] using hne
    obtain ⟨n,hs,he⟩ := hS _ hn
    have hu : (n : ZMod q) = (u : ZMod q) := by
      have hcast := congrArg (Int.cast : ℤ → ZMod q) he
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_self,
        zero_mul,add_zero,hr] using hcast
    have hi : n ∈ I := mem_filter.mpr ⟨hs,hu⟩
    apply hk
    refine mem_image.mpr ⟨n,hi,?_⟩
    exact mul_left_cancel₀ hq (add_left_cancel ((hrec n hi).trans he))

theorem axis_expansion (F : ℝ → ℂ) (hc : HasCompactSupport F) (hs : ContDiff ℝ ∞ F)
    {N : ℝ} (hN : 0 < N) (S : Finset ℕ) (hS : supported F N S) (u : Root q) :
    axisSum F N S u = ∑' h : ℤ, ((N : ℂ) / q * axisWeight (𝓕 F) N q h) *
      phase ZMod.stdAddChar (h : ZMod q) u := by
  rw [axis_lattice F N S hS, axis_poisson F hc hs hN]

#print axioms positive_support
#print axioms axis_lattice
#print axioms axis_expansion
end PrimeGap37.PrePoisson
end
