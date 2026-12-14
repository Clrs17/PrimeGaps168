import Target168PreRowsFormula
import Target168PreCut
/-! 182 companion (poisson), proof by reusing the initial-axis theorem
PrePoisson.AxisSource.progression_hasSum for every residue, at the actual
integer C. No second analytic Poisson assumption is needed. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreSecond
open PreDiv PreShared PreMoving PreCenter
set_option maxHeartbeats 3200000

variable {X a v : ℕ} {H u s l M : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {r : ℕ × ℕ} {ψ : ℤ → ℝ} {φ : ℝ → ℂ}

open scoped SchwartzMap FourierTransform
open PrePoisson.AxisSource
variable {q : ℕ} [NeZero q] {Hb : ℝ}

theorem supported (hH : 0 < Hb) (Ψ : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport Ψ) :
    ∃ L : Finset ℤ, ∀ ℓ ∉ L, Ψ ((ℓ:ℝ)/Hb) = 0 := by
  have h : IsCompact (tsupport Ψ) := hc
  obtain ⟨C,hC⟩ := h.isBounded.exists_norm_le
  refine ⟨Icc (-⌈C*Hb⌉) ⌈C*Hb⌉,fun ℓ hℓ => ?_⟩
  by_contra hn
  have h₁ := hC _ (subset_tsupport _ hn)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hH] at h₁
  have hl := ((div_le_iff₀ hH).mp h₁).trans (Int.le_ceil (C*Hb))
  have h₂ : |ℓ| ≤ ⌈C*Hb⌉ := by exact_mod_cast hl
  exact hℓ (mem_Icc.mpr (abs_le.mp h₂))

theorem progression_values (hH : 0 < Hb) (Ψ : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport Ψ)
    (z : ZMod q) :
    HasSum (fun ℓ : ℤ => if (ℓ:ZMod q) = z then Ψ ((ℓ:ℝ)/Hb) else 0)
      (progression q Hb Ψ z) := by
  obtain ⟨L,hL⟩ := supported hH Ψ hc
  let f := fun ℓ : ℤ => if (ℓ:ZMod q) = z then Ψ ((ℓ:ℝ)/Hb) else 0
  let i := fun k : ℤ => (z.val:ℤ) + (q:ℤ)*k
  have hi : Function.Injective i := fun _ _ h =>
    mul_left_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast NeZero.ne q) (add_left_cancel h)
  have hval (k : ℤ) : (i k : ZMod q) = z := by simp [i]
  have hs : ∀ ℓ ∉ Set.range i, f ℓ = 0 := by
    intro ℓ hℓ
    apply ite_eq_right
    intro he
    have hd : (q:ℤ) ∣ ℓ-(z.val:ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simp [he]
    exact hℓ ⟨(ℓ-(z.val:ℤ))/q, by unfold i;rw [Int.mul_ediv_cancel' hd];ring⟩
  have ha : HasSum f (∑ ℓ ∈ L, f ℓ) :=
    hasSum_sum_of_ne_finset_zero fun ℓ hℓ => by simp only [f,hL ℓ hℓ,ite_self]
  have he := ((hi.hasSum_iff hs).mpr ha).tsum_eq
  have he' : progression q Hb Ψ z = ∑ ℓ ∈ L, f ℓ := by
    refine Eq.trans ?_ he
    unfold progression
    refine tsum_congr fun k => ?_
    rw [Function.comp_apply,show f (i k) = Ψ (((i k):ℝ)/Hb) from ite_eq_left (hval k)]
    simp only [i,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [he']
  exact ha

def dft (q : ℕ) [NeZero q] (G : ℤ → ℂ) (c : ℤ) : ℂ :=
  ∑ z : ZMod q, G z.val * ZMod.stdAddChar (z*(c:ZMod q))

theorem axis_second (hH : 0 < Hb) (Ψ : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport Ψ)
    (G : ℤ → ℂ) (hg : ∀ ℓ : ℤ, G ((ℓ:ZMod q).val) = G ℓ) :
    HasSum (fun c : ℤ => sample q Hb Ψ c * dft q G c)
      (∑' ℓ : ℤ, Ψ ((ℓ:ℝ)/Hb) * G ℓ) := by
  have ha := hasSum_sum (s:=(univ:Finset (ZMod q)))
    (fun z _ => (progression_values hH Ψ hc z).mul_left (G z.val))
  have ht : HasSum (fun ℓ : ℤ => Ψ ((ℓ:ℝ)/Hb) * G ℓ)
      (∑ z : ZMod q, G z.val * progression q Hb Ψ z) := by
    refine ha.congr_fun fun ℓ => ?_
    simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,hg]
    exact mul_comm _ _
  rw [ht.tsum_eq]
  have hb := hasSum_sum (s:=(univ:Finset (ZMod q)))
    (fun z _ => (progression_hasSum q hH Ψ hc z).mul_left (G z.val))
  refine hb.congr_fun fun c => ?_
  rw [dft,mul_sum]
  exact sum_congr rfl fun z _ => mul_left_comm _ _ _

end PrimeGap37.PreSecond
end
