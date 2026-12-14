import Target168PreHighReindex
import Target168PreHighOuter
/-! SY 10_preli 1005–1022, 182 companion 789–798, and
target168_rough_initial §3. Only the local Fourier divisors
formula, before inserting any coefficients, is used here. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

open RoughInitial ExtV PreSecond
variable {a : ℕ} {t : Triple} {q : ℕ+} {h : Fourier}

structure Removed (ρ : Triple → ℂ) : Prop where
  size : ∀ t, ‖ρ t‖ ≤ (A t:ℝ)/(b t:ℝ)^2
  local_value : ∀ (q : ℕ+) (h : Fourier) (t : Triple), Squarefree q.val →
    part q.val h.h₁.natAbs = t.1.val → part q.val h.h₂.natAbs = t.2.1.val →
    part q.val h.h₃.natAbs = t.2.2.val →
    ∀ (a : ℕ) (m : ℕ+) (ha : a.Coprime q.val) (hm : m.val.Coprime q.val),
    complete ZMod.stdAddChar (ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime m hm)
      (h.h₁ : ZMod q.val) (h.h₂ : ZMod q.val) (h.h₃ : ZMod q.val) =
      (q.val:ℂ) * ρ t * kl t a (q.val/b t) m.val (ell t h)

def scalar (x y z : FreeAxis) (h : Fourier) (q : ℕ) : ℂ :=
  ((x.N*y.N*z.N:ℝ):ℂ)/(q:ℂ)^2 *
    (axisWeight x.ft x.N q h.h₁ * axisWeight y.ft y.N q h.h₂ *
      axisWeight z.ft z.N q h.h₃)

theorem mode_reduce {ρ : Triple → ℂ} (hρ : Removed ρ) (hs : Squarefree q.val)
    (he₁ : part q.val h.h₁.natAbs = t.1.val) (he₂ : part q.val h.h₂.natAbs = t.2.1.val)
    (he₃ : part q.val h.h₃.natAbs = t.2.2.val) (ha : a.Coprime q.val)
    (ms : Finset ℕ+) (α : ℕ+ → ℂ) (x y z : FreeAxis) :
    fullMode q a ms α x y z h = ρ t * scalar x y z h q.val *
      ∑ m ∈ labels ms, if m.Coprime q.val then
        coeff α m * kl t a (q.val/b t) m (ell t h) else 0 := by
  have hi : Set.InjOn (fun n : ℕ+ => n.val) ↑ms := fun _ _ _ _ he => Subtype.ext he
  rw [fullMode,dite_eq_left ha,labels,sum_image hi,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_pos]
  by_cases hm : m.val.Coprime q.val
  · rw [dite_eq_left hm,ite_eq_left hm,hρ.local_value q h t hs he₁ he₂ he₃ a m ha hm]
    unfold scalar mode
    push_cast
    have hq : (q.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne'
    field_simp
  rw [dite_eq_right hm,ite_eq_right hm,mul_zero]

#print axioms mode_reduce

end PrimeGap37.PreDiv
end
