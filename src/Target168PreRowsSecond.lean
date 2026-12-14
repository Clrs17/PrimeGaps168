import Target168PreRowsLift
import Target168PreRowsAtFrequency
/-! Exact second Poisson identity on the original T₂. Each fibre is summed
unconditionally on ℤ and injected into Raw. No global absolute-convergence
or estimate hypothesis is required for changing index. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreSecond
open PreDiv PreShared PreMoving PreCenter
set_option maxHeartbeats 3200000

variable {X a v : ℕ} {H u s l M : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {r : ℕ × ℕ} {ψ : ℤ → ℝ} {φ : ℝ → ℂ}

def selectPair (v : ℕ) (r : ℕ × ℕ) (f : Raw → ℂ) (d : Raw) :=
  if d.s = v then if (d.r,d.r') = r then if d.c = 0 then 0 else f d else 0 else 0

theorem pair_lift (v : ℕ) (r : ℕ × ℕ) (f : Raw → ℂ) {x : ℂ}
    (h : HasSum (fun c : ℤ => if c = 0 then 0 else f ⟨v,r.1,r.2,c⟩) x) :
    HasSum (selectPair v r f) x := by
  let i := fun c : ℤ => (⟨v,r.1,r.2,c⟩ : Raw)
  have hi : Function.Injective i := fun _ _ he => congrArg Raw.c he
  have hs : ∀ d ∉ Set.range i, selectPair v r f d = 0 := by
    intro d hd
    rw [selectPair]
    split
    next hv =>
      split
      next hr =>
        exfalso
        apply hd
        exact ⟨d.c,by cases d; cases r; simp_all [i]⟩
      next => rfl
    next => rfl
  apply (hi.hasSum_iff hs).mp
  exact h.congr_fun fun c => by simp only [Function.comp_apply,i,selectPair,Prod.mk.eta,ite_true]

theorem select_all (S : Finset ℕ) (R : ℕ → Finset ℕ) (f : Raw → ℂ) (d : Raw) :
    (∑ v ∈ S, ∑ r ∈ R v ×ˢ R v, selectPair v r f d) =
      if within S R d then f d else 0 := by
  have he (v : ℕ) : (∑ r ∈ R v ×ˢ R v, selectPair v r f d) =
      if d.s = v then
        if (d.r,d.r') ∈ R v ×ˢ R v then if d.c = 0 then 0 else f d else 0
      else 0 := by
    by_cases h : d.s = v
    · simp only [selectPair,ite_eq_left h,sum_ite_eq]
    simp only [selectPair,ite_eq_right h,sum_const_zero]
  simp_rw [he]
  rw [sum_ite_eq]
  by_cases hv : d.s ∈ S
  · rw [ite_eq_left hv]
    by_cases hr : (d.r,d.r') ∈ R d.s ×ˢ R d.s
    · rw [ite_eq_left hr]
      by_cases hc : d.c = 0
      · rw [ite_eq_left hc,ite_eq_right (show ¬within S R d from fun h => h.2.2.2 hc)]
      rw [ite_eq_right hc,ite_eq_left (show within S R d from
        ⟨hv,(mem_product.mp hr).1,(mem_product.mp hr).2,hc⟩)]
    rw [ite_eq_right hr,ite_eq_right (show ¬within S R d from
      fun h => hr (mem_product.mpr ⟨h.2.1,h.2.2.1⟩))]
  rw [ite_eq_right hv,ite_eq_right (show ¬within S R d from fun h => hv h.1)]

theorem t2_eq (F : Linked X H u s l M t S R)
    (ha : ∀ v ∈ S, ∀ r ∈ R v, Nat.Coprime a (b t*v*r))
    (ms : Finset ℕ+) (α : ℕ+ → ℂ) (β : ℕ → ℕ → ℂ)
    (hψ : ∃ L : Finset ℤ, ∀ ℓ ∉ L, ψ ℓ = 0) (hP : Poisson t a ψ φ) :
    (T2 t a S R (labels ms) (coeff α) β ψ : ℂ) = PreDiv.transformed t S R a ms α β φ := by
  let f := fun d => signed d (b t) (effective a t) (coeff α) (labelAt ms) β φ
  have hp (v : ℕ) (hv : v ∈ S) (r : ℕ × ℕ) (hr : r ∈ R v ×ˢ R v) :
      HasSum (selectPair v r f) (pairValue t a v r (labels ms) β (coeff α) ψ φ) := by
    apply pair_lift
    refine (pair_modes F ha hv hr _ _ _ hP).congr_fun ?_
    intro c
    by_cases h : c = 0
    · rw [ite_eq_left h,ite_eq_left h]
    rw [ite_eq_right h,ite_eq_right h]
    exact signed_eq F hv hr h ms (coeff α) β φ
  have ht := hasSum_sum (s:=S) (fun v hv => hasSum_sum (s:=R v ×ˢ R v) (hp v hv))
  have hf : HasSum (fun d => if within S R d then f d else 0)
      (∑ v ∈ S, ∑ r ∈ R v ×ˢ R v, pairValue t a v r (labels ms) β (coeff α) ψ φ) :=
    ht.congr_fun fun d => (select_all S R f d).symm
  rw [PreDiv.transformed,expansion _ _ _ _ _ _ _ hψ,zeroTerm,nonzeroTerm,show
    (∑' d : Raw, if within S R d then signed d (b t) (effective a t) (coeff α)
      (labelAt ms) β φ else 0) = _ from hf.tsum_eq]
  simp only [pairValue,sum_sub_distrib]
  abel

end PrimeGap37.PreSecond
end
