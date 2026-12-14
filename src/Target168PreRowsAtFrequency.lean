import Target168PreRowsBothLegs
/-! Physical nonzero mode before estimating its magnitude. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreSecond
open PreDiv PreShared PreMoving PreCenter
set_option maxHeartbeats 3200000

variable {X a v : ℕ} {H u s l M : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {r : ℕ × ℕ} {ψ : ℤ → ℝ} {φ : ℝ → ℂ}

variable {c : ℤ}

theorem one_mode {z : PreRows.Sample (common r) (c.natAbs.gcd (v*common r))}
    (hz : Reads ⟨v,r.1,r.2,c⟩ z) (hc : c ≠ 0) (m n : ℕ)
    (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) (φ : ℝ → ℂ) :
    (PreRows.outer z:ℂ) *
      (β r.1 v * star (β r.2 v) * (φ ((c:ℝ)/period ⟨v,r.1,r.2,c⟩)/
        (period ⟨v,r.1,r.2,c⟩:ℂ))) *
        single z (b t) (effective a t) α m n =
    weight t v r (m,n) β α * mode t a v r (m,n) φ c := by
  have hg : 0 < common r :=
    Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) (Nat.pos_of_ne_zero z.sq.ne_zero)
  have hU : (reduce r).1 = z.u.val :=
    (congrArg (fun i => i / common r) hz.u.symm).trans (Nat.mul_div_cancel_left _ hg)
  have hV : (reduce r).2 = z.v.val :=
    (congrArg (fun i => i / common r) hz.v.symm).trans (Nat.mul_div_cancel_left _ hg)
  have hC : period ⟨v,r.1,r.2,c⟩ = ((reduce r).1:ℝ)*(reduce r).2*((v:ℝ)*common r) := rfl
  have h := double_leg z (effective a t) t m n α β
  have hc' : (↑(c.natAbs.gcd (v*common r)):ℤ)*z.c₀ = c := hz.c
  have hu : common r * z.u.val = r.1 := hz.u
  have hv : common r * z.v.val = r.2 := hz.v
  have hs : z.s.val = v := hz.s
  rw [hc',hu,hv,hs] at h
  rw [mul_assoc, mul_right_comm (β r.1 v * star (β r.2 v)), h, hC]
  simp only [weight,mode,fourierG,ite_eq_right hc,hU,hV,PreRows.outer,hs,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

theorem labels_sum (ms : Finset ℕ+) (K : ℕ × ℕ → ℂ) :
    (∑ p ∈ labels ms ×ˢ labels ms, K p) =
      ∑ i, ∑ k, K (labelAt ms i,labelAt ms k) := by
  rw [← labels_eq,sum_product,PreRegular.interval,sum_image (label_inj ms).injOn]
  exact sum_congr rfl fun _ _ => by rw [sum_image (label_inj ms).injOn]

theorem signed_eq (F : Linked X H u s l M t S R)
    (hv : v ∈ S) (hr : r ∈ R v ×ˢ R v) (hc : c ≠ 0)
    (ms : Finset ℕ+) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) (φ : ℝ → ℂ) :
    signed ⟨v,r.1,r.2,c⟩ (b t) (effective a t) α (labelAt ms) β φ =
    ∑ p ∈ labels ms ×ˢ labels ms, weight t v r p β α * mode t a v r p φ c := by
  have hd : within S R ⟨v,r.1,r.2,c⟩ :=
    ⟨hv,(mem_product.mp hr).1,(mem_product.mp hr).2,hc⟩
  have hr' : ∃ z : PreRows.Sample (PreMoving.pair ⟨v,r.1,r.2,c⟩).1
      (PreMoving.pair ⟨v,r.1,r.2,c⟩).2,
      Reads ⟨v,r.1,r.2,c⟩ z := by
    obtain ⟨z,hz,_⟩ := sample_of_pair F hd
      (show PreMoving.pair ⟨v,r.1,r.2,c⟩ = (common r,c.natAbs.gcd (v*common r)) from rfl)
    exact ⟨z,hz⟩
  rw [signed,dite_eq_left hr',both,labels_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun k _ =>
    one_mode (t:=t) (a:=a) (r:=r) hr'.choose_spec hc (labelAt ms i) (labelAt ms k) α β φ

end PrimeGap37.PreSecond
end
