import Target168PreRowsMonomial

/-! The shell majorant in 10_preli.tex:1006,1020 and
target168_periodfront_rows.md:90--95. The sum uses s√(uv) and the original
Poisson envelope. No arbitrary weight or error term is substituted for T₂. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows
open ExtVRows

variable {g e : ℕ} {ι : Type*} {N : ℕ} (I : Finset ι) (σ : ι → Sample g e)
  (X Y : ι → Fin N → ℂ) (L : Key → Matrix (Fin N) (Fin N) ℂ)

def outer (a : Sample g e) :=
  (a.s.val : ℝ) * Real.sqrt ((a.u.val : ℝ) * a.v.val)

def envelope (C K' : ℝ) :=
  ∑ i ∈ I, outer (σ i) * poissonWeight C K' * ‖rowInner (L (group (σ i))) (X i) (Y i)‖

/-- The constants A and B contain the fixed dyadic comparability factors. -/
structure Ranges (V U A B : ℝ) : Prop where
  ha : 0 ≤ A
  hb : 0 ≤ B
  s : ∀ i ∈ I, ((σ i).s.val : ℝ) ≤ A * V
  u : ∀ i ∈ I, ((σ i).u.val : ℝ) ≤ B * U
  v : ∀ i ∈ I, ((σ i).v.val : ℝ) ≤ B * U

theorem outer_le {V U A B : ℝ} (hb : Ranges I σ V U A B) {i : ι} (hi : i ∈ I) :
    outer (σ i) ≤ A * B * (V * U) := by
  have hbU := (Nat.cast_nonneg _).trans (hb.u i hi)
  have hA := (Nat.cast_nonneg _).trans (hb.s i hi)
  have hp := mul_le_mul (hb.u i hi) (hb.v i hi) (Nat.cast_nonneg _) hbU
  rw [← sq] at hp
  have ht := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_sq hbU] at ht
  exact (mul_le_mul (hb.s i hi) ht (Real.sqrt_nonneg _) hA).trans_eq (by ring)

theorem envelope_le {C K' R V U A B : ℝ} (hb : Ranges I σ V U A B)
    (hc : 0 < C) (hk : 0 < K') (hr : rC C K' ≤ R) :
    envelope I σ X Y L C K' ≤ (A * B * (V * U) * (R/C)) * total I σ X Y L := by
  rw [rC_eq_poissonWeight_mul] at hr
  have hp := (le_div_iff₀ hc).mpr hr
  have hpn : 0 ≤ poissonWeight C K' := by unfold poissonWeight; positivity
  rw [total, mul_sum]
  apply sum_le_sum
  intro i hi
  have hn : 0 ≤ outer (σ i) := by unfold outer; positivity
  have h := outer_le I σ hb hi
  exact mul_le_mul_of_nonneg_right (mul_le_mul h hp hpn (hn.trans h)) (norm_nonneg _)

theorem envelope_sharp {C0 H V U W M E Es D A B K' R : ℝ} {K : Costs}
    (h : Global I σ X Y L C0 H V U W M E Es D K)
    (hb : Ranges I σ V U A B) (hk : 0 < K') (hr : rC (E*C0) K' ≤ R) :
    envelope I σ X Y L (E*C0) K' ≤
      (A * B * loss K) * sharp V U W M E Es R D := by
  have he := zero_lt_one.trans_le h.he
  have hc := mul_pos he h.hc
  have hr0 : 0 ≤ R := le_trans (by unfold rC; positivity) hr
  have hfactor : 0 ≤ A*B*(V*U)*(R/(E*C0)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hb.ha hb.hb)
      (mul_nonneg h.hv.le h.hu.le)) (div_nonneg hr0 hc.le)
  apply (envelope_le I σ X Y L hb hc hk hr).trans
  apply (mul_le_mul_of_nonneg_left
    (global_intermediate I σ X Y L C0 H V U W M E Es D K h) hfactor).trans_eq
  rw [← sharp_eq h.hc h.hv h.hw h.hm he h.hes h.hd]
  ring

theorem envelope_moving {x v u w m a b rc z C0 H A B K' C : ℝ} {K : Costs}
    (hx : 0 < x) (hc : C = x^a * C0)
    (h : Global I σ X Y L C0 H (x^v) (x^u) (x^w) (x^m) (x^a) (x^b) (x^z) K)
    (hb : Ranges I σ (x^v) (x^u) A B) (hk : 0 < K') (hr : rC C K' ≤ x^rc) :
    envelope I σ X Y L C K' ≤ (A * B * loss K) * movingRow x v u w m a b rc z := by
  subst C
  exact (envelope_sharp I σ X Y L h hb hk hr).trans
    (mul_le_mul_of_nonneg_left (sharp_le_moving hx h.he)
      (mul_nonneg (mul_nonneg hb.ha hb.hb) (loss_nonneg K)))

end PrimeGap37.PreRows
end
