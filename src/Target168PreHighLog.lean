import Target168PreHighCells
/-! The remote-frequency threshold follows from the original level
and truncation alone. In particular no lower bound on H_b is needed. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

theorem short_frequency {q : ℕ+} {x : FreeAxis} {h : ℤ}
    (hx : 1 < X) (hq : (q.val:ℝ) < (X:ℝ)^(0.539:ℝ)) (hn : 1 ≤ x.N)
    (hh : h ∈ ExtH.freqBox (x.len q (trunc X))) : part q.val h.natAbs ≤ X := by
  obtain ⟨h0,hu⟩ := ExtH.mem_freqBox.mp hh
  refine (Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (part_dvd _ _)).trans ?_
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx.le
  have ht : 0 ≤ trunc X := by unfold trunc; positivity
  have hr := hu.trans ((div_le_self (mul_nonneg ht
    (show 0 ≤ scale q by unfold scale; positivity)) hn).trans
    (mul_le_mul_of_nonneg_left ((in_band q).1.trans hq.le) ht))
  rw [trunc,← Real.rpow_add (zero_lt_one.trans_le hx')] at hr
  have hb := hr.trans ((Real.rpow_le_rpow_of_exponent_le hx'
    (by norm_num : (1/100000000:ℝ)/2+0.539 ≤ 1)).trans_eq (Real.rpow_one _))
  exact_mod_cast (show (h.natAbs:ℝ) ≤ X by simpa using hb)

theorem Family.support_bound (G : Family X H u s l m Q)
    (hq : ∀ q ∈ Q, (q.val:ℝ) < (X:ℝ)^(0.539:ℝ))
    {x y z : FreeAxis} (hx : 1 ≤ x.N) (hy : 1 ≤ y.N) (hz : 1 ≤ z.N)
    {t : Triple} (ht : t ∈ G.keys x y z) : P t ≤ X^3 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨h1,h2,h3⟩ := Family.mem_points.mp hp
  have h0 : 1 < X := (G.baseX p.1) ▸ (G.Z p.1).hx
  have h := hq _ p.1.property
  change part (G.Z p.1).Q p.2.h₁.natAbs * part (G.Z p.1).Q p.2.h₂.natAbs *
    part (G.Z p.1).Q p.2.h₃.natAbs ≤ _
  rw [G.orig,show X^3 = X*X*X by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (short_frequency h0 h hx h1)
    (short_frequency h0 h hy h2)) (short_frequency h0 h hz h3)

theorem live_logK {Z : Physical} {d : ℝ} (S : SixthSelection Z H u s l m d)
    (h : Fourier) (r : ℕ+) (hm : 0 ≤ m) (hp : h.P Z ≤ Z.x^3) :
    Leg.logK S h r ≤ 5 := by
  have hq : 0 ≤ Z.q := index_nonneg Z (Nat.pos_of_ne_zero Z.squarefree.ne_zero)
  have hu : Z.index (Leg.U S h r) ≤ Z.q :=
    index_dvd Z ((Leg.product S h r) ▸ dvd_mul_left _ _) (Nat.pos_of_ne_zero Z.squarefree.ne_zero)
  have hb := index_nonneg Z (h.b_pos Z)
  have ht := index_mono Z (h.P_pos Z) hp
  have hh : Z.index (Z.x^3) = 3 := by
    rw [Physical.index,Nat.cast_pow,Real.log_pow,mul_div_cancel_right₀ _ Z.log_x_ne]
    norm_num
  unfold Leg.logK
  linarith only [hq,hu,hb,ht,hh,hm]

#print axioms short_frequency
#print axioms Family.support_bound
#print axioms live_logK

end PrimeGap37.PreDiv
end

