import Target168PeriodFrontOuterBand

/-! target168_periodfront_outer.md §7. The common nonzero frequency
window, with the four unit comparisons kept separate. -/
noncomputable section
open Finset PrimeGap186
open scoped SchwartzMap FourierTransform
namespace PrimeGap37.PeriodFront.Outer
open Opening

theorem tail_nn (ψ : 𝓢(ℝ,ℂ)) (J : ℕ) : 0 ≤ tailConstant ψ J :=
  mul_nonneg (apply_nonneg _ _) (tsum_nonneg (fun _ => by positivity))

variable {S : Finset (ℕ × ℕ)} {x G a b : ℕ} {sm : Finset ℕ} {w : ℕ → ℝ}
    {M N T R Q : ℝ} {ψ : 𝓢(ℝ,ℂ)} {z : ℕ × ℕ → ℂ}

theorem card_coarse (hx : 1<x) (hs : ∀ p ∈ S, Bounds x N p) :
    (S.card:ℝ) ≤ x := by
  have hu : S ⊆ (Icc 1 (shortTop x)) ×ˢ (Icc 1 (longTop x)) := by
    intro p hp
    have h := hs p hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h.centre.1,h.first⟩,
      mem_Icc.mpr ⟨h.centre.2.2.1,h.second⟩⟩
  have hc := card_le_card hu
  rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel,
    Nat.mul_comm] at hc
  have hq : (shortTop x:ℝ) ≤ (shortTop x:ℝ)^2 := by
    exact_mod_cast (Nat.le_self_pow two_ne_zero (shortTop x))
  apply le_trans _ (coarse_product hx)
  have hh : (S.card:ℝ) ≤ ((longTop x * shortTop x:ℕ):ℝ) := Nat.cast_le.mpr hc
  rw [Nat.cast_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))

theorem period_coarse {u v r : ℕ} (hx : 1<x) (hM : 1≤M)
    (hu : Bounds x N (u,r)) (hv : Bounds x N (v,r)) :
    ((r*Nat.lcm u v:ℕ):ℝ)/M ≤ x := by
  have hvv : Nat.lcm u v ≤ shortTop x * shortTop x :=
    (Nat.le_of_dvd (Nat.mul_pos hu.centre.1 hv.centre.1) (Nat.lcm_dvd_mul u v)).trans
      (Nat.mul_le_mul hu.first hv.first)
  have h : r * Nat.lcm u v ≤ longTop x * shortTop x ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hu.second hvv
  refine (div_le_self (Nat.cast_nonneg _) hM).trans ?_
  have ht := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_mul (longTop x),Nat.cast_pow] at ht
  exact ht.trans (coarse_product hx)

theorem packet_tail (hx : 1<x) (hM : 1≤M) (ht : 0<T) (hr : 0<R)
    (hc : HasCompactSupport ψ) (hs : sampled sm w M ψ)
    (hd : ∀ p ∈ S, Bounds x N p)
    (hbox : ∀ p ∈ S, (p.1:ℝ) ≤ 2*Q ∧ (p.2:ℝ) ≤ 2*R)
    {i j : ℕ} (hreg : regular S a i j) (hz : ∀ p ∈ S, ‖z p‖ = 1)
    (β : ℕ →₀ ℂ) (J : ℕ) :
    ‖packet S β z (gap sm w (8*T*R*Q^2/M) M ψ a i j)‖ ≤
      (S.card:ℝ)^3 * shortNorm β ^ 2 * (tailConstant ψ J * x/T^J) := by
  have hnn := tail_nn ψ J
  have hm := zero_lt_one.trans_le hM
  refine packet_norm S β z (by positivity) hz _ ?_
  intro r p₁ hp₁ p₂ hp₂ n m
  have hf (p : ℕ × ℕ) (hp : p ∈ S.filter (fun p => p.2 = r)) :
      (p.1,r) ∈ S := by rw [←(mem_filter.mp hp).2]; exact (mem_filter.mp hp).1
  have hp := hf p₁ hp₁
  have hp' := hf p₂ hp₂
  obtain ⟨hq,hr',h₁,ha,hb,_⟩ := hreg _ hp
  obtain ⟨hq',_,h₂,_,_,hb'⟩ := hreg _ hp'
  let : NeZero p₁.1 := ⟨hq.ne'⟩
  let : NeZero p₂.1 := ⟨hq'.ne'⟩
  let : NeZero r := ⟨hr'.ne'⟩
  have hi := cap_scale hm ht (hbox _ hp).2 (hbox _ hp).1 (hbox _ hp').1
  exact (band_error hm hc hs h₁ h₂ ha hb hb' ht (by positivity) hi J n m).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (period_coarse hx hM (hd _ hp) (hd _ hp')) hnn) (by positivity))

theorem high_tail (hx : 1<x) (hM : 1≤M) (ht : 0<T) (hr : 0<R)
    (hc : HasCompactSupport ψ) (hs : sampled sm w M ψ)
    (hd : ∀ p ∈ S, Bounds x N p)
    (hbox : ∀ p ∈ S, (p.1:ℝ) ≤ 2*Q ∧ (p.2:ℝ) ≤ 2*R)
    (hG : 0<G) (ha : a.Coprime G) (hb : b.Coprime G)
    (hg : ∀ p ∈ S, p.1*p.2 ∣ G) (hz : ∀ p ∈ S, ‖z p‖ = 1)
    (β : ℕ →₀ ℂ) (J : ℕ) :
    ‖high S β z M ψ a b - bandHigh S β z (8*T*R*Q^2/M) M ψ a b‖ ≤
      4 * ((S.card:ℝ)^3 * shortNorm β ^ 2 * (tailConstant ψ J * x/T^J)) := by
  have hpair : ∀ p ∈ S, p.1.Coprime p.2 ∧ p.1*p.2 ∣ G :=
    fun p hp => ⟨(hd p hp).centre.2.2.2.2,hg p hp⟩
  have h {i j : ℕ} (hi : i.Coprime G) (hj : j.Coprime G) :=
    packet_tail hx hM ht hr hc hs hd hbox (regular_of_unit hG ha hi hj hpair) hz β J
  rw [high_gap S β z hG ha hb hpair (zero_lt_one.trans_le hM) hc hs,contrast]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) (h hb hb)).trans ?_
  refine (add_le_add (add_le_add (norm_sub_le _ _) (h hb ha)) le_rfl).trans ?_
  exact (add_le_add (add_le_add (add_le_add (h ha ha) (h ha hb)) le_rfl) le_rfl).trans_eq
    (by ring)

#print axioms tail_nn
#print axioms card_coarse
#print axioms period_coarse
#print axioms packet_tail
#print axioms high_tail
end PrimeGap37.PeriodFront.Outer


