import Target168PreSAxisPay

/-! Bilinear §4 and Outer §7. Absolute majorization before tail truncation
on the original polar mask. No assumption on the complete character sum. -/
open Finset
open scoped Classical SchwartzMap FourierTransform
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

theorem polar_norm (L d c E : ℕ) (A ρ : Points) (B : ℤ) {Q : ℕ} (n : ZMod Q) :
    ‖mask L (polar L d c E A ρ B) n‖ ≤ 1 := by
  rw [mask,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  have h := Nat.prime_of_mem_primeFactors hp
  rw [polar,dite_eq_left h]
  let : Fact p.Prime := ⟨h⟩
  split
  · simp
  · rw [ZMod.stdAddChar_apply,Circle.norm_coe]

theorem class_norm (L d c e E : ℕ) [NeZero L] [NeZero (c*e)] (n₀ : ZMod (c*e))
    (A ρ : Points) (B k : ℤ) :
    ‖class_dft L n₀ (polar L d c E A ρ B) k‖ ≤ ((c*e:ℕ):ℝ) * L := by
  rw [class_dft]
  refine (norm_sum_le_of_le _ (fun x _ => show ‖_‖ ≤ (1:ℝ) from ?_)).trans ?_
  · split
    · rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
      exact polar_norm _ _ _ _ _ _ _ _
    · simp
  · rw [sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.card,Nat.cast_mul]

theorem poisson_norm {M d c e E : ℕ} [NeZero (c*e)] (hm : M*d ≠ 0)
    (n₀ : ZMod (c*e)) (A ρ : Points) (B : ℤ) {N : ℝ} (hn : 0 < N)
    (ψ : 𝓢(ℝ,ℂ)) (k : ℤ) :
    ‖poissonTerm M d c e E n₀ A ρ B N ψ k‖ ≤
      N * ‖(𝓕 ψ) ((k:ℝ)*N/(c*e*(M*d):ℕ))‖ := by
  let : NeZero (M*d) := ⟨hm⟩
  have hc : (0:ℝ) < (c*e:ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hl : (0:ℝ) < (M*d:ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hs := Real.sqrt_pos.mpr hl
  rw [poissonTerm,completed,dite_eq_left hm]
  simp only [norm_mul,norm_div,Complex.norm_real,Complex.norm_natCast,Real.norm_eq_abs,
    abs_of_pos hn,abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (class_norm _ _ _ _ _ _ _ _ _ _) hs.le) (by positivity)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hl.le]
  ring

namespace Grid
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} [NeZero o.1] {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (z : Member → ℂ) (α : ℕ) (q : Code) (hq : q ∈ g.points)

theorem sample_cap {J : ℝ}
    (hpair : ∀ h h' : ℤ,
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J)
    (h : ℤ × ℤ) (k : ℤ) :
    ‖g.sample z α q hq (h,k)‖ ≤ p.coefCap J *
    (p.N * ‖(𝓕 p.χ) ((k:ℝ)*p.N/(p.c*q.e*(q.mod*q.d):ℕ))‖) := by
  let m := g.data q hq
  let : NeZero (p.c*q.e) := ⟨m.modulus.ne'⟩
  have hm : q.mod*q.d ≠ 0 := (m.row.valid m.hdiv).1.of_mul_right.ne_zero
  have hcap := p.coefCap_nn J
  have hn := p.hn
  unfold sample
  dsimp only
  split
  · rw [norm_mul,norm_mul]
    refine mul_le_mul
      ((mul_le_of_le_one_right (norm_nonneg _) (face_unit _ _ _ _ _ _ _ _)).trans (hpair _ _))
      ?_ (norm_nonneg _) hcap
    exact poisson_norm hm _ _ _ _ hn p.χ k
  · rw [norm_zero]
    positivity

end Grid
#print axioms polar_norm
#print axioms class_norm
#print axioms poisson_norm
#print axioms Grid.sample_cap
end PrimeGap37.PreS
end


/-! Bilinear §4, same ceMd and same integer K₀ at every row. -/
open Finset
open scoped Classical SchwartzMap FourierTransform
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G : ℕ} {o : Outer.Label} {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o} {r s₁ s₂ w w' E₁ E₂ d : ℕ}

theorem AtRow.upper_period (u : AtRow a χ r s₁ s₂ w w' E₁ d)
    (hdiv : E₂ ∣ lzero r s₁ s₂ w w') :
    ((groupM r s₁ s₂ w w' E₂ * d:ℕ):ℝ) * p.c^2 *
      (p.a * Nat.gcd w w' * ((E₁*E₂:ℕ):ℝ)) ≤ 64 * p.L := by
  have hu := (u.pair.period_bounds u.sizes hdiv).2
  have hp := p.ha
  have hd := u.upper
  push_cast at hd ⊢
  refine le_trans (b:=(groupM r s₁ s₂ w w' E₂:ℝ) *
    (((E₁:ℝ)*d)*(p.c:ℝ)^2*p.a*Nat.gcd w w'*E₂)) (le_of_eq (by ring)) ?_
  refine le_trans (b:=(groupM r s₁ s₂ w w' E₂:ℝ) *
    ((2*p.D)*(p.c:ℝ)^2*p.a*Nat.gcd w w'*E₂)) ?_ ?_
  · gcongr
  exact (le_of_eq (by ring : (groupM r s₁ s₂ w w' E₂:ℝ) *
    ((2*p.D)*(p.c:ℝ)^2*p.a*Nat.gcd w w'*E₂) =
    2*((groupM r s₁ s₂ w w' E₂:ℝ)*(p.D*(p.c:ℝ)^2*p.a*Nat.gcd w w'*E₂)))).trans
    ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

def Scales.radius (p : Scales drift) := p.x^drift/64

theorem Scales.radius_pos (p : Scales drift) : 0 < p.radius := by
  have hx := p.xone
  unfold Scales.radius
  positivity

def Code.ratio (q : Code) (p : Scales drift) := ((p.c*q.e*(q.mod*q.d):ℕ):ℝ)/p.N

namespace Grid
variable {i j : ℕ} {ℓ : ℤ} (g : Grid a χ i j ℓ) (q : Code) (hq : q ∈ g.points)

include hq in
theorem ratio_bounds : 0 < q.ratio p ∧ q.ratio p ≤ 64*p.x := by
  let m := g.data q hq
  have hm : 0 < q.mod*q.d := Nat.pos_of_ne_zero (m.row.valid m.hdiv).1.of_mul_right.ne_zero
  have ht : 0 < p.c*q.e := m.modulus
  have hn : 1 ≤ p.N := by
    rw [g.dy.hN]
    exact Real.one_le_rpow p.xone (by linarith only [g.dy.hinput.gl])
  have hu := m.row.upper_period m.hdiv
  have hh := p.ha
  have hg := m.row.pair.gone
  have he : (q.e:ℝ) ≤ (q.E₁*q.E₂:ℕ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos m.h₁ m.h₂) m.he)
  have hh' : 1 ≤ p.a * Nat.gcd q.w.1 q.w.2 := one_le_mul_of_one_le_of_one_le hh hg
  have hc : (p.c:ℝ) ≤ (p.c:ℝ)^2 := by
    simpa using pow_le_pow_right₀ p.cone (by decide : 1 ≤ 2)
  unfold Code.ratio
  refine ⟨by positivity,(div_le_self (by positivity) hn).trans ?_⟩
  refine le_trans ?_ (hu.trans (mul_le_mul_of_nonneg_left p.hL (by norm_num)))
  rw [Nat.cast_mul,Nat.cast_mul p.c q.e,mul_comm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact mul_le_mul hc (he.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hh'))
    (Nat.cast_nonneg _) (sq_nonneg _)

include hq in
theorem tail_cut (k : ℤ) (hk : k ∉ Icc (-(limitK p q:ℤ)) (limitK p q:ℤ)) :
    p.radius*q.ratio p < |(k:ℝ)| := by
  let m := g.data q hq
  have hm := m.row.upper_period m.hdiv
  have h₁ := m.h₁
  have h₂ := m.h₂
  have hg := m.row.pair.gone
  have ha := p.ha
  have hc := p.hc
  have hn := p.hn
  have hx := p.xone
  have hl : limitK p q < k.natAbs := by
    rw [mem_Icc] at hk
    omega
  rw [limitK,Scales.cutK,Nat.floor_lt (by have := p.Lpos; positivity)] at hl
  have hab : (k.natAbs:ℝ) = |(k:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [hab] at hl
  refine lt_of_le_of_lt ?_ hl
  unfold Scales.radius Code.ratio
  rw [Nat.cast_mul,Nat.cast_mul p.c q.e]
  rw [Nat.cast_mul q.E₁ q.E₂] at hm
  have he : 0 < q.e := Nat.pos_of_dvd_of_pos m.he (Nat.mul_pos h₁ h₂)
  field_simp
  convert hm using 1
  all_goals ring

end Grid
#print axioms AtRow.upper_period
#print axioms Scales.radius_pos
#print axioms Grid.ratio_bounds
#print axioms Grid.tail_cut
end PrimeGap37.PreS
end


/-! Bilinear §4, outer §7. Second Poisson tail on the exact determinant
support and with variable row d. -/
open Finset
open scoped Classical SchwartzMap FourierTransform
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

theorem second_nn (ψ : 𝓢(ℝ,ℂ)) (J : ℕ) : 0 ≤ tailConstant ψ J :=
  mul_nonneg (apply_nonneg _ _) (tsum_nonneg fun _ => by positivity)

namespace Grid
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} [NeZero o.1] {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (z : Member → ℂ) (α : ℕ) (q : Code) (hq : q ∈ g.points)

theorem tail_point {J : ℝ}
    (hpair : ∀ h h' : ℤ,
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J)
    (h : ℤ × ℤ) (n : ℕ) :
    ‖∑' k : ℤ, if k ∉ Icc (-(limitK p q:ℤ)) (limitK p q:ℤ)
      then g.sample z α q hq (h,k) else 0‖ ≤
      (p.coefCap J*p.N) * (tailConstant p.χ n*(q.ratio p)^2/p.radius^n) := by
  let f := fun k : ℤ => if k ∉ Icc (-(limitK p q:ℤ)) (limitK p q:ℤ)
      then g.sample z α q hq (h,k) else 0
  have hcap := p.coefCap_nn J
  have hn := p.hn
  obtain ⟨hs, hp⟩ := tail_price p.χ n (g.ratio_bounds q hq).1 p.radius_pos
  have hu (k : ℤ) : ‖f k‖ ≤ (p.coefCap J*p.N)*truncError p.χ (q.ratio p) p.radius k := by
    unfold f
    split
    next hk =>
      rw [truncError,ite_eq_left (g.tail_cut q hq k hk),Code.ratio,div_div_eq_mul_div,mul_assoc]
      exact g.sample_cap z α q hq hpair h k
    · rw [norm_zero,truncError]
      split <;> positivity
  have hs' := Summable.of_norm_bounded (hs.mul_left _) hu
  refine (hs'.hasSum.norm_le_of_bounded (hs.hasSum.mul_left _) hu).trans ?_
  refine mul_le_mul_of_nonneg_left (hp.trans_eq ?_) (by positivity)
  unfold tailCap tailConstant
  ring

theorem tail_cap {J : ℝ}
    (hpair : ∀ h h' : ℤ,
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J)
    (n : ℕ) :
    ‖g.tail z α q hq‖ ≤ (2*(p.H₀:ℝ))^2 *
      ((p.coefCap J*p.N) * (tailConstant p.χ n*(q.ratio p)^2/p.radius^n)) := by
  have hcap := p.coefCap_nn J
  have ht := second_nn p.χ n
  have hn := p.hn
  have hr := p.radius_pos
  rw [tail,norm_mul,g.mu_norm q hq,one_mul,←sum_filter]
  refine (norm_sum_le_of_le _ (fun h _ => g.tail_point z α q hq hpair h n)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [card_product,Nat.cast_mul,←sq]
  exact pow_le_pow_left₀ (by positivity) g.freq_count _

end Grid
#print axioms second_nn
#print axioms Grid.tail_point
#print axioms Grid.tail_cap
end PrimeGap37.PreS
end


/-! Bilinear §4. Uniform large seminorm order independent of all labels. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

theorem tail_order : ∃ n : ℕ, 5 ≤ drift*n := by
  obtain ⟨n,h⟩ := exists_nat_gt (5/drift)
  exact ⟨n,((div_lt_iff₀ drift_pos).mp h).le.trans_eq (mul_comm _ _)⟩

def decayCap (χ : 𝓢(ℝ,ℂ)) (n : ℕ) :=
  (2:ℝ)^2*64^2*tailConstant χ n*64^n

theorem decayCap_nn (χ : 𝓢(ℝ,ℂ)) (n : ℕ) : 0 ≤ decayCap χ n := by
  have h := second_nn χ n
  unfold decayCap
  positivity

theorem decay_power {x Z H Λ P N : ℝ} {n : ℕ} (hz : 0 ≤ Z) (hx : 1 ≤ x)
    (hh : 0 ≤ H) (hh' : H ≤ x) (hl : 0 ≤ Λ) (hl' : Λ ≤ 64*x)
    (hp : 0 ≤ P) (hn : 0 ≤ N) (hj : 5 ≤ drift*n) :
    (2*H)^2*((P*N)*(Z*Λ^2/(x^drift/64)^n)) ≤
      x^(-1:ℝ)*(P*((2:ℝ)^2*64^2*Z*64^n)*N) := by
  have hxp := zero_lt_one.trans_le hx
  have hm : x^5 ≤ (x^drift)^n := by
    rw [← Real.rpow_mul_natCast hxp.le, ← Real.rpow_natCast x 5]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num only [Nat.cast_ofNat]
    exact hj
  rw [div_pow,div_div_eq_mul_div,Real.rpow_neg_one]
  refine le_trans (b:=(2*x)^2*((P*N)*(Z*(64*x)^2*64^n/x^5))) ?_ ?_
  · gcongr
  · exact le_of_eq (by field_simp)

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} [NeZero o.1] {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (z : Member → ℂ) (α : ℕ) (q : Code) (hq : q ∈ g.points)

omit [NeZero o.1] in
theorem Dyadic.h_upper (dy : Dyadic p) : (p.H₀:ℝ) ≤ p.x := by
  have hx := p.xone
  have hh := p.hh
  have hm : p.x^(-0.000002+11*drift) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num [drift])
  exact p.hH₀.trans ((div_le_self (by positivity) p.cone).trans (dy.diag_power.trans
    ((mul_le_of_le_one_left p.hv.le hm).trans dy.short_upper.1)))

theorem Grid.tail_rate {J : ℝ}
    (hpair : ∀ h h' : ℤ,
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J)
    {n : ℕ} (hn : 5 ≤ drift*n) :
    ‖g.tail z α q hq‖ ≤ p.x^(-1:ℝ) * (p.coefCap J*decayCap p.χ n*p.N) := by
  obtain ⟨hl,hl'⟩ := g.ratio_bounds q hq
  exact (g.tail_cap z α q hq hpair n).trans (decay_power (second_nn p.χ n)
    p.xone (Nat.cast_nonneg _) g.dy.h_upper hl.le hl' (p.coefCap_nn J) p.hn.le hn)

#print axioms tail_order
#print axioms decayCap_nn
#print axioms decay_power
#print axioms Dyadic.h_upper
#print axioms Grid.tail_rate
end PrimeGap37.PreS
end
