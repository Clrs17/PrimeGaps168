import Target168PreSDiag

/-! Bilinear §5, k=0 and B≠0 on the actual, masked support. The
variable row d remains in the denominator. No bound on |B| is
needed until the next comparison with the original lengths. -/
open Finset
open scoped Classical SchwartzMap FourierTransform
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

theorem zero_cap {M d c e E : ℕ} [NeZero (c*e)]
    (hs : Squarefree (E*(M*d))) (hc : c.Coprime (E*(M*d))) (he : e ∣ E)
    (n₀ : ZMod (c*e)) (A ρ : Points) (ha : ∀ p ∈ (M*d).primeFactors, IsUnit (A p))
    {B : ℤ} (hB : B.natAbs.gcd (E*(M*d)) = E)
    {N : ℝ} (hN : 0 < N) (ψ χ : 𝓢(ℝ,ℂ)) :
    ‖poissonTerm M d c e E n₀ A ρ B N χ 0‖ ≤
       Window.cap ψ χ * (N/(((c*e:ℕ):ℝ)*(M*d:ℕ))) := by
  have hE := Nat.coprime_of_squarefree_mul hs
  have hu := Nat.coprime_mul_iff_left.mpr
    ⟨hc.of_dvd_right (dvd_mul_left (M*d) E),hE.of_dvd_left he⟩
  obtain ⟨hb,hm,hd⟩ := (full_gcd (Nat.pos_of_ne_zero hs.of_mul_left.ne_zero) M d B).mp hB
  have h := band_k_zero_term hs.of_mul_right hE hu n₀ A ρ ha hb (hm.mul_left hd) hN.le
  rw [poissonTerm,mul_right_comm,norm_mul,h,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((SchwartzMap.norm_le_seminorm ℝ (𝓕 χ) _).trans (cap_bounds ψ χ).2.2.2.1) (by positivity)

abbrev Code.mod (q : Code) := groupM q.r q.L.1.1 q.L.1.2 q.w.1 q.w.2 q.E₂

namespace Grid
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (z : Member → ℂ) (α : ℕ) (q : Code) (hq : q ∈ g.points)

include g in
theorem freq_count : ((frequencies p.A o).card:ℝ) ≤ 2*(p.H₀:ℝ) := by
  rcases (frequencies p.A o).eq_empty_or_nonempty with he|⟨h,hh⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  have ht := g.h.bound g.dy a hh
  have hp : (0:ℝ) < p.H₀ := by exact_mod_cast lt_of_lt_of_le (abs_pos.mpr ht.1) ht.2
  have he := signed_support (j:=1) (by decide) hp (frequencies p.A o) (by
    intro n hn
    obtain ⟨h₁,h₂⟩ := g.h.bound g.dy a hn
    refine ⟨h₁,?_⟩
    rw [Nat.cast_one,one_mul]
    exact_mod_cast h₂)
  simpa only [Nat.cast_one,div_one] using he

variable [NeZero o.1]

set_option maxHeartbeats 1400000 in
theorem k_point (hα : α.Coprime G) (hj : j.Coprime G) {J : ℝ}
    (hpair : ∀ h h' : ℤ,
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J)
    (h : ℤ × ℤ) :
    ‖g.sample z α q hq (h,0)‖ ≤
    p.coefCap J * (Window.cap p.ψ p.χ * (p.N/(((p.c*q.e:ℕ):ℝ)*(q.mod*q.d:ℕ)))) := by
  let m := g.data q hq
  let u := m.row
  let : NeZero (p.c*q.e) := ⟨m.modulus.ne'⟩
  obtain ⟨hs,hc,hg⟩ := u.valid m.hdiv
  have hcap := p.coefCap_nn J
  have hC := (cap_bounds p.ψ p.χ).1
  have hn := p.hn
  unfold sample
  dsimp only
  split
  next hB =>
    have hB' : (detPair dual V u.t u.t' h.1 h.2).natAbs.gcd
        (joined dual V q.y u.t u.t') = q.E₁*q.E₂ := hB
    erw [u.period m.hdiv] at hB'
    rw [norm_mul,norm_mul]
    refine mul_le_mul
      ((mul_le_of_le_one_right (norm_nonneg _) (face_unit _ _ _ _ _ _ _ _)).trans (hpair _ _))
      ?_ (norm_nonneg _) hcap
    exact zero_cap hs hc m.he _ _ _ (pole_prime_unit hg hα g.hi hj _ _) hB' p.hn p.ψ p.χ
  · rw [norm_zero]
    positivity

theorem k_bound (hα : α.Coprime G) (hj : j.Coprime G) {J : ℝ}
    (hpair : ∀ h h' : ℤ,
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J) :
    ‖g.kAxis z α q hq‖ ≤ (2*(p.H₀:ℝ))^2 *
    (p.coefCap J * (Window.cap p.ψ p.χ * (p.N/(((p.c*q.e:ℕ):ℝ)*(q.mod*q.d:ℕ))))) := by
  have hcap := p.coefCap_nn J
  have hC := (cap_bounds p.ψ p.χ).1
  have hn := p.hn
  rw [kAxis,norm_mul,g.mu_norm q hq,one_mul,←sum_filter]
  refine (norm_sum_le_of_le _ (fun h _ => g.k_point z α q hq hα hj hpair h)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [card_product,Nat.cast_mul,←sq]
  exact pow_le_pow_left₀ (by positivity) g.freq_count _

end Grid
#print axioms zero_cap
#print axioms Grid.freq_count
#print axioms Grid.k_point
#print axioms Grid.k_bound
end PrimeGap37.PreS
end
