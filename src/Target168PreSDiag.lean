import Target168PreSAxis

/-! Bilinear §5. The complete first axis on each encoded row. Use
the real physical short slot and the exact 2 H₀ / 𝔟 frequency count.
The common short profile has modulus at most one. -/
open Finset
open scoped Classical SchwartzMap FourierTransform
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

namespace Grid
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (z : Member → ℂ) (α : ℕ) (q : Code) (hq : q ∈ g.points)

include hq in
theorem mu_norm : ‖(ArithmeticFunction.moebius q.e:ℂ)‖ = 1 := by
  let u := g.data q hq
  have hs := (u.row.valid u.hdiv).1.of_mul_left
  rw [mask_sign (hs.squarefree_of_dvd u.he),norm_pow,norm_neg,norm_one,one_pow]

def diagonal (p : Scales drift) (o : Outer.Label) (q : Code) :=
  (frequencies p.A o ×ˢ frequencies p.A o).filter fun h => ¬ nonzeroB q h

include hq in
theorem diag_count :
    ((diagonal p o q).card:ℝ) ≤ 2*((p.H₀:ℝ)/detB q.w.1 q.w.2) := by
  let u := g.data q hq
  rcases (diagonal p o q).eq_empty_or_nonempty with he|⟨h,hh⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  have ht := g.h.bound g.dy a (mem_product.mp (mem_filter.mp hh).1).1
  have hp : (0:ℝ) < p.H₀ := by exact_mod_cast lt_of_lt_of_le (abs_pos.mpr ht.1) ht.2
  refine det_zero_count u.row.pair.wpos hp _ fun t ht => ?_
  obtain ⟨hm,hz⟩ := mem_filter.mp ht
  obtain ⟨hn,hd⟩ := g.h.bound g.dy a (mem_product.mp hm).1
  exact ⟨hn,by exact_mod_cast hd,of_not_not hz⟩

variable [NeZero o.1]

theorem short_bound (hφ : ∀ t, |g.φ t| ≤ 1) (hC : 0 ≤ g.C) (ho : o ∈ panels S dual V)
    {J : ℝ} (hpair : ∀ h h' : ℤ,
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J)
    (h : ℤ × ℤ) :
    ‖g.shortPoint z α q hq h‖ ≤ p.coefCap J * ((g.C+3)*p.N/p.c) := by
  have hn := p.hn
  have hc := p.hc
  have hcap := p.coefCap_nn J
  have hu := a.c_le g.dy ho
  have hc' : 0 < o.1 := a.c ▸ hc
  have hu' : (o.1:ℝ) ≤ 2*p.N := a.c ▸ hu
  unfold shortPoint
  dsimp only
  split
  · rw [norm_mul,atom,norm_mul]
    refine mul_le_mul (hpair h.1 h.2) ?_ (by positivity) hcap
    refine (mul_le_of_le_one_left (norm_nonneg _) (face_unit _ _ _ _ _ _ _ _)).trans ?_
    rw [a.c]
    exact line_bound _ _ _ _ _ _ _ _ _ hφ hC hn hc' hu'
  · rw [norm_zero]
    positivity

theorem det_bound (hφ : ∀ t, |g.φ t| ≤ 1) (hC : 0 ≤ g.C) (ho : o ∈ panels S dual V)
    {J : ℝ} (hpair : ∀ h h' : ℤ,
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J) :
    ‖g.detAxis z α q hq‖ ≤
      2*((p.H₀:ℝ)/detB q.w.1 q.w.2) * (p.coefCap J * ((g.C+3)*p.N/p.c)) := by
  have hn := p.hn
  have hc := p.hc
  have hcap := p.coefCap_nn J
  have hs : g.detAxis z α q hq = (ArithmeticFunction.moebius q.e:ℂ) *
      ∑ h ∈ diagonal p o q, g.shortPoint z α q hq h := by
    rw [detAxis,diagonal,sum_filter]
    simp only [ite_not]
  rw [hs,norm_mul,g.mu_norm q hq,one_mul]
  refine (norm_sum_le_of_le _ (fun h _ => g.short_bound z α q hq hφ hC ho hpair h)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (g.diag_count q hq) (by positivity)

end Grid
#print axioms Grid.mu_norm
#print axioms Grid.diag_count
#print axioms Grid.short_bound
#print axioms Grid.det_bound
end PrimeGap37.PreS
end
