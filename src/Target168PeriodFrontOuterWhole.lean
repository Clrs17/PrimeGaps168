import Target168PeriodFrontOuterChoice

/-! research/dhl37/target168_periodfront_outer.md §19. The actual retained pieces,
uniform choice of the inner divisor, and full legs before and after
allowing the inner row to vary. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront.Outer

variable {S : Finset Member} {G x W : ℕ} {V D : Member → ℕ}
  {χ : Palette G} {o y y' : Label} {t t' : Entry} {dual : Bool}

theorem common_inner {γ : ℝ} {D₀ : ℝ}
    (he : ∀ p ∈ S, retain x W γ dual p (V p) (D p))
    (hd : ∀ p ∈ S, D₀≤(D p:ℝ) ∧ (D p:ℝ)≤2*D₀) :
    ∃ inner : ℕ → ℕ, ∀ p ∈ S, inner p.2∣p.2 ∧
      D₀≤(inner p.2:ℝ) ∧ (inner p.2:ℝ)≤2*D₀ ∧
      ∃ p' ∈ S, p'.2=p.2 ∧ D p'=inner p.2 := by
  have hex (r : ℕ) : ∃ d : ℕ, r ∈ S.image Prod.snd →
      d∣r ∧ D₀≤(d:ℝ) ∧ (d:ℝ)≤2*D₀ ∧ ∃ p ∈ S, p.2=r ∧ D p=d := by
    by_cases h : r ∈ S.image Prod.snd
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hz,_⟩ := he p hp
      exact ⟨D p,fun _ => ⟨hz,(hd p hp).1,(hd p hp).2,p,hp,rfl,rfl⟩⟩
    exact ⟨1,fun h' => False.elim (h h')⟩
  choose inner hi using hex
  exact ⟨inner,fun p hp => hi p.2 (mem_image_of_mem Prod.snd hp)⟩

theorem row_facts (ht : t ∈ cells S χ dual V o y) :
    t ∈ entries S ∧ colour χ t ≠ 0 ∧ cross t=o.1 ∧ t.1.2=y.1 ∧ t.2.2=y.1 := by
  obtain ⟨he,ho,hχ,hy⟩ := mem_cells.mp ht
  exact ⟨he,hχ,congrArg Prod.fst ho,congrArg Prod.fst hy,
    (mem_entries.mp he).2.2.symm.trans (congrArg Prod.fst hy)⟩

theorem row_legs (h : Held V S G) (ht : t ∈ cells S χ dual V o y) :
    t.1.1 = o.1*(y.2.1*v₁ dual V t) ∧ t.2.1 = o.1*(y.2.2*v₂ dual V t) := by
  obtain ⟨he,ho,_,hy⟩ := mem_cells.mp ht
  have hr := h.restore dual he
  rw [ho,hy] at hr
  exact ⟨congrArg (fun p : Entry => p.1.1) hr,congrArg (fun p : Entry => p.2.1) hr⟩

theorem same_column (h : Held V S G) (ht : t ∈ cells S χ dual V o y)
    (ht' : t' ∈ cells S χ dual V o y') (he : y.2=y'.2)
    (hw : column dual V t = column dual V t') :
    t.1.1=t'.1.1 ∧ t.2.1=t'.2.1 := by
  obtain ⟨hg,hχ,_⟩ := row_facts ht
  obtain ⟨hg',hχ',_⟩ := row_facts ht'
  unfold column at hw
  have hv : v₁ dual V t = v₁ dual V t' :=
    Nat.dvd_antisymm
      ((h.separate dual hg hg' hχ hχ').dvd_of_dvd_mul_right (hw ▸ dvd_mul_right _ _))
      ((h.separate dual hg' hg hχ' hχ).dvd_of_dvd_mul_right (hw.symm ▸ dvd_mul_right _ _))
  have hu := Nat.eq_of_mul_eq_mul_left (h.vpos dual hg').1
    (show v₁ dual V t' * v₂ dual V t = v₁ dual V t' * v₂ dual V t' by rwa [hv] at hw)
  rw [(row_legs h ht).1,(row_legs h ht).2,he,hv,hu,
    (row_legs h ht').1,(row_legs h ht').2]
  exact ⟨rfl,rfl⟩

def period (t : Entry) := t.1.2 * Nat.lcm t.1.1 t.2.1

theorem period_product (t : Entry) :
    cross t * period t = t.1.2*t.1.1*t.2.1 := by
  rw [cross,period,mul_left_comm,Nat.gcd_mul_lcm,mul_assoc]

theorem row_period (h : Held V S G) (ht : t ∈ cells S χ dual V o y) :
    period t = (o.1*(y.1*y.2.1*y.2.2))*column dual V t := by
  obtain ⟨he,_,hc,hr,_⟩ := row_facts ht
  have hp : 0<cross t := Nat.gcd_pos_of_pos_left _ (h.positive he).1
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [period_product,hc,hr,(row_legs h ht).1,(row_legs h ht).2,column]
  ring

theorem period_scale {R Q : ℝ} (hR : 0<R) (hQ : 0<Q)
    (ht : t ∈ entries S)
    (hr : ∀ p ∈ S, R≤(p.2:ℝ) ∧ (p.2:ℝ)≤2*R)
    (hq : ∀ p ∈ S, Q≤(p.1:ℝ) ∧ (p.1:ℝ)≤2*Q) :
    R*Q^2 ≤ (cross t:ℝ)*period t ∧ (cross t:ℝ)*period t ≤ 8*R*Q^2 := by
  obtain ⟨h₁,h₂,_⟩ := mem_entries.mp ht
  rw [← Nat.cast_mul,period_product,Nat.cast_mul,Nat.cast_mul]
  constructor
  · rw [sq,←mul_assoc]
    exact mul_le_mul (mul_le_mul (hr _ h₁).1 (hq _ h₁).1 hQ.le (by positivity))
      (hq _ h₂).1 hQ.le (by positivity)
  · refine (mul_le_mul (mul_le_mul (hr _ h₁).2 (hq _ h₁).2
      (by positivity) (by positivity)) (hq _ h₂).2 (by positivity) (by positivity)).trans_eq ?_
    ring

#print axioms common_inner
#print axioms row_facts
#print axioms row_legs
#print axioms same_column
#print axioms period_product
#print axioms row_period
#print axioms period_scale
end PrimeGap37.PeriodFront.Outer
