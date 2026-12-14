import Target168PreSGroup

/-! Bilinear §6, actual real rows and the common triple support
inside all d₀ classes. Sum over every class in range (ce), keeping
each class's own lines, CRT origin and d support. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Bilinear PeriodFront.Window
open PeriodFront.Opening

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o : Outer.Label} {a : Assigned p S V G dual o} {χ : Palette G}
    {r₀ s₁ s₂ w w' E₁ E₂ e d d₀ : ℕ}

theorem Group.rdata (g : Group a χ r₀ s₁ s₂ w w' E₁ E₂ e d₀) :
    E₂ ∣ lzero r₀ s₁ s₂ w w' ∧
    ∃ d : ℕ, E₁ ∣ d ∧ p.R ≤ (r₀:ℝ)*d ∧ (r₀:ℝ)*d ≤ 2*p.R ∧ p.D ≤ d ∧ (d:ℝ) ≤ 2*p.D := by
  have hr := a.r _ (mem_entries.mp (row_facts g.base.left).1).1
  rw [(row_facts g.base.left).2.2.2.1] at hr
  dsimp only at hr
  rw [Nat.cast_mul r₀] at hr
  exact ⟨g.hdiv,E₁*g.anchor,dvd_mul_right _ _,hr.1,hr.2,g.base.lower,g.base.upper⟩

structure Batch (a : Assigned p S V G dual o) (χ : Palette G)
    (s₁ s₂ w w' E₁ E₂ e : ℕ) where
  rs : Finset ℕ
  active : rs.Nonempty
  group : ∀ r ∈ rs, ∀ d₀, Group a χ r s₁ s₂ w w' E₁ E₂ e d₀
  origin : ℕ → ℕ → ZMod (p.c*e)
  line : ℕ → ℕ → ℕ
  F : ℕ → ℕ → Finset Triple
  support : ∀ r ∈ rs, ∀ d₀, ∀ t ∈ F r d₀,
    freq_box (detA w w') (detB w w') p.H₀ (p.cutK w w' E₁ E₂ e) t

variable (b : Batch a χ s₁ s₂ w w' E₁ E₂ e)
def Batch.signed [NeZero o.1] [NeZero (p.c*e)]
    (z : Member → ℂ) (α i j : ℕ) (ℓ : ℤ) :=
  ∑ r ∈ b.rs.attach, ∑ d₀ ∈ range (p.c*e),
    (b.group r.val r.property d₀).signed z α i j (b.line r.val d₀) ℓ
      (b.origin r.val d₀) (b.F r.val d₀)

set_option maxHeartbeats 1200000 in
theorem real_block :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Scales drift), Dyadic p → 8 ≤ p.C₁ →
      64*p.C₁ < p.x^(0.000002-13*drift) → (K*p.x^drift)^2 ≤ p.B → 1 ≤ p.Vweight →
      ∀ {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool}
        {o : Outer.Label} [NeZero o.1] {a : Assigned p S V G dual o} {χ : Palette G}
        {s₁ s₂ w w' E₁ E₂ e α i j : ℕ} [NeZero (p.c*e)]
        (b : Batch a χ s₁ s₂ w w' E₁ E₂ e)
        (z : Member → ℂ), (∀ t ∈ S, ‖z t‖ = 1) →
        α.Coprime G → i.Coprime G → j.Coprime G →
        ∀ ℓ : ℤ, ∃ q : Block p s₁ s₂ w w' E₁ E₂ e,
          b.signed z α i j ℓ = (p.restore:ℂ)^2*q.value := by
  obtain ⟨K,hK,h⟩ := group_label
  refine ⟨K,hK,?_⟩
  intro p dy hC hX hb hv S V G dual o _ a χ s₁ s₂ w w' E₁ E₂ e α i j _
    b z hz hα hi hj ℓ
  obtain ⟨rStar,hrStar⟩ := b.active
  let g₀ := b.group rStar hrStar 0
  let A := fun r d₀ => if hr : r ∈ b.rs then (b.group r hr d₀).A α i j else 0
  let ρ := fun r d₀ => if hr : r ∈ b.rs then (b.group r hr d₀).ρ ℓ else 0
  let U := fun r d₀ => if hr : r ∈ b.rs then (b.group r hr d₀).U else ∅
  let m := fun r d₀ => if hr : r ∈ b.rs then (b.group r hr d₀).m z else 0
  let v := fun r d₀ => faceWeight o.1 (E₁*E₂) (groupM r s₁ s₂ w w' E₂)
    d₀ r E₁ (b.line r d₀) i j w w' ℓ
  let q : Block p s₁ s₂ w w' E₁ E₂ e := {
    rs := b.rs
    ds := range (p.c*e)
    n₀ := b.origin
    A := A
    ρ := ρ
    U := U
    F := b.F
    v := v
    m := m
    K₀ := p.cutK w w' E₁ E₂ e
    h₁ := g₀.h₁
    h₂ := g₀.h₂
    he := Nat.pos_of_dvd_of_pos g₀.he (Nat.mul_pos g₀.h₁ g₀.h₂)
    ediv := g₀.he
    pair := g₀.base.pair
    classes := fun _ ht => ht
    rdata := fun r hr => (b.group r hr 0).rdata
    labels := by
      intro r hr d₀ _
      simp only [A,ρ,U,m,dite_eq_left hr]
      exact h p dy hC hX hb hv (b.group r hr d₀) z hz hα hi hj ℓ
        (b.line r d₀) (b.origin r d₀) (b.F r d₀) (b.support r hr d₀)
  }
  refine ⟨q,?_⟩
  unfold Batch.signed Block.value ExtS.outerBand
  dsimp only [q]
  rw [mul_sum,← sum_attach b.rs]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d₀ _ => ?_
  simp only [A,ρ,U,m,dite_eq_left r.property]
  exact (b.group r.val r.property d₀).eq z α i j (b.line r.val d₀) ℓ
    (b.origin r.val d₀) (b.F r.val d₀)

#print axioms Group.rdata
#print axioms real_block
end PrimeGap37.PreS
end
