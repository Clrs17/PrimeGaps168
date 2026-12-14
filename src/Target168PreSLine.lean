import Target168PreSLong

/-! Bilinear §§5–7. Reconnect the signed, unnormalized finite sum
of real rows to the uniform packet estimate. Every row still uses
the original Z phases and the same coherent triple of units. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Bilinear

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o : Outer.Label} {a : Assigned p S V G dual o} {χ : Palette G}
    {s₁ s₂ w w' E₁ E₂ e : ℕ}

theorem Batch.witness (b : Batch a χ s₁ s₂ w w' E₁ E₂ e) :
    Pair p s₁ s₂ w w' ∧ 0 < e := by
  obtain ⟨r,hr⟩ := b.active
  let g := b.group r hr 0
  exact ⟨g.base.pair,Nat.pos_of_dvd_of_pos g.he (Nat.mul_pos g.h₁ g.h₂)⟩

def Batch.raw [NeZero o.1] (b : Batch a χ s₁ s₂ w w' E₁ E₂ e)
    (z : Member → ℂ) (α i j : ℕ) (ℓ : ℤ) :=
  letI : NeZero (p.c*e) := ⟨(Nat.mul_pos p.hc b.witness.2).ne'⟩
  b.signed z α i j ℓ

structure RealLine (a : Assigned p S V G dual o) (χ : Palette G) (s₁ s₂ : ℕ) where
  pairs : Finset (ℕ × ℕ)
  keys : ∀ _ : {w // w ∈ pairs}, Finset Key
  live : ∀ w, (keys w).Nonempty
  batch : ∀ (w : {w // w ∈ pairs}) (k : {k // k ∈ keys w}),
    Batch a χ s₁ s₂ w.val.1 w.val.2 k.val.1.1 k.val.1.2 k.val.2

def RealLine.signed [NeZero o.1] (l : RealLine a χ s₁ s₂) (z : Member → ℂ)
    (α i j : ℕ) (ℓ : ℤ) :=
  ∑ w ∈ l.pairs.attach, ∑ k ∈ (l.keys w).attach,
    (ArithmeticFunction.moebius k.val.2:ℂ) * (l.batch w k).raw z α i j ℓ

theorem real_line :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Scales drift), Dyadic p → 8 ≤ p.C₁ →
      64*p.C₁ < p.x^(0.000002-13*drift) → (K*p.x^drift)^2 ≤ p.B → 1 ≤ p.Vweight →
      ∀ {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool}
        {o : Outer.Label} [NeZero o.1] {a : Assigned p S V G dual o} {χ : Palette G}
        {s₁ s₂ α i j : ℕ} (l : RealLine a χ s₁ s₂) (z : Member → ℂ),
        (∀ t ∈ S, ‖z t‖ = 1) → α.Coprime G → i.Coprime G → j.Coprime G →
        ∀ ℓ : ℤ, ∃ q : Line p s₁ s₂, l.signed z α i j ℓ = (p.restore:ℂ)^2*q.value := by
  obtain ⟨K,hK,h⟩ := real_block
  refine ⟨K,hK,?_⟩
  intro p dy hC hX hb hv S V G dual o _ a χ s₁ s₂ α i j l z hz hα hi hj ℓ
  have hex (w : {w // w ∈ l.pairs}) (k : {k // k ∈ l.keys w}) :
      ∃ q : Block p s₁ s₂ w.val.1 w.val.2 k.val.1.1 k.val.1.2 k.val.2,
        (l.batch w k).raw z α i j ℓ = (p.restore:ℂ)^2*q.value := by
    let : NeZero (p.c*k.val.2) := ⟨(Nat.mul_pos p.hc (l.batch w k).witness.2).ne'⟩
    exact h p dy hC hX hb hv (l.batch w k) z hz hα hi hj ℓ
  choose q hq using hex
  have hp (w : {w // w ∈ l.pairs}) : Pair p s₁ s₂ w.val.1 w.val.2 := by
    obtain ⟨k,hk⟩ := l.live w
    exact (l.batch w ⟨k,hk⟩).witness.1
  let L : Line p s₁ s₂ := ⟨l.pairs,fun w => ⟨hp w,l.keys w,q w⟩⟩
  refine ⟨L,?_⟩
  unfold RealLine.signed Line.value
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  unfold Family.value
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hq w k]
  exact mul_left_comm _ _ _

structure RealPacket (ℓ : ℤ) (a : Assigned p S V G dual o) (χ : Palette G) where
  line : ∀ t : {z // z ∈ a.packet ℓ}, RealLine a χ t.val.1.1 t.val.1.2

variable {ℓ : ℤ}
def RealPacket.value [NeZero o.1] (f : RealPacket ℓ a χ) (z : Member → ℂ) (α i j : ℕ) :=
  ∑ t ∈ (a.packet ℓ).attach, (f.line t).signed z α i j ℓ

theorem real_packet :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Scales drift), Dyadic p → 8 ≤ p.C₁ →
      64*p.C₁ < p.x^(0.000002-13*drift) → (K*p.x^drift)^2 ≤ p.B → 1 ≤ p.Vweight →
      ∀ {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool}
        {o : Outer.Label} [NeZero o.1] {a : Assigned p S V G dual o} {χ : Palette G}
        {ℓ : ℤ} {α i j : ℕ} (f : RealPacket ℓ a χ) (z : Member → ℂ),
        (∀ t ∈ S, ‖z t‖ = 1) → α.Coprime G → i.Coprime G → j.Coprime G →
        ∃ n : Nonzero ℓ a, f.value z α i j = (p.restore:ℂ)^2*n.value := by
  obtain ⟨K,hK,h⟩ := real_line
  refine ⟨K,hK,?_⟩
  intro p dy hC hX hb hv S V G dual o _ a χ ℓ α i j f z hz hα hi hj
  choose q hq using fun t => h p dy hC hX hb hv (f.line t) z hz hα hi hj ℓ
  refine ⟨⟨q⟩,?_⟩
  rw [RealPacket.value,Nonzero.value,mul_sum]
  exact sum_congr rfl fun t _ => hq t

#print axioms Batch.witness
#print axioms real_line
#print axioms real_packet
end PrimeGap37.PreS
end
