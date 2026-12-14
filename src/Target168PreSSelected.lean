import Target168PreSFixed

/-! Rearrange the actual retained three-frequency contribution into
the packet valued at the original unit comparison (α,i,j). The
determinant mask is kept jointly with the row throughout. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

namespace Grid
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} [NeZero o.1] {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (z : Member → ℂ) (α : ℕ) (L : PacketIndex) (w : ℕ × ℕ)
    (k : Key) (r b : ℕ)

def sample (q : Code) (hq : q ∈ g.points) (t : Triple) :=
  let h := matched a g.choice g.hi hq
  letI : NeZero (p.c*q.e) := ⟨h.modulus.ne'⟩
  let u := h.row
  let B := detPair dual V u.t u.t' t.1.1 t.1.2
  let T := joined dual V q.y u.t u.t'
  let A := localRoot (owner₁ u.t u.t') (owner₂ u.t u.t') α i j
  let ρ := localShift (owner₂ u.t u.t') (q.r*q.E₁) ℓ
  let b := label o i j ℓ q.L q.key q.r q.b
  let n₀ := g.origin q.L q.w q.key q.r q.b
  let M := groupM q.r q.L.1.1 q.L.1.2 q.w.1 q.w.2 q.E₂
  if B.natAbs.gcd T = q.E₁*q.E₂ then
    pairCoef χ z u.t u.t' p.Mlong p.ψ t.1.1 t.1.2 *
      face o.1 T q.y.1 b i j ℓ B *
      poissonTerm M q.d p.c q.e (q.E₁*q.E₂) n₀ A ρ B p.N p.χ t.2
  else 0

def selected (q : Code) :=
  if hq : q ∈ g.points then
    (ArithmeticFunction.moebius q.e:ℂ) *
      ∑ t ∈ retained p o q.w.1 q.w.2 q.E₁ q.E₂ q.e, g.sample z α q hq t
  else 0

set_option maxHeartbeats 1400000 in
theorem selected_class (hr : r ∈ heads (g.exteriors L w k)) [NeZero (p.c*k.2)] :
    ∑ d ∈ g.variableD L w k r b, g.selected z α (L,w,k,r,b,d) =
      (ArithmeticFunction.moebius k.2:ℂ) *
        (g.group L w k r b hr).signed z α i j (label o i j ℓ L k r b) ℓ
          (g.origin L w k r b) (retained p o w.1 w.2 k.1.1 k.1.2 k.2) := by
  rw [Group.signed,mul_sum,←sum_attach (g.variableD L w k r b)]
  refine sum_congr rfl fun d _ => ?_
  rw [selected,dite_eq_left ((g.member L w k r b).mp d.property)]
  rfl

set_option maxHeartbeats 1300000 in
theorem selected_batch (hk : k ∈ heads (g.masks L w)) :
    ∑ t ∈ g.exteriors L w k, g.selected z α (L,w,k,t) =
      (ArithmeticFunction.moebius k.2:ℂ) * (g.batch L w k hk).raw z α i j ℓ := by
  let u := g.batch L w k hk
  let : NeZero (p.c*k.2) := ⟨(Nat.mul_pos p.hc u.witness.2).ne'⟩
  rw [sum_heads,Batch.raw,Batch.signed,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  erw [sum_slices _ (range (p.c*k.2)) (g.class_range L w k t.val),mul_sum]
  exact sum_congr rfl fun b _ => g.selected_class z α L w k t.val b t.property

theorem selected_line :
    ∑ t ∈ g.columns L, g.selected z α (L,t) = (g.line L).signed z α i j ℓ := by
  rw [sum_heads,RealLine.signed]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_heads]
  exact sum_congr rfl fun k _ => g.selected_batch z α L w.val k.val k.property

theorem selected_packet :
    ∑ q ∈ g.points, g.selected z α q = g.packet.value z α i j := by
  have hp (q : Code) (hq : q ∈ g.points) : q.1 ∈ a.packet ℓ :=
    (matched a g.choice g.hi hq).packet
  rw [sum_slices _ _ hp,RealPacket.value,←sum_attach (a.packet ℓ)]
  exact sum_congr rfl fun L _ => g.selected_line z α L.val

end Grid
#print axioms Grid.selected_class
#print axioms Grid.selected_batch
#print axioms Grid.selected_line
#print axioms Grid.selected_packet
end PrimeGap37.PreS
end
