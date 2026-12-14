import Target168PreSSelected

/-! Apply the common Poisson origin to an actual encoded row.
Restore the physical frequency pair before splitting either axis. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

namespace Grid
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (z : Member → ℂ) (α : ℕ) (q : Code) (hq : q ∈ g.points)

def data := matched a g.choice g.hi hq

include hq in
theorem delta_ok :
    q.y.1 / g.pick q.y.1 = q.r ∧ g.pick q.y.1 / q.E₁ = q.d := by
  have hδ := (g.data q hq).δ
  have hp := (row_nonzero a.held (g.data q hq).row.left).2.1
  have hd : 0 < q.E₁*q.d := Nat.pos_of_mul_pos_left hp
  rw [hδ,Nat.mul_div_cancel_left _ (g.data q hq).h₁]
  exact ⟨Nat.mul_div_cancel _ hd,rfl⟩

theorem m_ok :
    joined dual V q.y (g.data q hq).row.t (g.data q hq).row.t' / g.pick q.y.1 / q.E₂ =
      groupM q.r q.L.1.1 q.L.1.2 q.w.1 q.w.2 q.E₂ := by
  let u := (g.data q hq).row
  have hp := (row_nonzero a.held u.left).2.1
  have hd : 0 < g.pick q.y.1 := Nat.pos_of_dvd_of_pos (g.choice.facts u.left).1 hp
  have hv : g.pick q.y.1 ∣ q.y.1 := (g.choice.facts u.left).1
  rw [(row_factor hd hv dual V u.t u.t').2,(g.delta_ok q hq).1,u.first,u.second]
  rfl

variable [NeZero o.1]

def shortPoint (h : ℤ × ℤ) :=
  let u := (g.data q hq).row
  if (detPair dual V u.t u.t' h.1 h.2).natAbs.gcd (joined dual V q.y u.t u.t') = q.E₁*q.E₂ then
    pairCoef χ z u.t u.t' p.Mlong p.ψ h.1 h.2 *
      atom dual V o q.y u.t u.t' (g.pick q.y.1) q.E₁ q.E₂ q.e q.L.2 p.N g.C g.φ α i j ℓ h.1 h.2
  else 0

theorem uncode :
    rawPoint χ dual V o g.pick z p.A p.Mlong p.N g.C p.ψ g.φ α i j ℓ
      (recover S χ dual V o g.pick i j ℓ q) =
    (ArithmeticFunction.moebius q.e:ℂ) *
      ∑ h ∈ frequencies p.A o ×ˢ frequencies p.A o, g.shortPoint z α q hq h := by
  rw [(g.data q hq).raw,sum_product]
  rfl

set_option maxHeartbeats 1700000 in
theorem sample_hasSum (h : ℤ × ℤ) :
    HasSum (fun k : ℤ => g.sample z α q hq (h,k)) (g.shortPoint z α q hq h) := by
  let u := (g.data q hq).row
  let B := detPair dual V u.t u.t' h.1 h.2
  let : NeZero (p.c*q.e) := ⟨(g.data q hq).modulus.ne'⟩
  have hd := (g.member q.L q.w q.key q.r q.b (d:=q.d)).mpr hq
  have hr : q.r ∈ heads (g.exteriors q.L q.w q.key) :=
    in_heads.mpr ⟨(q.b,q.d),in_fibre.mp hd⟩
  have hs := g.actual_origin q.L q.w q.key q.r q.b hr hd α B
  let v := pairCoef χ z u.t u.t' p.Mlong p.ψ h.1 h.2
  let w := face o.1 (joined dual V q.y u.t u.t') q.y.1
    (label o i j ℓ q.L q.key q.r q.b) i j ℓ B
  have hh := hs.mul_left (v*w)
  by_cases hz : B.natAbs.gcd (joined dual V q.y u.t u.t') = q.E₁*q.E₂
  · unfold shortPoint
    dsimp only
    rw [ite_eq_left hz, atom]
    rw [g.m_ok q hq,(g.delta_ok q hq).1,(g.delta_ok q hq).2,(g.data q hq).fixed,← mul_assoc]
    conv at hh => arg 2; rw [a.c]
    refine hh.congr_fun ?_
    intro k
    rw [sample]
    dsimp only
    exact ite_eq_left hz
  · unfold shortPoint
    dsimp only
    rw [ite_eq_right hz]
    refine hasSum_zero.congr_fun ?_
    intro k
    rw [sample]
    dsimp only
    exact ite_eq_right hz

end Grid
#print axioms Grid.delta_ok
#print axioms Grid.m_ok
#print axioms Grid.uncode
#print axioms Grid.sample_hasSum
end PrimeGap37.PreS
end
