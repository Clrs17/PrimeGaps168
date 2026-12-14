import Target168PreSPoisson

/-! Split the actual right square into four disjoint contributions.
For B=0 keep the entire original short point, including the k=0 term.
For B≠0 isolate k=0, the retained kBox and the complementary tail. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

namespace Grid
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} [NeZero o.1] {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (z : Member → ℂ) (α : ℕ) (q : Code) (hq : q ∈ g.points)

def nonzeroB (q : Code) (h : ℤ × ℤ) :=
  det (detB q.w.1 q.w.2) (detA q.w.1 q.w.2) (h,0) ≠ 0

def limitK (p : Scales drift) (q : Code) := p.cutK q.w.1 q.w.2 q.E₁ q.E₂ q.e

def detAxis := (ArithmeticFunction.moebius q.e:ℂ) *
  ∑ h ∈ frequencies p.A o ×ˢ frequencies p.A o,
    if nonzeroB q h then 0 else g.shortPoint z α q hq h

def kAxis := (ArithmeticFunction.moebius q.e:ℂ) *
  ∑ h ∈ frequencies p.A o ×ˢ frequencies p.A o,
    if nonzeroB q h then g.sample z α q hq (h,0) else 0

def tail := (ArithmeticFunction.moebius q.e:ℂ) *
  ∑ h ∈ frequencies p.A o ×ˢ frequencies p.A o,
    if nonzeroB q h then
      ∑' k : ℤ, if k ∉ Icc (-(limitK p q:ℤ)) (limitK p q:ℤ)
        then g.sample z α q hq (h,k) else 0
    else 0

include hq in
theorem selected_eq :
    g.selected z α q = (ArithmeticFunction.moebius q.e:ℂ) *
      ∑ h ∈ frequencies p.A o ×ˢ frequencies p.A o,
        if nonzeroB q h then ∑ k ∈ kBox (limitK p q), g.sample z α q hq (h,k) else 0 := by
  rw [selected,dite_eq_left hq,retained,sum_filter,sum_product]
  refine congrArg (fun u : ℂ => (ArithmeticFunction.moebius q.e:ℂ) * u) ?_
  refine sum_congr rfl fun h _ => ?_
  by_cases he : nonzeroB q h
  · rw [ite_eq_left he]
    exact sum_congr rfl fun k _ => ite_eq_left he
  · rw [ite_eq_right he]
    exact sum_eq_zero fun k _ => ite_eq_right he

set_option maxHeartbeats 1800000 in
theorem four_parts :
    rawPoint χ dual V o g.pick z p.A p.Mlong p.N g.C p.ψ g.φ α i j ℓ
      (recover S χ dual V o g.pick i j ℓ q) =
      g.selected z α q + g.detAxis z α q hq + g.kAxis z α q hq + g.tail z α q hq := by
  rw [g.uncode z α q hq,g.selected_eq z α q hq,detAxis,kAxis,tail]
  simp only [← mul_add,← sum_add_distrib]
  refine congrArg (fun u : ℂ => (ArithmeticFunction.moebius q.e:ℂ) * u) ?_
  refine sum_congr rfl fun h _ => ?_
  by_cases he : nonzeroB q h
  · simp only [ite_eq_left he,add_zero]
    let F := Icc (-(limitK p q:ℤ)) (limitK p q:ℤ)
    have hz : (0:ℤ) ∈ F := mem_Icc.mpr ⟨by simp,by simp⟩
    have hs := g.sample_hasSum z α q hq h
    rw [← hs.tsum_eq,ExtG.tsum_split hs.summable F,←sum_erase_add _ _ hz]
    rfl
  · simp only [ite_eq_right he,zero_add,add_zero]

def detTotal := ∑ q ∈ g.points.attach, g.detAxis z α q.val q.property
def kTotal := ∑ q ∈ g.points.attach, g.kAxis z α q.val q.property
def tailTotal := ∑ q ∈ g.points.attach, g.tail z α q.val q.property

theorem right_four (hα : α.Coprime G) (hj : j.Coprime G) :
    (rightEnergy S χ dual V o z p.A p.Mlong p.N g.C p.ψ g.φ α i j ℓ:ℂ) =
      g.packet.value z α i j + g.detTotal z α + g.kTotal z α + g.tailTotal z α := by
  rw [coded_energy a.held hα g.hi hj g.pick (fun m hm => (g.choice.valid m hm).1),
    ←g.selected_packet z α,detTotal,kTotal,tailTotal]
  erw [←sum_attach g.points,←sum_attach g.points]
  simp only [←sum_add_distrib]
  exact sum_congr rfl fun t _ => g.four_parts z α t.val t.property

end Grid
#print axioms Grid.selected_eq
#print axioms Grid.four_parts
#print axioms Grid.right_four
end PrimeGap37.PreS
end
