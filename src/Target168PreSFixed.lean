import Target168PreSGrid

/-! For every active r₀ use an actual anchor for the common shift,
and pick the CRT origin before either long frequency. Build all
the batches of the original packet, even when a class is empty. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

namespace Grid
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (L : PacketIndex) (w : ℕ × ℕ) (k : Key) (r b : ℕ)

def label (o : Outer.Label) (i j : ℕ) (ℓ : ℤ) (L : PacketIndex) (k : Key) (r b : ℕ) :=
  residue (lines o.1 (r*(k.1.1*b)) i j ℓ) L.2

def originProp (n₀ : ZMod (p.c*k.2)) :=
  ∀ hr : r ∈ heads (g.exteriors L w k), ∀ [NeZero (p.c*k.2)],
    ∀ (A : Points) (B : ℤ) (M d : ℕ), ∀ [NeZero (M*d)], Nat.ModEq (p.c*k.2) d b →
      HasSum (poissonTerm M d p.c k.2 (k.1.1*k.1.2) n₀ A ((g.group L w k r b hr).ρ ℓ)
        B p.N p.χ)
      (lineSum p.c (label o i j ℓ L k r b) M d (k.1.1*k.1.2) A
        ((g.group L w k r b hr).ρ ℓ) B k.2.primeFactors p.N g.C g.φ)

theorem fix_origin : ∃ n₀, g.originProp L w k r b n₀ := by
  by_cases hr : r ∈ heads (g.exteriors L w k)
  · let u := g.group L w k r b hr
    obtain ⟨hS,hc,_⟩ := u.base.valid u.hdiv
    have he := Nat.pos_of_dvd_of_pos u.he (Nat.mul_pos u.h₁ u.h₂)
    let : NeZero (p.c*k.2) := ⟨(Nat.mul_pos p.hc he).ne'⟩
    obtain ⟨n₀,hn⟩ := divisor_origin hS.of_mul_left (hc.of_dvd_right (dvd_mul_right _ _)) u.he
      p.hn g.hl g.hs g.he g.hf (label o i j ℓ L k r b) b (u.ρ ℓ)
    exact ⟨n₀,fun _ _ => hn⟩
  · exact ⟨0,fun h => (hr h).elim⟩

def origin := (g.fix_origin L w k r b).choose

theorem heads_nonempty {α β : Type*} {T : Finset (α × β)} (h : T.Nonempty) :
    (heads T).Nonempty := by
  obtain ⟨⟨x,y⟩,ht⟩ := h
  exact ⟨x,in_heads.mpr ⟨y,in_fibre.mpr ht⟩⟩

def batch (hk : k ∈ heads (g.masks L w)) :
    Batch a χ L.1.1 L.1.2 w.1 w.2 k.1.1 k.1.2 k.2 where
  rs := heads (g.exteriors L w k)
  active := heads_nonempty (in_heads.mp hk)
  group := fun r hr b => g.group L w k r b hr
  origin := g.origin L w k
  line := label o i j ℓ L k
  F := fun _ _ => retained p o w.1 w.2 k.1.1 k.1.2 k.2
  support := fun _ _ _ _ h => retained_box g.h g.dy a _ h

def line : RealLine a χ L.1.1 L.1.2 where
  pairs := heads (g.columns L)
  keys := fun w => heads (g.masks L w.val)
  live := fun w => heads_nonempty (in_heads.mp w.property)
  batch := fun w k => g.batch L w.val k.val k.property

def packet : RealPacket ℓ a χ where
  line := fun L => g.line L.val

theorem actual_origin (hr : r ∈ heads (g.exteriors L w k)) [NeZero (p.c*k.2)]
    {d : ℕ} (hd : d ∈ g.variableD L w k r b) (α : ℕ) (B : ℤ) :
    let u := (g.point L w k r b hd).row
    let M := groupM r L.1.1 L.1.2 w.1 w.2 k.1.2
    let A := localRoot (owner₁ u.t u.t') (owner₂ u.t u.t') α i j
    let ρ := localShift (owner₂ u.t u.t') (r*k.1.1) ℓ
    HasSum (poissonTerm M d p.c k.2 (k.1.1*k.1.2) (g.origin L w k r b) A ρ B p.N p.χ)
      (lineSum p.c (label o i j ℓ L k r b) M d (k.1.1*k.1.2) A ρ B k.2.primeFactors p.N g.C g.φ) := by
  intro u M A ρ
  let v := g.group L w k r b hr
  let : NeZero (M*d) := ⟨(u.valid v.hdiv).1.of_mul_right.ne_zero⟩
  have ha : ρ = v.ρ ℓ := (u.fixed_points v.base α i j ℓ).2
  rw [ha]
  exact (g.fix_origin L w k r b).choose_spec hr A B M d (g.point L w k r b hd).congr

end Grid
#print axioms Grid.heads_nonempty
#print axioms Grid.fix_origin
#print axioms Grid.actual_origin
end PrimeGap37.PreS
end
