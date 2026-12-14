import Target168PreSSplit

/-! Actual outer box of bilinear §§4–7. The assignments are the data
of Outer.outer_positive and one dyadic box. All packets are created
from those data, for every real intersection panel and comparison. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Bilinear

structure Layer (p : Scales drift) (S : Finset Member) (V D : Member → ℕ)
    (G : ℕ) (dual : Bool) (C : ℝ) (φ : ℝ → ℝ) where
  held : Held V S G
  actual : Dyadic p
  raised : ∃ M : ℝ, 0 < M ∧ p.Mlong = max M (p.x/p.N)
  V₀ : ℝ
  pos : 0 < V₀
  product : p.V = (if dual then V₀ else 1) * V₀
  q : ∀ m ∈ S, p.Q ≤ m.1 ∧ (m.1:ℝ) ≤ 2*p.Q
  r : ∀ m ∈ S, p.R ≤ m.2 ∧ (m.2:ℝ) ≤ 2*p.R
  v : ∀ m ∈ S, V₀ ≤ V m ∧ (V m:ℝ) ≤ 2*V₀
  pick : ℕ → ℕ
  choice : Choice S D p.D pick
  l : ℝ
  hl : 0 < l
  hs : Function.support φ ⊆ Set.Icc l (C+1)
  he : ∀ t, p.χ t=(φ t:ℂ)
  hf : HasCompactSupport p.χ

def cmp (α β : ℕ) (b : Bool) := if b then α else β

namespace Layer
variable {p : Scales drift} {S : Finset Member} {V D : Member → ℕ} {G : ℕ}
    {dual : Bool} {C : ℝ} {φ : ℝ → ℝ} {α β : ℕ}
    (a : Layer p S V D G dual C φ) (o : {o // o ∈ panels S dual V})

include a in
theorem panel :
    0 < o.val.1 ∧ 1 ≤ (o.val.2.1:ℝ)*o.val.2.2 ∧ (o.val.2.1:ℝ)*o.val.2.2 ≤ (o.val.1:ℝ)^2 := by
  have hq (t : Member) (ht : t ∈ S) : t.1 ≤ 2*⌈p.Q⌉₊ := by
    exact_mod_cast (a.q _ ht).2.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨hc,hd⟩ := panel_arithmetic a.held hq o.property
  obtain ⟨h₁,h₂⟩ := mem_product.mp hd
  have hp : 0 < o.val.1 := (mem_Icc.mp hc).1
  have hu := Nat.pos_of_mem_divisors h₁
  have hv := Nat.pos_of_mem_divisors h₂
  refine ⟨hp,?_,?_⟩
  · exact_mod_cast (show 1 ≤ o.val.2.1 * o.val.2.2 from Nat.mul_pos hu hv)
  · rw [sq]
    exact_mod_cast Nat.mul_le_mul (Nat.le_of_dvd hp (Nat.mem_divisors.mp h₁).1)
      (Nat.le_of_dvd hp (Nat.mem_divisors.mp h₂).1)

def box : Scales drift :=
  { p with
    c := o.val.1
    a := (o.val.2.1:ℝ)*o.val.2.2
    H₀ := ⌊p.x^drift*p.H/o.val.1⌋₊
    hc := (a.panel o).1
    ha := (a.panel o).2.1
    hac := (a.panel o).2.2
    hH₀ := Nat.floor_le (by have hx := p.xone; have hh := p.hh; positivity) }

def dy : Dyadic (a.box o) :=
  ⟨a.actual.γ,a.actual.t,a.actual.σ,a.actual.v,a.actual.b,
   a.actual.t',a.actual.σ',a.actual.v',a.actual.b',a.actual.hinput,a.actual.hbox,
   a.actual.hN,a.actual.hR,a.actual.hQ,a.actual.hH,a.actual.hV,a.actual.hD⟩

def assignment : Assigned (a.box o) S V G dual o.val :=
  ⟨a.held,rfl,rfl,a.V₀,a.pos,a.product,a.q,a.r,a.v⟩

def grid (χ : Palette G) (ℓ : ℤ) {i : ℕ} (hi : i.Coprime G) (j : ℕ) :
    Grid (a.assignment o) χ i j ℓ :=
  ⟨D,a.pick,a.choice,hi,⟨rfl,a.raised⟩,a.dy o,φ,C,a.l,a.hl,a.hs,a.he,a.hf⟩

theorem cmp_unit (hα : α.Coprime G) (hβ : β.Coprime G) (b : Bool) :
    (cmp α β b).Coprime G := by
  unfold cmp
  split <;> assumption

def real (hα : α.Coprime G) (hβ : β.Coprime G) : RealBand p S V G dual C where
  held := a.held
  ppos := by
    obtain ⟨M,hM,h⟩ := a.raised
    exact hM.le.trans ((le_max_left _ _).trans_eq h.symm)
  qhi := fun t ht => (a.q t ht).2
  box := a.box
  fixed := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  actual := a.dy
  assigned := a.assignment
  piece := fun ℓ χ o ij =>
    (a.grid o χ ℓ.val (cmp_unit hα hβ ij.1) (cmp α β ij.2)).packet

end Layer
#print axioms Layer.panel
#print axioms Layer.cmp_unit
#print axioms Layer.real
end PrimeGap37.PreS
end
