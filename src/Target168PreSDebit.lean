import Target168PreSLayer

/-! Transfer the retained cost to the actual Outer.bandCost. The only
remaining debit is the same lineCost times the norm of the exact
signed combination of the two axes and the second Poisson tail. -/
open Finset Filter
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Bilinear

namespace Layer
variable {p : Scales drift} {S : Finset Member} {V D : Member → ℕ} {G : ℕ}
    {dual : Bool} {C : ℝ} {φ : ℝ → ℝ} {α β : ℕ}
    (a : Layer p S V D G dual C φ) (hα : α.Coprime G) (hβ : β.Coprime G)
    (z : Member → ℂ) (B : ℝ)

def leftOver (o : {o // o ∈ panels S dual V}) (χ : Palette G) (ℓ : ℤ) (ij : Bool × Bool) :=
  letI : NeZero o.val.1 := ⟨(a.panel o).1.ne'⟩
  let g := a.grid o χ ℓ (cmp_unit hα hβ ij.1) (cmp α β ij.2)
  Real.sqrt (lineCost S χ dual V o.val B p.N C ℓ *
    ‖g.detTotal z α + g.kTotal z α + g.tailTotal z α‖)

def remaining :=
  (∑ ℓ ∈ (offsets (C*p.N/p.R)).attach, ∑ χ : Palette G,
    ∑ o ∈ (panels S dual V).attach, ∑ ij : Bool × Bool,
      a.leftOver hα hβ z B o χ ℓ.val ij) / (2:ℝ)^G.primeFactors.card

theorem phase (o : {o // o ∈ panels S dual V}) (χ : Palette G)
    (ℓ : {ℓ // ℓ ∈ offsets (C*p.N/p.R)}) (ij : Bool × Bool) :
    letI := (a.real hα hβ).nz o
    phaseCost S χ dual V o.val z p.A p.Mlong p.N C B p.ψ φ α
       (cmp α β ij.1) (cmp α β ij.2) ℓ.val ≤
      Real.sqrt (lineCost S χ dual V o.val B p.N C ℓ.val *
        ‖((a.real hα hβ).piece ℓ χ o ij).value z α (cmp α β ij.1) (cmp α β ij.2)‖) +
        a.leftOver hα hβ z B o χ ℓ.val ij := by
  let : NeZero o.val.1 := (a.real hα hβ).nz o
  let g := a.grid o χ ℓ.val (cmp_unit hα hβ ij.1) (cmp α β ij.2)
  let U := g.packet.value z α (cmp α β ij.1) (cmp α β ij.2)
  let P := g.detTotal z α + g.kTotal z α + g.tailTotal z α
  let W := lineCost S χ dual V o.val B p.N C ℓ.val
  let E := rightEnergy S χ dual V o.val z p.A p.Mlong p.N C p.ψ φ α
    (cmp α β ij.1) (cmp α β ij.2) ℓ.val
  have hw : 0 ≤ W := by unfold W lineCost; positivity
  have he : (E:ℂ) = U + P := by
    unfold P
    rw [←add_assoc,←add_assoc]
    exact g.right_four z α hα (cmp_unit hα hβ ij.2)
  have hb : E ≤ ‖U‖ + ‖P‖ := by
    calc
      _ ≤ ‖(E:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ _ := by rw [he]; exact norm_add_le _ _
  have hh := mul_le_mul_of_nonneg_left hb hw
  rw [mul_add] at hh
  exact (Real.sqrt_le_sqrt hh).trans (sqrt_split (by positivity) (by positivity))

theorem debit :
    bandCost S G dual V z p.A p.Mlong p.N C B p.R p.ψ φ α β ≤
      (a.real hα hβ).cost z α β B + a.remaining hα hβ z B := by
  unfold bandCost RealBand.cost remaining
  rw [←add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [←sum_add_distrib]
  rw [←sum_attach (offsets (C*p.N/p.R))]
  refine sum_le_sum fun ℓ _ => sum_le_sum fun χ _ => ?_
  rw [←sum_attach ((entries S).image (outside dual V))]
  refine sum_le_sum fun o _ => ?_
  refine le_trans (b:=∑ ij : Bool × Bool,
    phaseCost S χ dual V o.val z p.A p.Mlong p.N C B p.ψ φ α
      (cmp α β ij.1) (cmp α β ij.2) ℓ.val) ?_ ?_
  · apply le_of_eq
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,cmp,fourCost,ite_true,
      Bool.false_eq_true,ite_false]
    ring
  · exact sum_le_sum fun ij _ => a.phase hα hβ z B o χ ℓ ij

end Layer

theorem band_debit_log (hDK : ExtR5.DeligneKatzRankFour 19) :
    ∃ J : ℝ, 0 < J ∧ ∀ (ψ χ : 𝓢(ℝ,ℂ)) (C₁ C A : ℝ), 8 ≤ C₁ → 0 ≤ C →
    ∀ᶠ x : ℝ in atTop, ∀ (p : Scales drift), p.x = x → p.ψ = ψ → p.χ = χ → p.C₁ = C₁ →
      p.B = (J*x^drift)^2 → p.Vweight = 1 →
      ∀ {S : Finset Member} {V D : Member → ℕ} {G : ℕ} {dual : Bool} {φ : ℝ → ℝ}
        (a : Layer p S V D G dual C φ) (z : Member → ℂ) (α β : ℕ),
      (∀ t ∈ S, ‖z t‖ = 1) → ∀ (hα : α.Coprime G) (hβ : β.Coprime G),
      bandCost S G dual V z p.A p.Mlong p.N C (x^drift) p.R p.ψ φ α β ≤
        p.Mlong*p.N*(p.N/p.R) * x^(-0.00000045:ℝ) * (Real.log x)^(-A) +
          a.remaining hα hβ z (x^drift) := by
  obtain ⟨J,hJ,h⟩ := real_band_log hDK
  refine ⟨J,hJ,?_⟩
  intro ψ χ C₁ C A hc hC
  filter_upwards [h ψ χ C₁ C A hc hC] with x hx
  intro p hpx hψ hχ hC₁ hB hW S V D G dual φ a z α β hz hα hβ
  exact (a.debit hα hβ z (x^drift)).trans (add_le_add
    (hx p hpx hψ hχ hC₁ a.actual hB hW (a.real hα hβ) z α β hz hα hβ) le_rfl)

#print axioms Layer.phase
#print axioms Layer.debit
#print axioms band_debit_log
end PrimeGap37.PreS
end
