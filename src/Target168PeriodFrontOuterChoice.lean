import Target168PeriodFrontOuterCauchy

/-! target168_periodfront_outer.md §15. Save the actual two choices,
before reading the phase, colour, offset, coefficient, or frequency. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront.Outer
open Opening Bilinear SAudit PrimeGap37.MissingMacro PrimeGap37.MissingMacro.GateAudit

def retain (x W : ℕ) (γ : ℝ) (dual : Bool) (p : Member) (V D : ℕ) : Prop :=
  ∃ r q v : ℕ, p.1*p.2=r*q ∧ v∣q ∧ D∣r ∧
    p.1=q/(q.gcd W) ∧ p.2=r*(q.gcd W) ∧ logAt x (q.gcd W) ≤ drift ∧
    V=v/(v.gcd (q.gcd W)) ∧ V∣p.1 ∧ D∣p.2 ∧
    Input (logAt x (p.1*p.2)) γ (γ-logAt x r) (Joint dual (logAt x v)) (logAt x D)

variable {x W G : ℕ} {T : Finset ℕ} {F : ℕ → Member} {γ : ℝ} {dual : Bool}

theorem fixed_pieces (hG : 0<G)
    (ht : ∀ m ∈ T, Squarefree m ∧ m∣G ∧ assigned x W γ dual m (F m)) :
    ∃ V D : Member → ℕ, Held V (T.image F) G ∧
      ∀ p ∈ T.image F, retain x W γ dual p (V p) (D p) := by
  have he (p : Member) (hp : p ∈ T.image F) :
      Squarefree (p.1*p.2) ∧ p.1*p.2∣G ∧ ∃ V D, retain x W γ dual p V D := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    obtain ⟨hs,hg,he,_,_,r,q,v,D,hr,hv,hD,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ht m hm
    exact ⟨he ▸ hs,he ▸ hg,_,D,r,q,v,he.symm.trans hr,hv,hD,h₁,h₂,h₃,rfl,h₄,h₅,
      show Input (logAt x ((F m).1*(F m).2)) γ (γ-logAt x r)
        (Joint dual (logAt x v)) (logAt x D) from by rw [←he]; exact h₆⟩
  have hpick (p : Member) : ∃ V D, p ∈ T.image F → retain x W γ dual p V D := by
    by_cases hp : p ∈ T.image F
    · obtain ⟨V,D,hd⟩ := (he p hp).2.2
      exact ⟨V,D,fun _ => hd⟩
    exact ⟨1,1,fun h => False.elim (hp h)⟩
  choose V D h using hpick
  refine ⟨V,D,⟨hG,fun p hp => (he p hp).1,fun p hp => (he p hp).2.1,?_⟩,h⟩
  intro p hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hv,_⟩ := h p hp
  exact hv

theorem row_units {S : Finset Member} {V : Member → ℕ} {χ : Palette G} {d y : Label}
    {i : ℕ} (h : Held V S G) (hi : i.Coprime G) (hy : y ∈ rows S χ dual V d) :
    0<d.1 ∧ (i*y.1).Coprime d.1 := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  obtain ⟨he,hd,_⟩ := mem_filter.mp ht
  have hp := (mem_entries.mp he).1
  have hcop := Nat.coprime_of_squarefree_mul (h.primes _ hp)
  have hc : d.1 = t.1.1.gcd t.2.1 := (congrArg Prod.fst hd).symm
  rw [hc]
  exact ⟨Nat.gcd_pos_of_pos_left _ (h.positive he).1,
    ((hi.of_dvd_right (h.first_dvd he)).mul_left hcop.symm).of_dvd_right
      (Nat.gcd_dvd_left _ _)⟩

#print axioms fixed_pieces
#print axioms row_units
end PrimeGap37.PeriodFront.Outer
