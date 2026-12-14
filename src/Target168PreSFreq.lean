import Target168PreSMatch

/-! Actual signed frequency support of the nonzero group. The first
cutoff comes from Outer.outer_positive. Bound it using the raised
long length, then take every allowed k outside the two axes. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G : ℕ} {o : Outer.Label} {dual : Bool} {w w' E₁ E₂ e : ℕ}

def Scales.A (p : Scales drift) := p.x^drift*p.R*p.Q^2/p.Mlong

def retained (p : Scales drift) (o : Outer.Label) (w w' E₁ E₂ e : ℕ) : Finset Triple :=
  (((frequencies p.A o ×ˢ frequencies p.A o) ×ˢ kBox (p.cutK w w' E₁ E₂ e))).filter
    (fun t => det (detB w w') (detA w w') t ≠ 0)

structure ExactH (p : Scales drift) : Prop where
  cut : p.H₀ = ⌊p.x^drift*p.H/p.c⌋₊
  raised : ∃ M : ℝ, 0 < M ∧ p.Mlong = max M (p.x/p.N)

theorem ExactH.bound (h : ExactH p) (dy : Dyadic p)
    (a : Assigned p S V G dual o) {m : ℤ} (hm : m ∈ frequencies p.A o) :
    m ≠ 0 ∧ |m| ≤ p.H₀ := by
  obtain ⟨hn,hr⟩ := mem_erase.mp hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp hr
  have hx : |m| ≤ ⌊p.A/o.1⌋ := abs_le.mpr ⟨hl,hu⟩
  obtain ⟨M,hM,hL⟩ := h.raised
  have hc : p.A/o.1 ≤ p.x^drift*p.H/p.c := by
    rw [←a.c,Scales.A,hL]
    exact dy.cutoff hM
  have hℝ : (m.natAbs:ℝ) ≤ p.x^drift*p.H/p.c := by
    refine le_trans ?_ ((Int.floor_le (p.A/o.1)).trans hc)
    have hz : ((m.natAbs:ℤ):ℝ) ≤ ((⌊p.A/o.1⌋:ℤ):ℝ) := Int.cast_le.mpr (by rw [Int.natCast_natAbs]; exact hx)
    simpa only [Int.cast_natCast] using hz
  refine ⟨hn,?_⟩
  rw [h.cut,←Int.natCast_natAbs]
  exact_mod_cast Nat.le_floor hℝ

theorem retained_box (h : ExactH p) (dy : Dyadic p)
    (a : Assigned p S V G dual o) (t : Triple) (ht : t ∈ retained p o w w' E₁ E₂ e) :
    freq_box (detA w w') (detB w w') p.H₀ (p.cutK w w' E₁ E₂ e) t := by
  obtain ⟨hf,hb⟩ := mem_filter.mp ht
  obtain ⟨hx,hk⟩ := mem_product.mp hf
  obtain ⟨hx,hy⟩ := mem_product.mp hx
  obtain ⟨hz,hu⟩ := mem_erase.mp hk
  obtain ⟨h₁,l₁⟩ := h.bound dy a hx
  obtain ⟨h₂,l₂⟩ := h.bound dy a hy
  exact ⟨h₁,h₂,hz,hb,l₁,l₂,abs_le.mpr (mem_Icc.mp hu)⟩

theorem divisor_origin {c E e : ℕ} [NeZero (c*e)]
    {N C l : ℝ} {φ : ℝ → ℝ} {ψ : 𝓢(ℝ,ℂ)}
    (hE : Squarefree E) (hc : c.Coprime E) (hd : e ∣ E)
    (hn : 0 < N) (hl : 0 < l) (hs : Function.support φ ⊆ Set.Icc l (C+1))
    (he : ∀ t, ψ t=(φ t:ℂ)) (hf : HasCompactSupport ψ)
    (b d₀ : ℕ) (ρ : Points) :
    ∃ n₀ : ZMod (c*e), ∀ (A : Points) (B : ℤ) (M d : ℕ), ∀ [NeZero (M*d)],
      Nat.ModEq (c*e) d d₀ →
      HasSum (poissonTerm M d c e E n₀ A ρ B N ψ)
        (lineSum c b M d E A ρ B e.primeFactors N C φ) := by
  have hT : e.primeFactors ∈ E.primeFactors.powerset :=
    mem_powerset.mpr (Nat.primeFactors_mono hd hE.ne_zero)
  have hh : lineMod e.primeFactors = e :=
    Nat.prod_primeFactors_of_squarefree (hE.squarefree_of_dvd hd)
  have h (f : ℕ) (hh' : lineMod e.primeFactors = f) [NeZero (c*f)] :
      ∃ n₀ : ZMod (c*f), ∀ (A : Points) (B : ℤ) (M d : ℕ), ∀ [NeZero (M*d)],
        Nat.ModEq (c*f) d d₀ →
        HasSum (poissonTerm M d c f E n₀ A ρ B N ψ)
          (lineSum c b M d E A ρ B e.primeFactors N C φ) := by
    subst f
    exact all_origins hE hc hT hn hl hs he hf b d₀ ρ
  exact h e hh

#print axioms ExactH.bound
#print axioms retained_box
#print axioms divisor_origin
end PrimeGap37.PreS
end
