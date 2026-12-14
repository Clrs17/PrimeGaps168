import Target168PreSPoint

/-! Bilinear §6. Exact identification of one retained d₀-class:
two real Outer entries, the genuine maximal gcd mask and the actual
second-Poisson summand. Anchor is one retained row for the fixed r₀;
it fixes both owners also for an empty d₀ class. -/
open Finset
open scoped Classical ComplexConjugate FourierTransform SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Bilinear PeriodFront.Window
open PeriodFront.Opening

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o : Outer.Label} {a : Assigned p S V G dual o} {χ : Palette G}
    {r₀ s₁ s₂ w w' E₁ E₂ e d d₀ : ℕ}

structure Group (a : Assigned p S V G dual o) (χ : Palette G)
    (r₀ s₁ s₂ w w' E₁ E₂ e d₀ : ℕ) where
  anchor : ℕ
  base : AtRow a χ r₀ s₁ s₂ w w' E₁ anchor
  h₁ : 0 < E₁
  h₂ : 0 < E₂
  hdiv : E₂ ∣ lzero r₀ s₁ s₂ w w'
  he : e ∣ E₁*E₂
  U : Finset ℕ
  congr : ∀ d ∈ U, Nat.ModEq (p.c*e) d d₀
  row : ∀ d ∈ U, AtRow a χ r₀ s₁ s₂ w w' E₁ d

variable (g : Group a χ r₀ s₁ s₂ w w' E₁ E₂ e d₀)
def Group.m (z : Member → ℂ) (d : ℕ) (_ : ZMod d) :=
  if h : d ∈ g.U then (g.row d h).modulus z else 0

def Group.A (α i j : ℕ) :=
  localRoot (owner₁ g.base.t g.base.t') (owner₂ g.base.t g.base.t') α i j
def Group.ρ (ℓ : ℤ) :=
  localShift (owner₂ g.base.t g.base.t') (r₀*E₁) ℓ

theorem group_label :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Scales drift), Dyadic p → 8 ≤ p.C₁ →
      64*p.C₁ < p.x^(0.000002-13*drift) → (K*p.x^drift)^2 ≤ p.B → 1 ≤ p.Vweight →
      ∀ {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool}
        {o : Outer.Label} [NeZero o.1] {a : Assigned p S V G dual o} {χ : Palette G}
        {r₀ s₁ s₂ w w' E₁ E₂ e d₀ α i j : ℕ} [NeZero (p.c*e)]
        (g : Group a χ r₀ s₁ s₂ w w' E₁ E₂ e d₀)
        (z : Member → ℂ), (∀ t ∈ S, ‖z t‖ = 1) →
        α.Coprime G → i.Coprime G → j.Coprime G →
        ∀ (ℓ : ℤ) (b : ℕ) (n₀ : ZMod (p.c*e)) (F : Finset Triple),
        (∀ t ∈ F, freq_box (detA w w') (detB w w') p.H₀ (p.cutK w w' E₁ E₂ e) t) →
        ExtS.Label s₁ s₂ w w' E₁ E₂ p.c e p.D (p.Xc w w' E₁ E₂ e) p.H₀
          (p.cutK w w' E₁ E₂ e) r₀ d₀ n₀ (g.A α i j) (g.ρ ℓ) g.U F
          (faceWeight o.1 (E₁*E₂) (groupM r₀ s₁ s₂ w w' E₂) d₀ r₀ E₁ b i j w w' ℓ)
          (g.m z) p.N p.B p.Vweight := by
  obtain ⟨K,hK,h⟩ := modulus_bound
  refine ⟨K,hK,?_⟩
  intro p dy hC hX hb hv S V G dual o _ a χ r₀ s₁ s₂ w w' E₁ E₂ e d₀ α i j _
    g z hz hα hi hj ℓ b n₀ F hF
  refine actual_label dy hC hX g.h₁ g.h₂ g.hdiv g.he hα hi hj ℓ g.base n₀ g.U
    (fun d hd => ⟨g.congr d hd,⟨g.row d hd⟩⟩) F _ _ hF
    (fun k _ => (face_norm _ _ _ _ _ _ _ _ _ _ _ _ k).trans hv) ?_
  intro d hd x
  rw [Group.m,dite_eq_left hd]
  exact (h p dy (g.row d hd) z hz).trans hb

variable [NeZero o.1] [NeZero (p.c*e)]

def Group.signed (z : Member → ℂ) (α i j b : ℕ) (ℓ : ℤ)
    (n₀ : ZMod (p.c*e)) (F : Finset Triple) :=
  ∑ d ∈ g.U.attach, ∑ k ∈ F,
    let u := g.row d.val d.property
    let B := detPair dual V u.t u.t' k.1.1 k.1.2
    let L := joined dual V (r₀*(E₁*d.val),s₁,s₂) u.t u.t'
    let A := localRoot (owner₁ u.t u.t') (owner₂ u.t u.t') α i j
    let ρ := localShift (owner₂ u.t u.t') (r₀*E₁) ℓ
    if B.natAbs.gcd L = E₁*E₂ then
      pairCoef χ z u.t u.t' p.Mlong p.ψ k.1.1 k.1.2 *
        face o.1 L (r₀*(E₁*d.val):ℕ) b i j ℓ B *
        poissonTerm (groupM r₀ s₁ s₂ w w' E₂) d.val p.c e (E₁*E₂) n₀ A ρ B p.N p.χ k.2
    else 0

set_option maxHeartbeats 1200000 in
theorem Group.eq (z : Member → ℂ) (α i j b : ℕ) (ℓ : ℤ)
    (n₀ : ZMod (p.c*e)) (F : Finset Triple) :
    g.signed z α i j b ℓ n₀ F =
      (p.restore:ℂ)^2 * groupBand r₀ s₁ s₂ w w' E₁ E₂ p.c e n₀ (g.A α i j) (g.ρ ℓ) g.U F
        (faceWeight o.1 (E₁*E₂) (groupM r₀ s₁ s₂ w w' E₂) d₀ r₀ E₁ b i j w w' ℓ)
        (g.m z) p.N p.D p.Mlong p.ψ p.χ := by
  rw [Group.signed,groupBand,expandedBand,mul_sum,← sum_attach g.U]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  let u := g.row d.val d.property
  dsimp only
  rw [u.period g.hdiv,u.edge (g.congr d.val d.property) b i j ℓ k,u.det_eq k]
  split
  · obtain ⟨ha,hρ⟩ := u.fixed_points g.base α i j ℓ
    rw [u.long g.h₁ z k,ha,hρ,Group.m,dite_eq_left d.property]
    unfold Group.A Group.ρ poissonTerm bandFactor sampleLong
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Nat.cast_mul]
    rw [← mul_assoc ((p.c:ℝ)*e)]
    ring
  · rw [mul_zero]

#print axioms group_label
#print axioms Group.eq
end PrimeGap37.PreS
end
