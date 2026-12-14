import Target168PreSSquare

/-! Bilinear §7, price of the nonzero band on the original scale.
Use the actual left lineCost, retain the long-side prefactor exactly
once, and sum both choices of a₁,a₂, all ℓ and the original palette. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Outer PeriodFront.Bilinear

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o : Label} {a : Assigned p S V G dual o} {ℓ : ℤ}

def Nonzero.charge (n : Nonzero ℓ a) (χ : Palette G) (B C : ℝ) :=
  Real.sqrt (lineCost S χ dual V o B p.N C ℓ * ‖n.value‖) * p.restore

def Scales.scaleCap (p : Scales drift) (K C₀ B C : ℝ) :=
  Real.sqrt ((8*(C+3)*B^4)*(4*p.ratio K C₀)) * p.Mlong * p.N

theorem packet_charge (hDK : ExtR5.DeligneKatzRankFour 19) :
    ∃ C₀ K : ℝ, 0 < C₀ ∧ 0 < K ∧ ∀ (p : Scales drift), Dyadic p →
      0 ≤ p.Mlong →
      ∀ {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool} {o : Label}
        {a : Assigned p S V G dual o} {ℓ : ℤ} (n : Nonzero ℓ a)
        (χ : Palette G) (B C : ℝ), 0 ≤ C → o ∈ panels S dual V →
        n.charge χ B C ≤ p.scaleCap K C₀ B C * kweight o.1 ℓ := by
  obtain ⟨C₀,K,hc,hK,h⟩ := packet_bound hDK
  refine ⟨C₀,K,hc,hK,?_⟩
  intro p d hm S V G dual o a ℓ n χ B C hC ho
  have hr := p.hr
  have hn := p.hn
  have hq := p.hq
  have hv := p.Vppos
  have hp := p.hc
  have hs := p.ratio_nn K C₀
  let z := Real.sqrt ((8*(C+3)*B^4)*(4*p.ratio K C₀))
  have hz := Real.sqrt_nonneg ((8*(C+3)*B^4)*(4*p.ratio K C₀))
  have hzsq : z^2 = (8*(C+3)*B^4)*(4*p.ratio K C₀) := Real.sq_sqrt (by positivity)
  have hleft : 0 ≤ p.leftMain ℓ := by unfold Scales.leftMain; positivity
  have hf : 0 ≤ p.restore := by unfold Scales.restore; positivity
  have hm' := mul_le_mul (a.left_bound d ho χ ℓ B C hC) (h p d n)
    (norm_nonneg _) (by positivity)
  have heq : (8*(C+3)*B^4*p.leftMain ℓ) * (4*p.ratio K C₀*p.rightMain ℓ) =
      p.leftMain ℓ * (z^2*p.R*(Int.gcd p.c ℓ:ℝ)*((p.Q/p.c)^2/p.Vp)*p.Vp^2*p.c*p.N) := by
    rw [hzsq,Scales.rightMain]
    ring
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hm'.trans_eq heq)) hf).trans_eq ?_
  have hb := ExtS.kappa_restore (M:=p.Mlong) (κ:=(Int.gcd p.c ℓ:ℝ))
    p.Vppos (by positivity : 0 < (p.c:ℝ)) p.hr p.hq (Nat.cast_nonneg _) p.hn.le hz
  refine hb.trans ?_
  rw [Scales.scaleCap,kweight,← a.c]
  change z*p.Mlong*p.N*(Nat.gcd p.c ℓ.natAbs:ℝ)/p.c =
    z*p.Mlong*p.N*((Nat.gcd p.c ℓ.natAbs:ℝ)/p.c)
  ring

#print axioms packet_charge
end PrimeGap37.PreS
end
