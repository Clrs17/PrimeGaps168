import Target168PeriodFrontOuterSparse

/-! target168_periodfront_outer.md §16. The four comparison terms
with their actual complete positive energies. No maximization over
a new independent residue at each modulus. -/
noncomputable section
open Finset
open scoped Classical SchwartzMap
namespace PrimeGap37.PeriodFront.Outer
open Opening

def lineCost (S : Finset Member) {G : ℕ} (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (d : Label) (B N C : ℝ) (ℓ : ℤ) :=
  ((rows S χ dual V d).card:ℝ) * ((Int.gcd d.1 ℓ * (top C N/d.1+1):ℕ):ℝ) * B^4

def phaseCost (S : Finset Member) {G : ℕ} (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (d : Label) (z : Member → ℂ)
    (A M N C B : ℝ) (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (a i j : ℕ) (ℓ : ℤ) :=
  Real.sqrt (lineCost S χ dual V d B N C ℓ *
    rightEnergy S χ dual V d z A M N C ψ φ a i j ℓ)

def fourCost (S : Finset Member) {G : ℕ} (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (d : Label) (z : Member → ℂ)
    (A M N C B : ℝ) (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (a b : ℕ) (ℓ : ℤ) :=
  let F := fun i j => phaseCost S χ dual V d z A M N C B ψ φ a i j ℓ
  F a a + F a b + F b a + F b b

def bandCost (S : Finset Member) (G : ℕ) (dual : Bool) (V : Member → ℕ)
    (z : Member → ℂ) (A M N C B R : ℝ) (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (a b : ℕ) :=
  (∑ ℓ ∈ offsets (C*N/R), ∑ χ : Palette G, ∑ d ∈ (entries S).image (outside dual V),
    fourCost S χ dual V d z A M N C B ψ φ a b ℓ) / (2:ℝ)^G.primeFactors.card

variable {S : Finset Member} {G : ℕ} {V : Member → ℕ} {a b i : ℕ} {k : ℕ}
    {x c C M N R B W : ℝ} {β : ℕ →₀ ℂ} {φ : ℝ → ℝ}

theorem phase_debit (h : Held V S G) (hi : i.Coprime G) (hc : 0<c) (hn : 0<N)
    (hβ : supported x N c C W k β) (hb : 0≤B) (hm : ∀ n ∈ β.support, ‖β n‖≤B)
    (hp : ∀ t, 0≤φ t) (ho : ∀ t ∈ Set.Icc c C, φ t=1)
    (χ : Palette G) (dual : Bool) (d : Label) (z : Member → ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a j : ℕ) (ℓ : ℤ) :
    ‖front S χ dual V d β z A M ψ a i j ℓ‖ ≤
      phaseCost S χ dual V d z A M N C B ψ φ a i j ℓ := by
  unfold phaseCost
  refine Real.le_sqrt_of_sq_le ((second_square χ dual V d z A M ψ φ a i j ℓ
    hc hn hβ hp ho).trans ?_)
  refine mul_le_mul_of_nonneg_right
    (left_price h hi (fun _ hs => (mem_Icc.mp (top_support hc hn hβ hs)).2)
      hb hm χ dual d j ℓ) ?_
  exact sum_nonneg fun _ _ => sum_nonneg fun n _ => mul_nonneg (hp _) (sq_nonneg _)

theorem band_debit (h : Held V S G) (ha : a.Coprime G) (hb : b.Coprime G)
    (hc : 0<c) (hn : 0<N) (hR : 0<R) (hr : ∀ p ∈ S, R ≤ (p.2:ℝ))
    (hβ : supported x N c C W k β) (hB : 0≤B) (hm : ∀ n ∈ β.support, ‖β n‖≤B)
    (hp : ∀ t, 0≤φ t) (ho : ∀ t ∈ Set.Icc c C, φ t=1)
    (dual : Bool) (z : Member → ℂ) (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) :
    ‖bandHigh S β z A M ψ a b‖ ≤ bandCost S G dual V z A M N C B R ψ φ a b := by
  unfold bandCost
  rw [le_div_iff₀ (by positivity),mul_comm]
  have he := congrArg (fun u : ℂ => ‖u‖) (band_front h.pos h.total hR hr
    (fun n ht => (hβ n ht).2.1) dual V z A M ψ a b)
  simp only [norm_mul,norm_pow,Complex.norm_ofNat] at he
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ℓ _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
  have ht {j : ℕ} (hj : j.Coprime G) (m : ℕ) :=
    phase_debit h hj hc hn hβ hB hm hp ho χ dual d z A M ψ a m ℓ
  unfold contrast
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (ht ha a) (ht ha b)))
      (ht hb a))) (ht hb b))

#print axioms phase_debit
#print axioms band_debit
end PrimeGap37.PeriodFront.Outer
