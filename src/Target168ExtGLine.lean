import Target168ExtGBand
import Target168PeriodFrontOuterPoisson

/-! research/dhl37/target168_periodfront_outer.md §22 and
research/dhl37/target168_periodfront_bilinear.md §§6, 10.

The interface actually consumed: `Outer.short_split`, `Outer.line_poisson`,
`Window.physical_window` and the `Window.complete_profile` it uses.  For one
fixed group (line number b, inclusion-exclusion set S with e = lineMod S, and the
class d mod ce) the same n0 works for every admissible d, the truncated
nonzero-frequency box is a finite part of the Poisson series, and the finite d-sum
commutes with the Poisson series. -/

noncomputable section
open Finset PrimeGap182Audit
open scoped SchwartzMap FourierTransform ComplexConjugate
namespace PrimeGap37.ExtG
open PrimeGap37.PeriodFront PrimeGap37.PeriodFront.Window
open PrimeGap37.PeriodFront.Outer

section Interface
#check @PrimeGap37.PeriodFront.Outer.short_split
#check @PrimeGap37.PeriodFront.Outer.line_poisson
#check @PrimeGap37.PeriodFront.Window.physical_window
#check @PrimeGap37.PeriodFront.Window.complete_profile
end Interface

/-- The actual k-th term of the second Poisson sum for one fixed group.
It keeps the signed k, including k = 0, and the original modulus ceMd. -/
def poissonTerm (M d c e E : ℕ) [NeZero (c*e)] (n₀ : ZMod (c*e)) (A ρ : Points)
    (B : ℤ) (N : ℝ) (ψ : 𝓢(ℝ,ℂ)) (k : ℤ) : ℂ :=
  ((N:ℂ)/(((c*e:ℕ):ℂ)*(Real.sqrt (M*d:ℕ):ℂ))) *
    (𝓕 ψ) ((k:ℝ)*N/(c*e*(M*d):ℕ)) * completed M d c e E n₀ A ρ B k

/-- The truncated nonzero-frequency box 0 < |k| <= K0. -/
def kBox (K₀ : ℕ) : Finset ℤ := (Finset.Icc (-(K₀:ℤ)) K₀).erase 0

/-- Splitting an absolutely convergent series at a finite box. -/
theorem tsum_split {f : ℤ → ℂ} (hf : Summable f) (s : Finset ℤ) :
    ∑' k, f k = (∑ k ∈ s, f k) + ∑' k, (if k ∉ s then f k else 0) := by
  let g : ℤ → ℂ := fun k => if k ∈ s then f k else 0
  let h : ℤ → ℂ := fun k => if k ∉ s then f k else 0
  have hg : Summable g :=
    summable_of_ne_finset_zero (f := g) (s := s) (fun k hk => by
      show (if k ∈ s then f k else 0) = 0
      simp [hk])
  have hh : Summable h := by
    have heq : h = fun k => f k - g k := by
      funext k; dsimp [g,h]; split_ifs <;> ring
    rw [heq]
    exact hf.sub hg
  have hfg : ∀ k, f k = g k + h k := by
    intro k; dsimp [g,h]; split_ifs <;> ring
  have hsum : ∑' k, f k = ∑' k, g k + ∑' k, h k := by
    rw [← hg.tsum_add hh]
    exact tsum_congr fun k => hfg k
  have hgs : ∑' k, g k = ∑ k ∈ s, f k := by
    rw [tsum_eq_sum (f := g) (s := s) (fun k hk => by
      show (if k ∈ s then f k else 0) = 0
      simp [hk])]
    exact sum_congr rfl fun k hk => by
      show (if k ∈ s then f k else 0) = f k
      simp [hk]
  rw [hsum, hgs]

/-- A finite sum commutes with an absolutely convergent series. -/
theorem tsum_finset_comm {α : Type*} {f : α → ℤ → ℂ} (U : Finset α)
    (hf : ∀ d ∈ U, Summable (f d)) :
    (∑ d ∈ U, ∑' k, f d k) = ∑' k, ∑ d ∈ U, f d k := by
  have h : HasSum (fun k => ∑ d ∈ U, f d k) (∑ d ∈ U, ∑' k, f d k) := by
    classical
    induction U using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha' := (hf a (mem_insert_self a s)).hasSum
      have hs' : ∀ d ∈ s, Summable (f d) := fun d hd => hf d (mem_insert_of_mem hd)
      have hcomb : HasSum (fun k => f a k + ∑ d ∈ s, f d k)
          (∑' k, f a k + ∑ d ∈ s, ∑' k, f d k) := ha'.add (ih hs')
      simpa only [sum_insert ha] using hcomb
  exact h.tsum_eq.symm

/-- One fixed group: the same CRT class n0 mod ce works for every admissible d,
and the line sum is the truncated nonzero-frequency box plus the exact tail. -/
theorem group_poisson_truncated {c M d₀ E : ℕ} {S : Finset ℕ} {N C l : ℝ}
    {ψ : 𝓢(ℝ,ℂ)} {φ : ℝ → ℝ} [NeZero (c*lineMod S)] (hE : Squarefree E) (hc : c.Coprime E)
    (hS : S ∈ E.primeFactors.powerset) (hn : 0 < N) (hl : 0 < l)
    (hs : Function.support φ ⊆ Set.Icc l (C+1)) (he : ∀ t, ψ t = (φ t:ℂ))
    (hf : HasCompactSupport ψ) (b : ℕ) (A ρ : Points) (B : ℤ) (K₀ : ℕ) :
    ∃ n₀ : ZMod (c*lineMod S), ∀ d : ℕ, ∀ [NeZero (M*d)],
      Nat.ModEq (c*lineMod S) d d₀ →
      lineSum c b M d E A ρ B S N C φ =
        (∑ k ∈ kBox K₀, poissonTerm M d c (lineMod S) E n₀ A ρ B N ψ k) +
          ∑' k, if k ∉ kBox K₀ then poissonTerm M d c (lineMod S) E n₀ A ρ B N ψ k else 0 := by
  obtain ⟨n₀,h⟩ := Outer.line_poisson hE hc hS hn hl hs he hf M b d₀ A ρ B
  refine ⟨n₀, fun d _ hd => ?_⟩
  rw [← (h d hd).tsum_eq]
  exact tsum_split (h d hd).summable (kBox K₀)

/-- The finite sum over the moduli of one group commutes with the Poisson series. -/
theorem group_poisson_exchange {c M d₀ E : ℕ} {S : Finset ℕ} {N C l : ℝ}
    {ψ : 𝓢(ℝ,ℂ)} {φ : ℝ → ℝ} [NeZero (c*lineMod S)] (hE : Squarefree E) (hc : c.Coprime E)
    (hS : S ∈ E.primeFactors.powerset) (hn : 0 < N) (hl : 0 < l)
    (hs : Function.support φ ⊆ Set.Icc l (C+1)) (he : ∀ t, ψ t = (φ t:ℂ))
    (hf : HasCompactSupport ψ) (b : ℕ) (A ρ : Points) (B : ℤ) (U : Finset ℕ)
    (hMd : ∀ d ∈ U, M*d ≠ 0) (hU : ∀ d ∈ U, Nat.ModEq (c*lineMod S) d d₀) :
    ∃ n₀ : ZMod (c*lineMod S),
      (∑ d ∈ U, lineSum c b M d E A ρ B S N C φ) =
        ∑' k, ∑ d ∈ U, poissonTerm M d c (lineMod S) E n₀ A ρ B N ψ k := by
  obtain ⟨n₀,h⟩ := Outer.line_poisson hE hc hS hn hl hs he hf M b d₀ A ρ B
  refine ⟨n₀, ?_⟩
  have hsum : (∑ d ∈ U, lineSum c b M d E A ρ B S N C φ) =
      ∑ d ∈ U, ∑' k, poissonTerm M d c (lineMod S) E n₀ A ρ B N ψ k := by
    refine sum_congr rfl fun d hd => ?_
    let : NeZero (M*d) := ⟨hMd d hd⟩
    exact (h d (hU d hd)).tsum_eq.symm
  rw [hsum]
  refine tsum_finset_comm U fun d hd => ?_
  let : NeZero (M*d) := ⟨hMd d hd⟩
  exact (h d (hU d hd)).summable

/-- The short-side factor of `expandedBand` is exactly this Poisson term, with the
short envelope chi taken to be the complex lift psi of the sampled window and the
scale lambda3 = N/(ceMD') evaluated at D'/d. -/
theorem poissonTerm_short {M d c e E : ℕ} [NeZero (c*e)] [NeZero M]
    (n₀ : ZMod (c*e)) (A ρ : Points) (B : ℤ) {N D' : ℝ} (hD : 0 < D') (hd : d ≠ 0)
    (ψ : 𝓢(ℝ,ℂ)) (k : ℤ) :
    poissonTerm M d c e E n₀ A ρ B N ψ k =
      ((N:ℂ)/(((c*e:ℕ):ℂ)*(Real.sqrt (M*d:ℕ):ℂ))) *
        (𝓕 ψ) (shortScale N ((c*e:ℕ):ℝ) (M:ℝ) D' * (k:ℝ) * (D'/(d:ℝ))) *
        completed M d c e E n₀ A ρ B k := by
  rw [poissonTerm]
  have hk : (k:ℝ)*N/(c*e*(M*d):ℕ) =
      shortScale N ((c*e:ℕ):ℝ) (M:ℝ) D' * (k:ℝ) * (D'/(d:ℝ)) := by
    unfold shortScale
    have hce : ((c*e:ℕ):ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (c*e))
    have hM : (M:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
    have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd
    have hD0 : D' ≠ 0 := hD.ne'
    have hcast : ((c*e*(M*d):ℕ):ℝ) = ((c*e:ℕ):ℝ) * (M:ℝ) * (d:ℝ) := by
      simp only [Nat.cast_mul]; ring
    rw [hcast]
    field_simp
  rw [hk]

#print axioms tsum_split
#print axioms tsum_finset_comm
#print axioms group_poisson_truncated
#print axioms group_poisson_exchange
#print axioms poissonTerm_short
#print axioms PrimeGap37.PeriodFront.Outer.line_poisson
#print axioms PrimeGap37.PeriodFront.Outer.short_split
end PrimeGap37.ExtG
