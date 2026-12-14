import Target168PreUWindow
import Target168PreUJoinedEighth

/-! The original largest-prime windows, 186:120994–121108.
Apply it once to the whole separated side, before summing over q,r.
No factor counting the number of cofactors is lost. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreU
open PeriodFront.Outer (shortSW supported)
variable {τ ι : Type*}

def primeInterval (m L U : ℕ) (w : ℂ) : ℕ →₀ ℂ :=
  ∑ p ∈ Icc L U, Finsupp.single (m*p) (if p.Prime then w else 0)

def HasWindows (τ : Type*) (x N T B H : ℝ) (f : ℕ →₀ ℂ) : Prop :=
  ∃ (I : Finset τ) (m : τ → ℕ) (w : τ → ℂ) (L U X : τ → ℕ),
    (∀ i ∈ I, 0 < m i) ∧
    (∀ i ∈ I, Real.exp (Real.sqrt (Real.log x)) ≤ (X i : ℝ)) ∧
    (∀ i ∈ I, (X i : ℝ) ≤ T*N/(m i : ℝ)) ∧
    (∀ i ∈ I, U i ≤ X i) ∧
    (∑ i ∈ I, ‖w i‖ / (m i : ℝ)) ≤ H * (Real.log x)^B ∧
    f = ∑ i ∈ I, primeInterval (m i) (L i) (U i) (w i)

theorem filter_window (m L U : ℕ) (w : ℂ) (r : ℕ) :
    (primeInterval m L U w).filter (fun n => n.Coprime r) =
    ∑ p ∈ Icc L U, Finsupp.single (m*p)
       (if p.Prime ∧ (m*p).Coprime r then w else 0) := by
  rw [primeInterval,Finsupp.filter_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : (m*p).Coprime r
  · rw [Finsupp.filter_single_of_pos (fun n => Nat.Coprime n r) h]
    simp only [eq_true h, and_true]
  rw [Finsupp.filter_single_of_neg (fun n => Nat.Coprime n r) h]
  simp [h]

theorem all_windows (τ : Type*) (c C W B H A : ℝ) (k : ℕ)
    (hc : 0<c) (hC : 1≤C) (hH : 0≤H) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (N : ℝ) (β : ℕ →₀ ℂ), (x:ℝ)^((1:ℝ)/8) ≤ N → N ≤ (x:ℝ)^2 →
      supported x N c C W k β → HasWindows τ x N C B H β →
      shortSW x N A K 1 β := by
  obtain ⟨K,X₀,hK,_,h⟩ := largest_prime_windows_all_moduli_siegelWalfisz
    (k:ℝ) W (1/8) c C 2 B H A (by norm_num) hc (by linarith) hH hA
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop X₀)] with x hx
  rintro N β hL hU hs ⟨I,m,w,L,U,X,hm,hX,hT,hUX,hB,rfl⟩ q r a hq hr ha
  have hu : N ≤ (x:ℝ)^(2:ℝ) := by simpa using hU
  have hw := h x hx N hL hu I m w L U X hm hX hT hUX hB
    (fun n hn => ⟨(hs n hn).1,(hs n hn).2.1⟩)
    (by
      intro n hn
      simp only [Real.rpow_natCast]
      exact (hs n hn).2.2)
    q hq r hr a ha
  rw [Finsupp.filter_sum,pow_one]
  simp_rw [filter_window]
  exact hw

variable {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {k : ℕ} {c C W B H : ℝ}

/-- The upper cutoff in 186:120999 follows from the actual product box. -/
theorem of_windows (hc : 0<c) (hC : 1≤C) (hW : 0≤W) (hH : 0≤H)
    (hd : ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      validEighth x (M x i) (N x i) c C W k (α x i) (β x i))
    (hw : ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      HasWindows τ x (N x i) C B H (β x i)) :
    UniformEighth active M N α β c C W k 1 := by
  refine ⟨hc,hC,hW,hd,?_⟩
  intro A hA
  obtain ⟨K,hK,h⟩ := all_windows τ c C W B H A k hc hC hH hA
  refine ⟨K,hK,?_⟩
  filter_upwards [hd,hw,h,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop C)] with x hx hy hz hcx
  intro i hi
  obtain ⟨_,hp,hm,hn,_,hs⟩ := hx i hi
  have hx1 : (1:ℝ) ≤ x := hC.trans hcx
  have hx2 := Real.one_le_rpow hx1 (show (0:ℝ) ≤ 1/8 by norm_num)
  have hh : N x i ≤ (x:ℝ)^2 := calc
    N x i ≤ M x i * N x i :=
      le_mul_of_one_le_left (zero_le_one.trans (hx2.trans hn)) (hx2.trans hm)
    _ ≤ C*x := hp
    _ ≤ (x:ℝ)^2 := by rw [sq]; gcongr
  exact hz _ _ hn hh hs (hy i hi)

#print axioms PrimeGap186.exists_siegelWalfisz_norm_twistedChebyshevSum_le
#print axioms PrimeGap186.largest_prime_windows_all_moduli_siegelWalfisz
#print axioms filter_window
#print axioms all_windows
#print axioms of_windows
end PrimeGap37.PreU
