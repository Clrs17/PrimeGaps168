import Target168PreRowsPrice
/-! A single physical sign shell in rows §§3–5. Costs are fixed before
average. The hypotheses concern only the original windows, actual rows,
physical divisor bounds, coefficients and the literature inputs. -/
noncomputable section
open Finset
namespace PrimeGap37.PreMoving
open PreRows PreRegular PreShared PreHit
variable {N e g b D : ℕ} {ι : Type*} {V U C0 W M x R L T B P Q : ℝ}
  {I : Finset ι} {σ : ι → Sample g e}
  {ρ : ∀ i, UnitAt (modulus (σ i))}
  {τ : ∀ i, UnitAt (modulus (reverse (σ i)))}
  {j : Coherent} {α : ℕ → ℂ} {m : Fin N → ℕ}
set_option maxHeartbeats 2500000

def rowFee (L : ℝ) := 2*L^2*L

def shellFee (L T P Q M : ℝ) (D : ℕ) :=
  max (128*(rowFee L)^2) (max (P*L)
    (max (20480*L^3*T^3) (fee D (binFee M Q))))

theorem rowFee_nn (hL : 1 ≤ L) : 0 ≤ rowFee L := by
  have h := zero_le_one.trans hL
  unfold rowFee
  positivity

theorem shellFee_nn (L T P Q M : ℝ) (D : ℕ) : 0 ≤ shellFee L T P Q M D :=
  le_max_of_le_left (by positivity)

structure Inputs (I : Finset ι) (σ : ι → Sample g e)
    (ρ : ∀ i, UnitAt (modulus (σ i))) (τ : ∀ i, UnitAt (modulus (reverse (σ i))))
    (j : Coherent) (α : ℕ → ℂ) (m : Fin N → ℕ)
    (V U C0 W M x R L T B P Q : ℝ) (D : ℕ) : Prop where
  shell : Shell I σ ρ j V U C0 W D
  other : ∀ i ∈ I, leg (reverse (σ i)) (modulus (reverse (σ i))) j (τ i)
  sq : ∀ i ∈ I, Squarefree (σ i).v.val
  inj : Function.Injective m
  short : ∀ i, 0 < m i ∧ (m i:ℝ) ≤ 2*M
  coeff : ∀ i, ‖α (m i)‖ ≤ L
  hL : 1 ≤ L
  hB : 0 ≤ B
  hT : 0 ≤ T
  hP : 0 ≤ P
  hQ : 0 ≤ Q
  hU : 2*U ≤ x^R
  hW : 2*W ≤ x^R
  omega : omegaCap x R B L
  tau : ∀ i ∈ I, (((σ i).u.val*(σ i).c₀.natAbs).divisors.card:ℝ) ≤ T
  weil : PreFlat.WeilTwo
  fkm : PreFlat.FKM B
  prim : SYPrimitive x R 2 M P N
  sel : SY828 (interval m) M U Q

variable (a : Inputs I σ ρ τ j α m V U C0 W M x R L T B P Q D)
include a

theorem two_norms (b : ℕ) (hm : 0 < M) (i : ι) (hi : i ∈ I) :
    ExtVRows.rowNormSq (vector m σ ρ i) ≤ rowFee L*M ∧
    ExtVRows.rowNormSq (second b α m σ τ i) ≤ rowFee L*M := by
  have hn := short_count m a.inj hm a.short
  have hl := zero_le_one.trans a.hL
  have hb := a.hB
  have h9 : (9:ℝ) ≤ base B := by unfold base; linarith
  have hu := prime_cost a.omega (a.shell.sq i hi) ((a.shell.win i hi).u.trans a.hU)
    (dvd_refl _) (by norm_num) h9
  have hv := prime_cost a.omega (a.sq i hi) ((a.shell.win i hi).v.trans a.hU)
    (dvd_refl _) (by norm_num) h9
  have h2 : 1 ≤ L^2 := one_le_pow₀ a.hL
  refine ⟨(norm_X m (σ i) (ρ i) j a.weil (a.shell.row i hi) hn).trans ?_,
    (norm_Y b α m σ τ i j a.weil (a.other i hi) hn hl a.coeff).trans ?_⟩
  · apply mul_le_mul_of_nonneg_right _ hm.le
    exact mul_le_mul (le_mul_of_one_le_right (by norm_num) h2) hu (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hm.le

theorem diagonal_bound (b : ℕ) (k : Key) (i : Fin N) : ‖diag b g α m k i‖ ≤ rowFee L := by
  have hl := zero_le_one.trans a.hL
  exact (diag_bound b g α m k i hl a.coeff).trans
    (le_mul_of_one_le_left hl (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ a.hL)))

theorem flat_bound (hg : 0 < g) (he : 0 < e)
    (hv : 0 < V) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W) (hm : 0 < M) :
    part I σ (vector m σ ρ) true C0 (U/W) V U ≤
      shellFee L T P Q M D * flat M C0 U (U/W) := by
  have hl := zero_le_one.trans a.hL
  have h := PreFlat.flat_paid a.shell m a.inj (M := M) (by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact a.short i) hg he hv hu hc hw hm (by positivity : 0 ≤ L^3) a.hT a.hB a.weil a.fkm a.tau
    (fun k hk => (Nat.cast_le.mpr (gamma_price _ _)).trans (a.tau k.1 (PreFlat.inside hk).1))
    (fun k hk => flat_price a.hB hl a.omega _ _
      (a.shell.sq _ (PreFlat.inside hk).1) (a.shell.sq _ (PreFlat.inside hk).2.1)
      ((a.shell.win _ (PreFlat.inside hk).1).u.trans a.hU)
      ((a.shell.win _ (PreFlat.inside hk).2.1).u.trans a.hU))
  exact h.trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) (by unfold flat; positivity))

end PrimeGap37.PreMoving
end
