import Target168PreRowsUniform
import Target168PreRowsSize
/-! The source windows and masks supply all cap hypotheses. The divisors
are bounded at y = x·2^n, while the literature inputs retain x. -/
noncomputable section
open Finset
namespace PrimeGap37.PreMoving
open PreRows PreRegular PreShared PreHit
variable {N e g : ℕ} {ι : Type*} {V U C0 W M x R L B P Q : ℝ}
  {I : Finset ι} {σ : ι → Sample g e}
  {ρ : ∀ i, UnitAt (modulus (σ i))}
  {τ : ∀ i, UnitAt (modulus (reverse (σ i)))}
  {j : Coherent} {α : ℕ → ℂ} {m : Fin N → ℕ}
set_option maxHeartbeats 2200000

structure PhysicalRows (I : Finset ι) (σ : ι → Sample g e)
    (ρ : ∀ i, UnitAt (modulus (σ i))) (τ : ∀ i, UnitAt (modulus (reverse (σ i))))
    (j : Coherent) (α : ℕ → ℂ) (m : Fin N → ℕ)
    (V U C0 W M x R L B P Q : ℝ) : Prop where
  inj : Set.InjOn σ I
  win : ∀ i ∈ I, Window V U C0 (σ i)
  lu : ∀ i ∈ I, U ≤ 2*(σ i).u.val
  wc : ∀ i ∈ I, W ≤ ((σ i).s.val:ℝ)*g
  lc : ∀ i ∈ I, C0 ≤ ((σ i).c₀.natAbs:ℝ)
  sq : ∀ i ∈ I, Squarefree (σ i).u.val
  sq' : ∀ i ∈ I, Squarefree (σ i).v.val
  sign : ∀ i ∈ I, ∀ k ∈ I, sameSign (σ i) (σ k)
  row : ∀ i ∈ I, leg (σ i) (modulus (σ i)) j (ρ i)
  other : ∀ i ∈ I, leg (reverse (σ i)) (modulus (reverse (σ i))) j (τ i)
  labels : Function.Injective m
  short : ∀ i, 0 < m i ∧ (m i:ℝ) ≤ 2*M
  coeff : ∀ i, ‖α (m i)‖ ≤ L
  hB : 0 ≤ B
  hP : 0 ≤ P
  hQ : 0 ≤ Q
  weil : PreFlat.WeilTwo
  fkm : PreFlat.FKM B
  prim : SYPrimitive x R 2 M P N
  sel : SY828 (interval m) M U Q

theorem physical_inputs (a : PhysicalRows I σ ρ τ j α m V U C0 W M x R L B P Q)
    (hg : 0 < g) (he : 0 < e) (hR : 0 < R) (hx : 1 ≤ x)
    {y : ℕ} (hy : x ≤ y) {t : ℝ} (ht : 1 ≤ t) (hL : L ≤ t)
    (hu : 2*U ≤ x^R) (hw : 2*W ≤ x^R) (hu' : 2*U ≤ (y:ℝ)^6)
    (hc : 2*C0 ≤ (y:ℝ)^6) (h : Uniform y R B t (y^24)) :
    Inputs I σ ρ τ j α m V U C0 W M x R t t B P Q ⌊t⌋₊ := by
  have h1 : 1 ≤ y := by exact_mod_cast hx.trans hy
  have hsize (i : ι) (hi : i ∈ I) : Small y (σ i) :=
    sample_size _ (a.win i hi) hu' hc
  refine ⟨⟨a.inj,a.win,a.lu,a.wc,a.lc,a.sq,a.sign,a.row,?_⟩,a.other,a.sq',a.labels,a.short,
    fun i => (a.coeff i).trans hL,ht,a.hB,zero_le_one.trans ht,a.hP,a.hQ,hu,hw,?_,?_,
    a.weil,a.fkm,a.prim,a.sel⟩
  · intro i hi
    obtain ⟨hi,hk,hs,_⟩ := mem_regular.mp hi
    obtain ⟨d₁,d₂,d₃,d₄⟩ := size_pair _ _ hg he hs (a.sign _ hi _ hk) h1 (hsize _ hi) (hsize _ hk)
    exact ⟨Nat.le_floor (h.tau _ d₁),Nat.le_floor (h.tau _ d₂),
      Nat.le_floor (h.tau _ d₃),Nat.le_floor (h.tau _ d₄)⟩
  · exact fun n hs hn => h.omega _ hs (hn.trans (Real.rpow_le_rpow (zero_le_one.trans hx) hy hR.le))
  · exact fun i hi => h.tau _ ((prod_size (hsize _ hi).1 (hsize _ hi).2.2).trans
      (pow_le_pow_right₀ h1 (by decide)))

end PrimeGap37.PreMoving
end
