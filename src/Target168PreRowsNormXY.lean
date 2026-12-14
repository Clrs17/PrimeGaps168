import Target168PreFlatFixed
import Target168PreRowsWActual
/-! The two original moving vectors. The second swaps u,v and takes
frequency −c₀ as in the conjugate leg of 182 (crt). -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreMoving
open PreRows PreRegular PreShared PreHit
variable {N e g : ℕ} {ι : Type*} {U V M B : ℝ}
set_option maxHeartbeats 2100000

def reverse (a : Sample g e) : Sample g e :=
  ⟨a.s,a.v,a.u,-a.c₀,neg_ne_zero.mpr a.nonzero,a.sq,a.edvd,
    by rw [Int.natAbs_neg]; exact a.primitive,a.coprimeV,a.coprimeU,a.coprimeUV.symm⟩

def diag (b g : ℕ) (α : ℕ → ℂ) (m : Fin N → ℕ) (k : Key) (i : Fin N) :=
  if Nat.Coprime (m i) (b*(k.1*g)) then α (m i) else 0

def vector (m : Fin N → ℕ) (σ : ι → Sample g e)
    (ρ : ∀ i, UnitAt (modulus (σ i))) (i : ι) := X m (σ i) (ρ i)

def second (b : ℕ) (α : ℕ → ℂ) (m : Fin N → ℕ) (σ : ι → Sample g e)
    (τ : ∀ i, UnitAt (modulus (reverse (σ i)))) (i : ι) :=
  scaleX (diag b g α m (group (σ i))) (vector m (reverse ∘ σ) τ) i

theorem diag_bound (b g : ℕ) (α : ℕ → ℂ) (m : Fin N → ℕ) (k : Key) (i : Fin N)
    (hb : 0 ≤ B) (hα : ∀ i, ‖α (m i)‖ ≤ B) : ‖diag b g α m k i‖ ≤ B := by
  rw [diag]
  split
  · exact hα _
  · rwa [norm_zero]

theorem term_X (m : Fin N → ℕ) (a : Sample g e) (ρ : UnitAt (modulus a))
    (j : Coherent) (hw : PreFlat.WeilTwo) (hl : leg a (modulus a) j ρ)
    (i : Fin N) : ‖X m a ρ i‖^2 ≤ (9:ℝ)^a.u.val.primeFactors.card := by
  have ht : ‖PreFlat.front a (m i)‖^2 ≤ 1 := by
    have hf : 1 ≤ (f a:ℝ) := by exact_mod_cast f_pos a
    rw [PreFlat.front]
    split
    · rw [mul_one,scalar_norm]
      exact div_le_one_of_le₀ (one_le_pow₀ hf) (by positivity)
    · simp
  rw [← PreFlat.at_sample m a j ρ hl]
  simp only [PreFlat.stretched,norm_mul,norm_prod,mul_pow,← prod_pow]
  apply le_trans (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [one_mul,← prod_const]
  apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro p hp
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact (pow_le_pow_left₀ (norm_nonneg _) (PreFlat.entry_bound hw _ _ _ _) 2).trans_eq
    (by norm_num)

theorem short_count (m : Fin N → ℕ) (hmi : Function.Injective m)
    (hm : 0 < M) (h : ∀ i, 0 < m i ∧ (m i:ℝ) ≤ 2*M) : (N:ℝ) ≤ 2*M := by
  have hs : (univ.image m) ⊆ seg M := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨(h i).1,Nat.le_floor (h i).2⟩
  have h' := (Nat.cast_le.mpr (card_le_card hs)).trans (seg_card hm.le)
  rwa [card_image_of_injOn hmi.injOn,card_univ,Fintype.card_fin] at h'

theorem norm_X (m : Fin N → ℕ) (a : Sample g e) (ρ : UnitAt (modulus a))
    (j : Coherent) (hw : PreFlat.WeilTwo) (hl : leg a (modulus a) j ρ)
    (hn : (N:ℝ) ≤ 2*M) :
    ExtVRows.rowNormSq (X m a ρ) ≤ 2*9^a.u.val.primeFactors.card*M := by
  apply (sum_le_sum (fun i _ => term_X m a ρ j hw hl i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)

theorem norm_Y (b : ℕ) (α : ℕ → ℂ) (m : Fin N → ℕ) (σ : ι → Sample g e)
    (τ : ∀ i, UnitAt (modulus (reverse (σ i)))) (i : ι)
    (j : Coherent) (hw : PreFlat.WeilTwo)
    (hl : leg (reverse (σ i)) (modulus (reverse (σ i))) j (τ i))
    (hn : (N:ℝ) ≤ 2*M) (hb : 0 ≤ B) (hα : ∀ i, ‖α (m i)‖ ≤ B) :
    ExtVRows.rowNormSq (second b α m σ τ i) ≤
      (2*B^2*9^(σ i).v.val.primeFactors.card)*M := by
  apply (scaled_row (X := X m (reverse (σ i)) (τ i))
    (fun k => diag_bound b g α m (group (σ i)) k hb hα)).trans
  apply (mul_le_mul_of_nonneg_left (norm_X m _ _ j hw hl hn) (sq_nonneg B)).trans_eq
  simp only [reverse]
  ring

end PrimeGap37.PreMoving
end

