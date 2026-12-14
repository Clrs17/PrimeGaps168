import Target168PreGram
/-! rows §3, z=0. Keep the 1 in 1+C/W even for a subunit H, and
count signed c₀ without replacing physical samples by equal powers. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreRows ExtVRows
variable {g e N : ℕ} {ι : Type*}
set_option maxHeartbeats 1600000

theorem pair_bound (x y : Fin N → ℂ) :
    pair x y ≤ rowNormSq x * rowNormSq y := by
  unfold pair dotProduct
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Pi.star_apply,norm_star]
  exact sum_mul_sq_le_sq_mul_sq univ (fun n => ‖x n‖) (fun n => ‖y n‖)

def diagonal (I : Finset ι) (σ : ι → Sample g e) (a : ι) : Finset ι :=
  (fiber I σ (group (σ a))).filter fun b => sameSlope (σ a) (σ b)

theorem diagonal_card (I : Finset ι) (σ : ι → Sample g e) (hσ : Set.InjOn σ I)
    (hg : 0 < g) (he : 0 < e) {C W : ℝ} (hC : 0 ≤ C) (hw : 0 < W)
    (hc : ∀ b ∈ I, (e:ℝ)*(σ b).c₀.natAbs ≤ 2*C)
    (a : ι) (ha : W ≤ ((σ a).s.val:ℝ)*g) :
    ((diagonal I σ a).card:ℝ) ≤ 4*(1+C/W) := by
  let d := (σ a).s.val * g / e
  let J := diagonal I σ a
  have hsub : J ⊆ I := fun b hb => (mem_filter.mp (mem_filter.mp hb).1).1
  have eq : (d:ℝ)*e = ((σ a).s.val:ℝ)*g := by exact_mod_cast Nat.div_mul_cancel (σ a).edvd
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have h := hit_count (σ a) hg he (J.image σ) ⌊2*C/e⌋₊ (by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    refine ⟨(mem_filter.mp (mem_filter.mp hi).1).2.symm,(mem_filter.mp hi).2,Nat.le_floor ?_⟩
    rw [le_div_iff₀ he',mul_comm]
    exact hc i (hsub hi))
  rw [card_image_of_injOn (hσ.mono hsub)] at h
  change J.card ≤ 2*(⌊2*C/e⌋₊ / d + 1) at h
  have hcap : ((⌊2*C/e⌋₊ / d : ℕ):ℝ) * d ≤ 2*C/e := by
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊2*C/e⌋₊ d :
      ((⌊2*C/e⌋₊ / d : ℕ):ℝ) * d ≤ (⌊2*C/e⌋₊:ℝ)) (Nat.floor_le (by positivity))
  rw [le_div_iff₀ he',mul_assoc,eq] at hcap
  have hbound : ((⌊2*C/e⌋₊ / d : ℕ):ℝ) ≤ 2*(C/W) := by
    rw [← mul_div_assoc,le_div_iff₀ hw]
    exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans hcap
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at h'
  change (J.card:ℝ) ≤ _
  linarith

theorem diagonal_total (I : Finset ι) (σ : ι → Sample g e) (X : ι → Fin N → ℂ)
    (hσ : Set.InjOn σ I) (hg : 0 < g) (he : 0 < e) {C W V U H C0 M B K : ℝ}
    (hC : 0 ≤ C) (hw : 0 < W) (hv : 0 < V) (hu : 0 < U) (hh : 0 < H)
    (hc0 : 0 < C0) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hc : ∀ b ∈ I, (e:ℝ)*(σ b).c₀.natAbs ≤ 2*C)
    (ha : ∀ a ∈ I, W ≤ ((σ a).s.val:ℝ)*g)
    (hi : (I.card:ℝ) ≤ K*V*U^2*C0)
    (hx : ∀ a ∈ I, rowNormSq (X a) ≤ B*M) :
    (∑ a ∈ I, ∑ b ∈ diagonal I σ a, pair (X a) (X b))/(V*U^2*C0^2*H^2) ≤
      4*K*B^2 * hit M C W C0 H := by
  let L := 4*(1+C/W)*((B*M)*(B*M))
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (b := ∑ _a ∈ I, L) ?_ ?_
  · refine sum_le_sum fun a h => ?_
    refine le_trans (b := ∑ _b ∈ diagonal I σ a, (B*M)*(B*M)) ?_ ?_
    · refine sum_le_sum fun b hb => (pair_bound _ _).trans ?_
      exact mul_le_mul (hx a h) (hx b (mem_filter.mp (mem_filter.mp hb).1).1)
        (rowNormSq_nonneg _) (by positivity)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (diagonal_card I σ hσ hg he hC hw hc a (ha a h))
        (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    have hl : 0 ≤ L := by unfold L; positivity
    refine (mul_le_mul_of_nonneg_right hi hl).trans_eq ?_
    unfold L hit
    field_simp

#print axioms pair_bound
#print axioms diagonal_card
#print axioms diagonal_total
end PrimeGap37.PreHit
end
