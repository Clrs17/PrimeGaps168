import Target168PreRowsPartition
/-! Exact normalization on PreHit.part false and the original projections. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreRegular
open PreRows
variable {g e N : ℕ} {ι : Type*}
set_option maxHeartbeats 2200000

theorem part_eq (I : Finset ι) (σ : ι → Sample g e) (m : Fin N → ℕ)
    (hm : Function.Injective m) (ρ : ∀ i, UnitAt (modulus (σ i))) (C0 H V U : ℝ) :
    PreHit.part I σ (fun i => X m (σ i) (ρ i)) false C0 H V U =
    sliceTotal (sectors I σ) (interval m) (left I σ) (right I σ)
      (cell I σ) (params σ ρ) V U C0 H := by
  let F := fun i : Ix ι => PreHit.pair (X m (σ i.1) (ρ i.1)) (X m (σ i.2) (ρ i.2))
  have hf : PreHit.part I σ (fun i => X m (σ i) (ρ i)) false C0 H V U =
      (∑ i ∈ regularSet I σ, F i)/normalizer V U C0 H := by
    simp only [PreHit.part,regularSet,F,normalizer,Bool.false_eq_true,ite_false,sum_sigma]
  have htag : ∀ i ∈ regularSet I σ, tag σ i ∈ sectors I σ :=
    fun i hi => mem_image_of_mem _ hi
  rw [hf,← sum_fiberwise_of_maps_to htag,sum_div,sliceTotal]
  apply sum_congr rfl
  intro d _
  have hmods : ∀ i ∈ block I σ d, mods σ i ∈ left I σ d ×ˢ right I σ d :=
    fun _ hi => mods_mem I σ hi
  change (∑ i ∈ block I σ d, F i)/normalizer V U C0 H = _
  rw [← sum_fiberwise_of_maps_to hmods,← div_div,paired]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro n _
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  exact point_pair m hm σ ρ (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2

theorem sectors_pos (I : Finset ι) (σ : ι → Sample g e) :
    ∀ d ∈ sectors I σ, 0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2 := by
  intro d hd
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  exact ⟨t_pos _ _,f_pos _,f_pos _⟩

theorem family_cap {V U C0 : ℝ} (I : Finset ι) (σ : ι → Sample g e)
    (hw : ∀ i ∈ I, PreHit.Window V U C0 (σ i)) (F : ℕ) :
    ∀ n ∈ family I σ F, F*n.val ≤ ⌊2*U⌋₊ := by
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  obtain ⟨hi,hf⟩ := mem_filter.mp hi
  rw [← hf,f_modulus]
  exact Nat.le_floor (hw i hi).u

theorem actual_gamma {V U C0 : ℝ} (I : Finset ι) (σ : ι → Sample g e)
    (hu : 0 < U) (hw : ∀ i ∈ I, PreHit.Window V U C0 (σ i)) :
    ∀ d ∈ sectors I σ, ∑ n ∈ left I σ d ×ˢ right I σ d,
      Real.sqrt (gamma d.2.1 d.2.2 n) ≤ (4*pSum (3/2))*U^2 := by
  intro d hd
  have hp := sectors_pos I σ d hd
  apply (gamma_sum hp.2.1 hp.2.2 (left I σ d) (right I σ d)
    (family_cap I σ hw _) (family_cap I σ hw _)).trans
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (show 0 ≤ 2*U by positivity)) 2)
    (pSum_nonneg (3/2))).trans_eq
  ring

end PrimeGap37.PreRegular
end
