import Target168PreRowsRaw
/-! Sum over all the actual gcd and sign possibilities. No direction or
collision assumption is left in the resulting 3/2 norm estimate. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreRegular
open PreRows
variable {g e : ℕ} {V U C0 W : ℝ} {K : ℕ}
  {n : ℕ+ × ℕ+} {j : ∀ p : ℕ, (ZMod p)ˣ} {d : Sector} {ι : Type*}
set_option maxHeartbeats 2500000

def dirK (K : ℕ) := (16:ℝ)*K^3*sliceK K

theorem dirK_nonneg (K : ℕ) : 0 ≤ dirK K := by unfold dirK sliceK; positivity

theorem regular_norm (I : Finset ι) (x y : ι → Sample g e) (ρ : ι → Both n)
    (hg : 0 < g) (he : 0 < e) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W)
    (hh : ∀ i ∈ I, Regular V U C0 W K d n j (ρ i) (x i) (y i))
    (hinj : Set.InjOn (fun i => (x i,y i)) I) :
    norm32 I ρ ≤ dirK K * ((C0/d.1)^2*(U^2/W))^(2/3 : ℝ) *
      (directionFactor (C0/d.1) (e*(d.2.1 * (d.2.2:ℝ))) U W)^(1/3 : ℝ) *
      (gamma d.2.1 d.2.2 n:ℝ)^(1/3 : ℝ) := by
  let P := fun i => parts (x i) (y i)
  let B := sliceK K * ((C0/d.1)^2*(U^2/W))^(2/3 : ℝ) *
    (directionFactor (C0/d.1) (e*(d.2.1 * (d.2.2:ℝ))) U W)^(1/3 : ℝ) *
    (gamma d.2.1 d.2.2 n:ℝ)^(1/3 : ℝ)
  have hB : 0 ≤ B := by unfold B sliceK directionFactor; positivity
  apply (norm32_split I ρ P).trans
  calc
    _ ≤ ∑ _ ∈ I.image P, B := by
      apply sum_le_sum
      intro p hp
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
      have h := hh k hk
      have hframe : ∀ i ∈ I.filter (fun i => P i = P k),
          Frame V U C0 W K (x k) (y k) (x i) (y i) := by
        intro i hi
        exact (hh i (mem_filter.mp hi).1).frame h hg he (mem_filter.mp hi).2
      have h' := physical_norm _ x y ρ (j := j) hg he hu hc hw h.lowerX h.lowerY hframe
        (hinj.mono (filter_subset _ _))
        (fun i hi => ⟨(hh i (mem_filter.mp hi).1).left,(hh i (mem_filter.mp hi).1).right⟩)
      rwa [h.ht,h.hf,h.hf',h.gam] at h'
    _ ≤ _ := by
      have hn : (((I.image P).card:ℕ):ℝ) ≤ 16*(K:ℝ)^3 := by
        exact_mod_cast parts_count I x y ρ hh
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hn hB).trans_eq (by unfold B dirK; ring)

end PrimeGap37.PreRegular
end

