import Target168PreHighCard
import Target168PreHighLoss
/-! Fixed exponent precision before choosing the window. Each ordered
triple occurs only once, after the initial Fourier aggregation. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

theorem key_sum {Y : ℕ} (S : Finset Triple) (hs : ∀ t ∈ S, P t ≤ Y) :
    (∑ w ∈ S.image tag, keyPrice w) ≤ logCap Y^2 := by
  have h : S.image tag ⊆ (Icc 1 Y ×ˢ Icc 1 Y) := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    have h1 : b t ≤ P t := Nat.le_of_dvd (P_pos t) (Nat.prod_primeFactors_dvd _)
    have h2 : k t ≤ P t := (Nat.le_self_pow (by decide : 3 ≠ 0) (k t)).trans
      ((k_cube t).trans (hi_le t))
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨b_pos t,h1.trans (hs _ ht)⟩,
      mem_Icc.mpr ⟨k_pos t,h2.trans (hs _ ht)⟩⟩
  have h3 : (∑ n ∈ Icc 1 Y, 1/(n:ℝ)) ≤ logCap Y := by
    simpa [tau] using weighted_tau Y (Icc 1 Y) (Finset.Subset.refl _) 0
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by unfold keyPrice; positivity)).trans ?_
  rw [sum_product]
  simp only [keyPrice,← mul_sum,← sum_mul,← sq]
  exact pow_le_pow_left₀ (by positivity) h3 _

theorem fee_sum {Y : ℕ} {L : ℝ} (hl : 0 ≤ L) (S : Finset Triple)
    (hs : ∀ t ∈ S, P t ≤ Y) (hT : ∀ t ∈ S, tau (P t) ≤ L ∧ tau (b t ^ 5) ≤ L) :
    (∑ t ∈ S, fee t) ≤ L^3*logCap Y^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (key_sum S hs) (pow_nonneg hl 3))
  rw [mul_sum,← sum_fiberwise_of_maps_to (show ∀ t ∈ S, tag t ∈ S.image tag from
    fun t ht => mem_image_of_mem _ ht)]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  let T := S.filter (fun t => tag t = tag u)
  have h := given_tag T u (fun _ ht => (mem_filter.mp ht).2)
    (hT _ hu).2 (fun _ ht => (hT _ (mem_filter.mp ht).1).1)
  refine le_trans (b:=∑ _t ∈ T, keyPrice (tag u)) ?_ ?_
  · refine sum_le_sum fun t ht => ?_
    exact (fee_le t).trans_eq (congrArg keyPrice (mem_filter.mp ht).2)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h (by unfold keyPrice; positivity)

theorem fee_uniform (R : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ S : Finset Triple, (∀ t ∈ S, P t ≤ x^R) →
      (∑ t ∈ S, fee t) ≤ (x:ℝ)^ε := by
  have he' : 0 < ε/6 := by positivity
  filter_upwards [tau_cap R _ he',tau_cap (R*5) _ he',
    power_log (show ε/6*(3:ℕ) < ε by push_cast; linarith) ((1+(R:ℝ))^2) (by positivity) 2,
    eventually_gt_atTop 1] with x hτ hτ' hp hx
  intro S hs
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  have hpos : 0 < logCap x := by unfold logCap; positivity
  have h (t : Triple) (ht : t ∈ S) : b t ^ 5 ≤ x^(R*5) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.le_of_dvd (P_pos t)
      (show b t ∣ P t from Nat.prod_primeFactors_dvd _)).trans (hs _ ht)) _
  have hL : logCap (x^R) ≤ (1+R)*logCap x := by
    unfold logCap
    rw [Nat.cast_pow,Real.log_pow]; nlinarith [Nat.cast_nonneg (α:=ℝ) R]
  refine (fee_sum (by positivity : 0 ≤ (x:ℝ)^(ε/6)) S hs
    (fun t ht => ⟨hτ _ (hs _ ht),hτ' _ (h t ht)⟩)).trans ?_
  have hh := pow_le_pow_left₀ (show 0 ≤ logCap (x^R) by
    unfold logCap; exact add_nonneg zero_le_one (Real.log_natCast_nonneg _)) hL 2
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity),mul_pow]
  exact le_trans (le_of_eq (by ring)) hp

#print axioms key_sum
#print axioms fee_sum
#print axioms fee_uniform

end PrimeGap37.PreDiv
end

