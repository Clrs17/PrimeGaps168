import Target168PreTVRows

/-! Song--Yue 80:1685, target168_rough_continuous.md:78--82.
At the stage *before* the last square root, write d=(e,g),
g=d*t and e=d*e_s. The two outer powers are summable, and the
e_s sum costs at most 1+log N. -/
open Finset
noncomputable section
namespace PrimeGap37.PreTV
open ExtT ExtV

def pairCode (k : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d := k.2.gcd k.1
  (d, k.1/d, k.2/d)

theorem pairCode_injective : Function.Injective pairCode := by
  let decode : ℕ × ℕ × ℕ → ℕ × ℕ :=
    fun t => (t.1 * t.2.1, t.1 * t.2.2)
  have h : Function.LeftInverse decode pairCode := by
    rintro ⟨g,e⟩
    dsimp [decode,pairCode]
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact h.injective

def gCost (a : ℕ) : ℝ := (a : ℝ) ^ (-(5:ℝ)/3)
def geCost (k : ℕ × ℕ) : ℝ := gCost k.1 * ((k.2 / k.2.gcd k.1 : ℕ) : ℝ)⁻¹
def geBound (N : ℕ) : ℝ := (∑' n : ℕ, gCost n)^2 * (1 + Real.log N)

theorem gCost_nonneg (a : ℕ) : 0 ≤ gCost a :=
  Real.rpow_nonneg (Nat.cast_nonneg a) _

theorem geCost_nonneg (k : ℕ × ℕ) : 0 ≤ geCost k :=
  mul_nonneg (gCost_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem gCost_summable : Summable gCost := by
  unfold gCost
  exact Real.summable_nat_rpow.mpr (by norm_num)

theorem gCost_mul (a b : ℕ) : gCost (a*b) = gCost a * gCost b := by
  rw [gCost, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  rfl

theorem pairCode_mem {N : ℕ} {k : ℕ × ℕ}
    (hg : 0 < k.1) (he : 0 < k.2) (hb : k.1 ≤ N) (hc : k.2 ≤ N) :
    pairCode k ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N) := by
  have hd := Nat.gcd_pos_of_pos_left k.1 he
  have hu := Nat.le_of_dvd hg (Nat.gcd_dvd_right k.2 k.1)
  have hv := Nat.le_of_dvd he (Nat.gcd_dvd_left k.2 k.1)
  simp only [pairCode, mem_product, mem_Icc]
  exact ⟨⟨hd,hu.trans hb⟩, ⟨Nat.div_pos hu hd, (Nat.div_le_self _ _).trans hb⟩,
    ⟨Nat.div_pos hv hd, (Nat.div_le_self _ _).trans hc⟩⟩

theorem charge_rectangle (N : ℕ) :
    ∑ t ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N),
      gCost t.1 * (gCost t.2.1 * (t.2.2 : ℝ)⁻¹) ≤ geBound N := by
  have hh : ∑ j ∈ Icc 1 N, (j : ℝ)⁻¹ ≤ 1 + Real.log N := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log N
  have hs := gCost_summable.sum_le_tsum (Icc 1 N) (fun i _ => gCost_nonneg i)
  have hn : 0 ≤ ∑ j ∈ Icc 1 N, gCost j := sum_nonneg (fun j _ => gCost_nonneg j)
  have hi : 0 ≤ ∑ j ∈ Icc 1 N, (j : ℝ)⁻¹ :=
    sum_nonneg (fun j _ => inv_nonneg.mpr (Nat.cast_nonneg j))
  simp only [sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold geBound
  rw [← mul_assoc, ← sq]
  exact mul_le_mul (pow_le_pow_left₀ hn hs 2) hh hi (sq_nonneg _)

theorem charge_pairs (D : Finset (ℕ × ℕ)) (N : ℕ)
    (hD : ∀ k ∈ D, 0 < k.1 ∧ 0 < k.2 ∧ k.1 ≤ N ∧ k.2 ≤ N) :
    ∑ k ∈ D, geCost k ≤ geBound N := by
  let charge (t : ℕ × ℕ × ℕ) := gCost t.1 * (gCost t.2.1 * (t.2.2 : ℝ)⁻¹)
  have hsub : D.image pairCode ⊆ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    obtain ⟨hg,he,hb,hc⟩ := hD k hk
    exact pairCode_mem hg he hb hc
  calc
    _ = ∑ t ∈ D.image pairCode, charge t := by
      rw [sum_image pairCode_injective.injOn]
      apply sum_congr rfl
      intro k _
      dsimp only [charge, pairCode, geCost]
      rw [← mul_assoc, ← gCost_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ ≤ ∑ t ∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N), charge t := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro t _ _
      exact mul_nonneg (gCost_nonneg _) (mul_nonneg (gCost_nonneg _)
        (inv_nonneg.mpr (Nat.cast_nonneg _)))
    _ ≤ geBound N := charge_rectangle N

/-- The multiplicity of every pair is counted on the original index set.
K is a bound to be verified for those indices, not a presumed unit multiplicity. -/
theorem charge_fibers {ι : Type*} (I : Finset ι) (key : ι → ℕ × ℕ) (N : ℕ) {K : ℝ}
    (hK : 0 ≤ K)
    (hD : ∀ i ∈ I, 0 < (key i).1 ∧ 0 < (key i).2 ∧ (key i).1 ≤ N ∧ (key i).2 ≤ N)
    (hcount : ∀ k ∈ I.image key, ((I.filter (fun i => key i = k)).card : ℝ) ≤ K) :
    ∑ i ∈ I, geCost (key i) ≤ K * geBound N := by
  calc
    _ = ∑ k ∈ I.image key, ∑ i ∈ I, if key i = k then geCost k else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      simp [mem_image_of_mem key hi]
    _ ≤ ∑ k ∈ I.image key, K * geCost k := by
      apply sum_le_sum
      intro k hk
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcount k hk) (geCost_nonneg k)
    _ ≤ K * geBound N := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hK
      apply charge_pairs
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact hD i hi

end PrimeGap37.PreTV
end
