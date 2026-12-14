import Target168PreRowsGamma

/-! Sum the mutually indexed nonzero gcd sectors from
target168_periodfront_rows.md:64--75. T is a set of triples (t,f,f').
Every witness at fixed t,f,f' belongs to the corresponding J, rather than
being identified with its parameter vector. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows
abbrev Sector := ℕ × ℕ × ℕ

def sectorCost (d : Sector) :=
  (d.1:ℝ)^(-(4:ℝ)/3) * ((d.2.1:ℝ)*d.2.2)^(-(7:ℝ)/3)

theorem pSum_nonneg (p : ℝ) : 0 ≤ pSum p :=
  tsum_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem sector_nonneg (d : Sector) : 0 ≤ sectorCost d := by unfold sectorCost; positivity

theorem sum_cost (T : Finset Sector) :
    ∑ d ∈ T, sectorCost d ≤ pSum (4/3) * (pSum (7/3))^2 := by
  let t := T.image Prod.fst
  let f := T.image (fun d => d.2.1)
  let f' := T.image (fun d => d.2.2)
  have hs : T ⊆ t ×ˢ (f ×ˢ f') := by
    intro d hd
    exact mem_product.mpr ⟨mem_image_of_mem _ hd,
      mem_product.mpr ⟨mem_image_of_mem (fun d : Sector => d.2.1) hd,
        mem_image_of_mem (fun d : Sector => d.2.2) hd⟩⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => sector_nonneg d)).trans
  simp only [sum_product, sectorCost, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    ← mul_sum, ← sum_mul, neg_div]
  rw [sq]
  have h4 := pSum_bound (show (1:ℝ) < 4/3 by norm_num) t
  have h7 := pSum_bound (show (1:ℝ) < 7/3 by norm_num) f
  have h7' := pSum_bound (show (1:ℝ) < 7/3 by norm_num) f'
  exact mul_le_mul h4 (mul_le_mul h7 h7' (by positivity) (pSum_nonneg _))
    (by positivity) (pSum_nonneg _)

def sliceTotal {ι : Type*} (T : Finset Sector) (I : Finset ℕ)
    (A B : Sector → Finset ℕ+) (J : Sector → ℕ+ × ℕ+ → Finset ι)
    (z : Sector → ∀ a, ι → Both a) (V U C0 H : ℝ) :=
  ∑ d ∈ T, paired I d.2.1 d.2.2 (A d) (B d) (J d) (z d) /
    (((d.2.1:ℝ)*d.2.2)^3 * normalizer V U C0 H)

theorem sum_slices {ι : Type*} (T : Finset Sector) (I : Finset ℕ)
    (A B : Sector → Finset ℕ+) (J : Sector → ℕ+ × ℕ+ → Finset ι)
    (z : Sector → ∀ a, ι → Both a)
    {C0 V U W M b g E δ H Z K Kγ Kdir : ℝ}
    (hc : 0 < C0) (hv : 0 < V) (hu : 0 < U) (hw : 0 < W) (hm : 0 < M)
    (hb : 0 < b) (hg : 0 < g) (he : 0 < E) (hd : 0 < δ) (hh : 0 < H)
    (hz : Z = U^2/W) (hvz : V*H^2 = Z/g)
    (hk : 0 ≤ K) (hγ : 0 ≤ Kγ) (hdir : 0 ≤ Kdir)
    (hpos : ∀ d ∈ T, 0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2)
    (hn : ∀ d ∈ T, ∀ a ∈ A d ×ˢ B d, norm32 (J d a) (z d a) ≤
      Kdir * ((C0/d.1)^2*Z)^(2/3 : ℝ) *
      (directionFactor (C0/d.1) (E*((d.2.1:ℝ)*d.2.2)) U W)^(1/3 : ℝ) *
        (gamma d.2.1 d.2.2 a : ℝ)^(1/3 : ℝ))
    (hgamma : ∀ d ∈ T, ∑ a ∈ A d ×ˢ B d, Real.sqrt (gamma d.2.1 d.2.2 a) ≤ Kγ*U^2)
    (hsel : ∀ d ∈ T, Real.sqrt (selectedMoment I (A d) * selectedMoment I (B d)) ≤
      K*((d.2.1:ℝ)*d.2.2)*baseMoment U M (b*g*δ*M^(-(6:ℝ)/7))) :
    sliceTotal T I A B J z V U C0 H ≤
      Kdir * (Kγ^(2/3 : ℝ)*K^(1/3 : ℝ)) * (pSum (4/3) * (pSum (7/3))^2) *
        regular M C0 U W b g E δ := by
  have hreg : 0 ≤ regular M C0 U W b g E δ := by unfold regular; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_cost T)
      (show 0 ≤ Kdir * (Kγ^(2/3 : ℝ)*K^(1/3 : ℝ)) by positivity)) hreg)
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro d hd'
  obtain ⟨ht,hf,hf'⟩ := hpos d hd'
  have ht₁ : (1:ℝ) ≤ d.1 := by exact_mod_cast ht
  have hf₁ : (1:ℝ) ≤ (d.2.1:ℝ)*d.2.2 := by exact_mod_cast (Nat.mul_pos hf hf')
  apply (fixed_slice I d.2.1 d.2.2 (A d) (B d) (J d) (z d)
    hc hv hu hw hm hb hg he hd hh hz hvz ht₁ hf₁ rfl hk hγ hdir
    (hn d hd') (hgamma d hd') (hsel d hd')).trans_eq
  unfold sectorCost
  ring

end PrimeGap37.PreRows
end
