import Target168PreRowsRay
/-! Fixed-denominator and fixed-direction multiplicities at 80:1638. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A z gamma)
variable {g e : ℕ} {V U C0 W : ℝ} {K : ℕ} {a b : Sample g e} {ι : Type*}
set_option maxHeartbeats 1800000

theorem ray_fixed (I : Finset ι) (x y : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (ha : U ≤ 2*a.u.val)
    (hh : ∀ i ∈ I, Frame V U C0 W K a b (x i) (y i))
    (hinj : Set.InjOn (fun i => (x i,y i)) I)
    (hfix : ∀ i ∈ I, ∀ j ∈ I, denom (x i) (y i) = denom (x j) (y j))
    (hray : ∀ i ∈ I, ∀ j ∈ I, ray (x i) (y i) = ray (x j) (y j)) :
    I.card ≤ K*K*(5*gamma a b) := by
  by_cases hn : I.Nonempty
  · obtain ⟨j,hj⟩ := hn
    let S := (denom (x j) (y j)).divisors
    let T := (direct (x j) (y j)).natAbs.divisors
    let L := range 5 ×ˢ range (gamma a b)
    let code := fun i => (ac (x i) (y i),(z (x i) (y i)).natAbs,lift (x i) (y i))
    have hnum : ∀ i ∈ I, ∀ k ∈ I, (direct (x i) (y i)).natAbs = (direct (x k) (y k)).natAbs := by
      intro i hi k hk
      have h := (ray_iff _ _ _ _).mp (hray i hi k hk)
      rw [hfix i hi k hk] at h
      exact Nat.eq_of_mul_eq_mul_right (denom_pos _ _) h
    have hm : ∀ i ∈ I, code i ∈ S ×ˢ (T ×ˢ L) := by
      intro i hi
      have hs : ac (x i) (y i) ∈ S := by
        unfold S
        rw [← hfix i hi j hj]
        exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(denom_pos _ _).ne'⟩
      have ht : (z (x i) (y i)).natAbs ∈ T := by
        unfold T
        rw [← hnum i hi j hj]
        apply Nat.mem_divisors.mpr
        exact ⟨by rw [direct,Int.natAbs_mul]; exact dvd_mul_left _ _,
          (Int.natAbs_pos.mpr ((hh i hi).direct_ne hg he)).ne'⟩
      exact mem_product.mpr ⟨hs,mem_product.mpr ⟨ht,(hh i hi).lift_mem ha⟩⟩
    have inj : Set.InjOn code I := by
      intro i hi k hk hx
      simp only [code,Prod.mk.injEq] at hx
      exact hinj hi hk ((hh i hi).recover_direct (hh k hk) hg he (hfix i hi k hk)
        (hnum i hi k hk) hx.1 hx.2.1 hx.2.2)
    apply (card_le_card_of_injOn code (fun _ h => hm _ h) inj).trans
    unfold L
    rw [card_product,card_product,card_product,card_range,card_range,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hh j hj).cap3 (hh j hj).cap2)
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

theorem ray_count (I : Finset ι) (x y : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (hc : 0 < C0) (ha : U ≤ 2*a.u.val)
    (hh : ∀ i ∈ I, Frame V U C0 W K a b (x i) (y i))
    (hinj : Set.InjOn (fun i => (x i,y i)) I)
    {j : ι} (hj : j ∈ I) (hray : ∀ i ∈ I, ray (x j) (y j) = ray (x i) (y i)) :
    I.card ≤ 20*K^2*gamma a b*charge (x j) (y j) := by
  let P := fun i => denom (x i) (y i)
  rw [card_eq_sum_card_fiberwise (f := P) (t := I.image P) (fun i hi => mem_image_of_mem P hi)]
  calc
    _ ≤ ∑ _ ∈ I.image P, K*K*(5*gamma a b) := by
      apply sum_le_sum
      intro d _
      apply ray_fixed (a := a) (b := b) (V := V) (C0 := C0) (W := W) _ x y hg he ha
        (fun i hi => hh i (mem_filter.mp hi).1) (hinj.mono (filter_subset _ _))
      · exact fun _ hi _ hk => (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm
      · exact fun i hi k hk =>
          (hray i (mem_filter.mp hi).1).symm.trans (hray k (mem_filter.mp hk).1)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (ray_den_count I x y hg he hc hh hj hray)).trans_eq (by ring)

end PrimeGap37.PreRegular
end
