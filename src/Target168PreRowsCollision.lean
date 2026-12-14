import Target168PreRowsLevel
/-! Cauchy over reduced directions at 80:1638. Keep the raw gcd weight
for each generating sample. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A z gamma)
variable {g e : ℕ} {V U C0 W : ℝ} {K : ℕ} {a b : Sample g e} {ι : Type*}
set_option maxHeartbeats 1800000

theorem directions_count (I : Finset ι) (x y : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W)
    (ha : U ≤ 2*a.u.val) (hb : U ≤ 2*b.u.val)
    (hh : ∀ i ∈ I, Frame V U C0 W K a b (x i) (y i))
    (hres : ∀ i ∈ I, ∀ j ∈ I, readDir (x i) (y i) (q a b) = readDir (x j) (y j) (q a b)) :
    ((I.image (fun i => ray (x i) (y i))).card:ℝ) ≤
      4096*directionFactor (C0/t a b) (e*(f a * (f b:ℝ))) U W := by
  let P := fun i => ray (x i) (y i)
  have hs : (I:Set ι).SurjOn P (I.image P) := by
    rw [coe_image]
    exact Set.surjOn_image P _
  obtain ⟨J,sub,inj,im⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  change ((I.image P).card:ℝ) ≤ _
  rw [← im,card_image_of_injOn inj]
  have hcard := slice_card J a b x y hg he hu hc hw ha hb
    (fun i hi => (hh i (sub hi)).toRect)
    (fun i hi j hj => hres i (sub hi) j (sub hj))
    (fun i hi j hj => (hh i (sub hi)).dsign_pair (hh j (sub hj)))
    (fun _ hi _ hj h => inj hi hj ((ray_iff _ _ _ _).mpr h))
  have hr : (1:ℝ) ≤ r0 a b := by exact_mod_cast r0_pos a b
  apply hcard.trans
  unfold directionFactor
  calc
    _ ≤ 1+4096*(C0/t a b)^3*e*U*(f a*(f b:ℝ))/(W^2*1) := by gcongr
    _ ≤ _ := by rw [mul_one]; apply le_of_sub_nonneg; ring_nf; norm_num

theorem same_residue (I : Finset ι) (x y : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W)
    (ha : U ≤ 2*a.u.val) (hb : U ≤ 2*b.u.val)
    (hh : ∀ i ∈ I, Frame V U C0 W K a b (x i) (y i))
    (hinj : Set.InjOn (fun i => (x i,y i)) I)
    (hres : ∀ i ∈ I, ∀ j ∈ I, readDir (x i) (y i) (q a b) = readDir (x j) (y j) (q a b)) :
    (I.card:ℝ)^2 ≤
      4096*directionFactor (C0/t a b) (e*(f a * (f b:ℝ))) U W *
      (20 * K^2 * gamma a b * ∑ i ∈ I, (charge (x i) (y i):ℝ)) := by
  let P := fun i => ray (x i) (y i)
  let S := I.image P
  let J := fun d => I.filter (fun i => P i = d)
  let c := fun d => ((J d).card:ℝ)
  have hp : ∀ i ∈ I, P i ∈ S := fun i hi => mem_image_of_mem P hi
  have hsum : (I.card:ℝ) = ∑ d ∈ S, c d := by
    unfold c J
    exact_mod_cast card_eq_sum_card_fiberwise hp
  have hS := directions_count I x y hg he hu hc hw ha hb hh hres
  have hSq : ∑ d ∈ S, c d ^ 2 ≤
       20 * K^2 * gamma a b * ∑ i ∈ I, (charge (x i) (y i):ℝ) := by
    rw [← sum_fiberwise_of_maps_to hp,mul_sum]
    apply sum_le_sum
    intro d _
    have heq : c d^2 = ∑ _ ∈ J d, c d := by rw [sum_const,nsmul_eq_mul,sq]
    rw [heq,mul_sum]
    apply sum_le_sum
    intro i hi
    have h := ray_count (J d) x y hg he hc ha (fun k hk => hh k (mem_filter.mp hk).1)
      (hinj.mono (filter_subset _ _)) hi
      (fun _ hk => (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
    unfold c
    exact_mod_cast h
  rw [hsum]
  apply (sq_sum_le_card_mul_sum_sq (s := S) (f := c)).trans
  exact mul_le_mul hS hSq (sum_nonneg (fun _ _ => sq_nonneg _)) ((Nat.cast_nonneg _).trans hS)

theorem second_count (I : Finset ι) (x y : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W)
    (ha : U ≤ 2*a.u.val) (hb : U ≤ 2*b.u.val)
    (hh : ∀ i ∈ I, Frame V U C0 W K a b (x i) (y i))
    (hinj : Set.InjOn (fun i => (x i,y i)) I) :
    collisions I (fun i => readDir (x i) (y i) (q a b)) ≤
      13107200 * K^4 * ((C0/t a b)^2 * (U^2/W)) * gamma a b *
        directionFactor (C0/t a b) (e*(f a * (f b:ℝ))) U W := by
  let P := fun i => readDir (x i) (y i) (q a b)
  let R := directionFactor (C0/t a b) (e*(f a * (f b:ℝ))) U W
  have hr : 0 ≤ R := by unfold R directionFactor; positivity
  calc
    _ ≤ 4096 * R * (20 * K^2 * gamma a b * ∑ i ∈ I, (charge (x i) (y i):ℝ)) := by
      unfold collisions
      rw [← sum_fiberwise_of_maps_to (g := P) (t := univ) (fun i _ => mem_univ (P i)),
        mul_sum,mul_sum]
      apply sum_le_sum
      intro d _
      apply same_residue _ x y hg he hu hc hw ha hb (fun i hi => hh i (mem_filter.mp hi).1)
        (hinj.mono (filter_subset _ _))
      exact fun _ hi _ hk => (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm
    _ ≤ 4096 * R * (20 * K^2 * gamma a b * (160 * K^2 * ((C0/t a b)^2 * (U^2/W)))) := by
      have h := weight_count I x y hg he hw hc ha hh hinj
      gcongr
    _ = _ := by unfold R; ring

end PrimeGap37.PreRegular
end
