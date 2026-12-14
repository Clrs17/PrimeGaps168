import Target168PreRowsCode
/-! First count and total weighted count at 80:1638.
The only outside summation lemma is ExtS.ell_sum_pos with positive |z|.
No zero term is inserted when the upper endpoint is smaller than one. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A z gamma)
variable {g e : ℕ} {V U C0 W : ℝ} {K : ℕ} {a b : Sample g e} {ι : Type*}
set_option maxHeartbeats 2000000

def charge (x y : Sample g e) := Nat.gcd (z x y).natAbs (denom x y)
def denAt (a b : Sample g e) (d : ℕ × ℕ) := d.1 / r a b * (d.2 / r b a)

theorem den_eq {x y : Sample g e} (s : Frame V U C0 W K a b x y) :
    denom x y = denAt a b (pair x y) := by
  rw [denom,ac,ac,s.r1,s.r2]
  rfl

theorem pair_count (I : Finset ι) (x y : ι → Sample g e) (hc : 0 < C0)
    (hh : ∀ i ∈ I, Frame V U C0 W K a b (x i) (y i)) :
    ((I.image (fun i => pair (x i) (y i))).card:ℝ) ≤ 4*(C0/t a b)^2 := by
  let S := PreHit.seg (C0/t a b)
  have hs : I.image (fun i => pair (x i) (y i)) ⊆ S ×ˢ S := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have hp := (hh i hi).coeff_le
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨coeff_pos _ _,Nat.le_floor hp.1⟩,
      mem_Icc.mpr ⟨coeff_pos _ _,Nat.le_floor hp.2⟩⟩
  have h := PreHit.seg_card (show 0 ≤ C0/t a b by positivity)
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [card_product,Nat.cast_mul]
  exact (mul_le_mul h h (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)

theorem charge_pos (x y : Sample g e) : 0 < charge x y :=
  Nat.gcd_pos_of_pos_right _ (denom_pos x y)

theorem weight_fixed (I : Finset ι) (x y : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (hw : 0 < W) (ha : U ≤ 2*a.u.val)
    (hh : ∀ i ∈ I, Frame V U C0 W K a b (x i) (y i))
    (hinj : Set.InjOn (fun i => (x i,y i)) I)
    (hfix : ∀ i ∈ I, ∀ j ∈ I, pair (x i) (y i) = pair (x j) (y j)) :
    ∑ i ∈ I, (charge (x i) (y i):ℝ) ≤ 40 * K^2 * (U^2/W) := by
  by_cases hn : I.Nonempty
  · obtain ⟨j,hj⟩ := hn
    let d := denom (x j) (y j)
    let Y := (numerator (x j) (y j)).natAbs.divisors
    let L := range 5 ×ˢ range (gamma a b)
    let B := 8*(U^2/W)/gamma a b
    let Z := Icc 1 ⌊B⌋₊
    let code := fun i => ((z (x i) (y i)).natAbs,wd (x i),lift (x i) (y i))
    have maps : ∀ i ∈ I, code i ∈ Z ×ˢ (Y ×ˢ L) := by
      intro i hi
      have h := hh i hi
      have hz := z_bound _ _ hg he h.hs h.hx h.hy hw h.hw
      rw [h.hγ] at hz
      have hd := h.wd_mem hg he
      rw [hfix i hi j hj,← (hh j hj).num_at] at hd
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr h.zne,Nat.le_floor hz⟩,
        mem_product.mpr ⟨hd,h.lift_mem ha⟩⟩
    have inj : Set.InjOn code I := by
      intro i hi k hk heq
      simp only [code,Prod.mk.injEq] at heq
      exact hinj hi hk ((hh i hi).recover (hh k hk) hg he (hfix i hi k hk)
        heq.2.1 heq.1 heq.2.2)
    let F := fun r : ℕ × ℕ × ℕ × ℕ => (Nat.gcd d r.1:ℝ)
    have hγ := PreHit.gam_pos a b
    have hb : 0 ≤ B := by unfold B; positivity
    have hp := ExtS.ell_sum_pos (L := ⌊B⌋₊) (S := Z) (denom_pos (x j) (y j))
      (fun _ h => mem_Icc.mp h)
    have hzsum : ∑ z ∈ Z, (Nat.gcd d z:ℝ) ≤ B * K :=
      hp.trans (mul_le_mul (Nat.floor_le hb) (Nat.cast_le.mpr (hh j hj).cap3)
        (Nat.cast_nonneg _) hb)
    have hY : (Y.card:ℝ) ≤ K := Nat.cast_le.mpr (hh j hj).cap1
    calc
      _ = ∑ r ∈ I.image code, F r := by
        rw [sum_image inj]
        apply sum_congr rfl
        intro i hi
        change (Nat.gcd (z (x i) (y i)).natAbs (denom (x i) (y i)):ℝ) =
          (Nat.gcd (denom (x j) (y j)) (z (x i) (y i)).natAbs:ℝ)
        rw [den_eq (hh i hi),hfix i hi j hj,← den_eq (hh j hj),Nat.gcd_comm]
      _ ≤ ∑ r ∈ Z ×ˢ (Y ×ˢ L), F r := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
        exact image_subset_iff.mpr maps
      _ = (Y.card:ℝ) * (5*(gamma a b:ℝ)) * ∑ z ∈ Z, (Nat.gcd d z:ℝ) := by
        simp only [F,sum_product,sum_const,nsmul_eq_mul,L,card_product,card_range,
          Nat.cast_mul,Nat.cast_ofNat,← mul_sum,mul_assoc]
      _ ≤ (K:ℝ) * (5*(gamma a b:ℝ)) * (B * K) := by gcongr
      _ = _ := by unfold B; field_simp; ring
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    positivity

theorem weight_count (I : Finset ι) (x y : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (hw : 0 < W) (hc : 0 < C0) (ha : U ≤ 2*a.u.val)
    (hh : ∀ i ∈ I, Frame V U C0 W K a b (x i) (y i))
    (hinj : Set.InjOn (fun i => (x i,y i)) I) :
    ∑ i ∈ I, (charge (x i) (y i):ℝ) ≤ 160 * K^2 * ((C0/t a b)^2 * (U^2/W)) := by
  let P := fun i => pair (x i) (y i)
  rw [← sum_fiberwise_of_maps_to (g := P) (t := I.image P) (fun i hi => mem_image_of_mem P hi)]
  calc
    _ ≤ ∑ _ ∈ I.image P, (40:ℝ)*K^2*(U^2/W) := by
      apply sum_le_sum
      intro d _
      apply weight_fixed (a := a) (b := b) (V := V) (C0 := C0) _ x y hg he hw ha
        (fun i hi => hh i (mem_filter.mp hi).1) (hinj.mono (filter_subset _ _))
      exact fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (pair_count I x y hc hh)
        (show 0 ≤ (40:ℝ)*K^2*(U^2/W) by positivity)).trans_eq (by ring)

end PrimeGap37.PreRegular
end
