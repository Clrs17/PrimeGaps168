import Target168PreRowsWeight
/-! The common multiplier in one primitive direction of 80:1638. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A z gamma)
variable {g e : ℕ} {V U C0 W : ℝ} {K : ℕ} {a b x y l r' : Sample g e} {ι : Type*}
set_option maxHeartbeats 1800000

def ray (x y : Sample g e) : ℚ := ((direct x y).natAbs:ℚ) / denom x y

theorem ray_iff (x y l r' : Sample g e) :
    ray x y = ray l r' ↔ (direct x y).natAbs * denom l r' =
      (direct l r').natAbs * denom x y := by
  have h1 := denom_pos x y
  have h2 := denom_pos l r'
  rw [ray,ray,div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem ray_div (x y l r' : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hs : group x = group y) (hsign : sameSign x y)
    (h : ray x y = ray l r') : denom x y / charge x y ∣ denom l r' := by
  have hc : Nat.gcd (direct x y).natAbs (denom x y) = charge x y :=
    direct_gcd x y hg he hs hsign
  have hd : charge x y ∣ (direct x y).natAbs := by rw [← hc]; exact Nat.gcd_dvd_left _ _
  have hd' : charge x y ∣ denom x y := Nat.gcd_dvd_right _ _
  have hp : Nat.Coprime ((direct x y).natAbs / charge x y) (denom x y / charge x y) := by
    rw [← hc]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (denom_pos x y))
  apply hp.symm.dvd_of_dvd_mul_left
  have heq : (direct x y).natAbs / charge x y * denom l r' =
      (direct l r').natAbs * (denom x y / charge x y) := by
    apply Nat.eq_of_mul_eq_mul_left (charge_pos x y)
    rw [← mul_assoc,Nat.mul_div_cancel' hd,mul_left_comm,Nat.mul_div_cancel' hd']
    exact (ray_iff _ _ _ _).mp h
  rw [heq]
  exact dvd_mul_left _ _

theorem Frame.den_le (s : Frame V U C0 W K a b x y)
    (s' : Frame V U C0 W K a b l r') (hc : 0 < C0) :
    denom l r' ≤ 4*denom x y := by
  have h := denom_bound l r' s'.hx s'.hy
  rw [s'.ht,s'.hr,mul_div_assoc] at h
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_left (s.low_denom hc) (by norm_num))

theorem ray_den_count (I : Finset ι) (x y : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (hc : 0 < C0)
    (hh : ∀ i ∈ I, Frame V U C0 W K a b (x i) (y i))
    {j : ι} (hj : j ∈ I) (hray : ∀ i ∈ I, ray (x j) (y j) = ray (x i) (y i)) :
    (I.image (fun i => denom (x i) (y i))).card ≤ 4 * charge (x j) (y j) := by
  let c := charge (x j) (y j)
  let d := denom (x j) (y j)
  let k := d/c
  have hp : 0 < k := Nat.div_pos
    (Nat.le_of_dvd (denom_pos _ _) (Nat.gcd_dvd_right _ _)) (charge_pos _ _)
  have heq : k*c = d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hin : I.image (fun i => denom (x i) (y i)) ⊆ (Icc 1 (4*c)).image (fun t => k*t) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have h := hh j hj
    have hd : k ∣ denom (x i) (y i) := ray_div _ _ _ _ hg he h.hs h.hsign (hray i hi)
    obtain ⟨t,ht⟩ := hd
    refine mem_image.mpr ⟨t,mem_Icc.mpr ⟨?_,?_⟩,ht.symm⟩
    · have hpos := denom_pos (x i) (y i)
      rw [ht] at hpos
      exact Nat.pos_of_mul_pos_left hpos
    · apply Nat.le_of_mul_le_mul_left _ hp
      rw [← ht,mul_left_comm,heq]
      exact h.den_le (hh i hi) hc
  exact (card_le_card hin).trans (card_image_le.trans (by rw [Nat.card_Icc,Nat.add_sub_cancel]))

end PrimeGap37.PreRegular
end

