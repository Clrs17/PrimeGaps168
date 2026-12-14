import Target168PreRowsCollision
/-! The physical 3/2 norm at 80:1640, on one sign and gcd sector.
All three gcd divisor caps are those in Frame. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A z gamma)
variable {g e : ℕ} {V U C0 W : ℝ} {K : ℕ} {a b : Sample g e} {ι : Type*}
set_option maxHeartbeats 1800000

theorem first_count (I : Finset ι) (x y : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (hw : 0 < W) (hc : 0 < C0) (ha : U ≤ 2*a.u.val)
    (hh : ∀ i ∈ I, Frame V U C0 W K a b (x i) (y i))
    (hinj : Set.InjOn (fun i => (x i,y i)) I) :
    (I.card:ℝ) ≤ 160 * K^2 * ((C0/t a b)^2 * (U^2/W)) := by
  apply le_trans _ (weight_count I x y hg he hw hc ha hh hinj)
  simpa using (sum_le_sum (s := I) (f := fun _ => (1:ℝ))
    (g := fun i => (charge (x i) (y i):ℝ)) (fun i _ => by exact_mod_cast charge_pos (x i) (y i)))

def sliceK (K : ℕ) := ((160:ℝ)*K^2 * (13107200*K^4))^(1/3 : ℝ)

theorem physical_norm (I : Finset ι) (x y : ι → Sample g e)
    {n : ℕ+ × ℕ+} (ρ : ι → Both n) {j : ∀ p : ℕ, (ZMod p)ˣ}
    (hg : 0 < g) (he : 0 < e) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W)
    (ha : U ≤ 2*a.u.val) (hb : U ≤ 2*b.u.val)
    (hh : ∀ i ∈ I, Frame V U C0 W K a b (x i) (y i))
    (hinj : Set.InjOn (fun i => (x i,y i)) I)
    (hl : ∀ i ∈ I, leg (x i) n.1 j (ρ i).1 ∧ leg (y i) n.2 j (ρ i).2) :
    norm32 I ρ ≤ sliceK K * ((C0/t a b)^2*(U^2/W))^(2/3 : ℝ) *
      (directionFactor (C0/t a b) (e*(f a * (f b:ℝ))) U W)^(1/3 : ℝ) *
      (gamma a b:ℝ)^(1/3 : ℝ) := by
  have seen : ∀ i ∈ I, Seen (x i) (y i) (q a b) n j (ρ i) := by
    intro i hi
    have h := hh i hi
    exact ⟨h.hs,h.hsign,h.hq,h.hsq,hl i hi⟩
  have ref : ∀ i ∈ I, ∀ k ∈ I, ρ i = ρ k →
      readDir (x i) (y i) (q a b) = readDir (x k) (y k) (q a b) := by
    intro i hi k hk hρ
    have s := hh i hi
    have s' := hh k hk
    exact seen_dir _ _ _ _ hg he (seen i hi) (hρ.symm ▸ seen k hk)
      (s.left.trans s'.left.symm) (s.right.trans s'.right.symm) (s.ht.trans s'.ht.symm)
      (s.signX.trans s'.signX.symm) (s.signY.trans s'.signY.symm)
  apply (direction_norm I ρ _ ref (by positivity) (by positivity) (Nat.cast_nonneg _)
    (by unfold directionFactor; positivity) (first_count I x y hg he hw hc ha hh hinj)
    (second_count I x y hg he hu hc hw ha hb hh hinj)).trans_eq
  rw [mul_right_comm,sliceK]

theorem norm32_sum {α β : Type*} [Fintype α] [DecidableEq α] (J : Finset β)
    (F : β → α → ℝ) (hF : ∀ j ∈ J, ∀ a, 0 ≤ F j a) :
    (∑ a, (∑ j ∈ J, F j a) ^ (3/2 : ℝ)) ^ (2/3 : ℝ) ≤
      ∑ j ∈ J, (∑ a, (F j a) ^ (3/2 : ℝ)) ^ (2/3 : ℝ) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [Real.zero_rpow]
  | @insert j J hj ih =>
    have hj' := hF j (mem_insert_self j J)
    have hJ := fun i hi => hF i (mem_insert_of_mem hi)
    simp only [sum_insert hj]
    have h := Real.Lp_add_le_of_nonneg univ (f := F j) (g := fun a => ∑ i ∈ J, F i a)
      (show (1:ℝ) ≤ 3/2 by norm_num) (fun a _ => hj' a)
      (fun a _ => sum_nonneg (fun i hi => hJ i hi a))
    rw [show (1:ℝ)/(3/2) = 2/3 by norm_num] at h
    exact h.trans (add_le_add_right (ih hJ) _)

theorem norm32_split {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (I : Finset ι) (ρ : ι → α) (P : ι → β) :
    norm32 I ρ ≤ ∑ j ∈ I.image P, norm32 (I.filter (fun i => P i = j)) ρ := by
  let F := fun j => mult (I.filter (fun i => P i = j)) ρ
  have h : ∀ a, mult I ρ a = ∑ j ∈ I.image P, F j a := by
    intro a
    have hh := card_eq_sum_card_fiberwise (s := I.filter (fun i => ρ i = a))
      (t := I.image P) (f := P) (fun i hi => mem_image_of_mem P (mem_filter.mp hi).1)
    unfold mult F
    simp only [mult,filter_filter] at *
    rw [hh,Nat.cast_sum]
    simp only [and_comm]
  unfold norm32
  simp_rw [h]
  exact norm32_sum (I.image P) F (fun _ _ _ => mult_nonneg _ _ _)

end PrimeGap37.PreRegular
end
