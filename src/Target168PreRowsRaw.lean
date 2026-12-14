import Target168PreRowsNorm
/-! From the actual regular complement of §3 to the gcd/sign slices of §4.
The outer moduli and t,f,f' are fixed. The short coefficients have not
been changed in this counting argument. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A z gamma)
variable {g e : ℕ} {V U C0 W : ℝ} {K : ℕ} {a b x y : Sample g e}
  {n : ℕ+ × ℕ+} {j : ∀ p : ℕ, (ZMod p)ˣ} {ρ τ : Both n} {d : Sector}
set_option maxHeartbeats 2200000

structure Regular (V U C0 W : ℝ) (K : ℕ) (d : Sector) (n : ℕ+ × ℕ+)
    (j : ∀ p : ℕ, (ZMod p)ˣ) (ρ : Both n) (x y : Sample g e) : Prop where
  hs : group x = group y
  hsign : sameSign x y
  hx : PreHit.Window V U C0 x
  hy : PreHit.Window V U C0 y
  lowerX : U ≤ 2*x.u.val
  lowerY : U ≤ 2*y.u.val
  hw : W ≤ (x.s.val*g:ℕ)
  c0 : C0 ≤ (x.c₀.natAbs:ℝ)
  c0' : C0 ≤ (y.c₀.natAbs:ℝ)
  sq : Squarefree x.u.val
  sq' : Squarefree y.u.val
  hn : ¬ x.u.val*x.c₀.natAbs = y.u.val*y.c₀.natAbs
  hz : ¬ PreHit.sameSlope x y
  ht : t x y = d.1
  hf : f x = d.2.1
  hf' : f y = d.2.2
  left : leg x n.1 j ρ.1
  right : leg y n.2 j ρ.2
  cap1 : (numerator x y).natAbs.divisors.card ≤ K
  cap2 : (direct x y).natAbs.divisors.card ≤ K
  cap3 : (denom x y).divisors.card ≤ K
  cap4 : (A x y * A y x).divisors.card ≤ K

theorem Regular.u1 (s : Regular V U C0 W K d n j ρ x y) :
    x.u.val = d.2.1 * n.1.val := by
  rw [← s.hf,s.left.1,Nat.mul_div_cancel' (show f x ∣ x.u.val from Nat.gcd_dvd_left _ _)]

theorem Regular.u2 (s : Regular V U C0 W K d n j ρ x y) :
    y.u.val = d.2.2 * n.2.val := by
  rw [← s.hf',s.right.1,Nat.mul_div_cancel' (show f y ∣ y.u.val from Nat.gcd_dvd_left _ _)]

theorem Regular.gam (s : Regular V U C0 W K d n j ρ x y) :
    gamma x y = PreRows.gamma d.2.1 d.2.2 n := by
  rw [PreHit.gamma,s.u1,s.u2,PreRows.gamma]

theorem Regular.sqAB (s : Regular V U C0 W K d n j ρ x y) :
    Squarefree (A x y * A y x) := by
  rw [Nat.squarefree_mul (PreHit.A_cop x y)]
  exact ⟨Squarefree.squarefree_of_dvd (PreHit.gam_A x y ▸ dvd_mul_left _ _) s.sq,
    Squarefree.squarefree_of_dvd (PreHit.gam_A y x ▸ dvd_mul_left _ _) s.sq'⟩

abbrev Parts := ℕ × ℕ × ℕ × Bool × Bool × Bool × Bool
def parts (x y : Sample g e) : Parts :=
  (r x y,r y x,q x y,decide (0 ≤ x.c₀),decide (0 ≤ y.c₀),
    decide (0 ≤ z x y),decide (0 ≤ direct x y))

theorem Regular.frame (s : Regular V U C0 W K d n j ρ x y)
    (s' : Regular V U C0 W K d n j τ a b) (hg : 0 < g) (he : 0 < e)
    (hp : parts x y = parts a b) : Frame V U C0 W K a b x y := by
  simp only [parts,Prod.mk.injEq,decide_eq_decide] at hp
  obtain ⟨hr1,hr2,hq,hx,hy,hz,hd⟩ := hp
  refine ⟨⟨s.hs,s.hsign,s.hx,s.hy,s.hw,s.sqAB,s.gam.trans s'.gam.symm,
    s.ht.trans s'.ht.symm,by rw [r0,r0,hr1,hr2],hq.symm⟩,
    s.u1.trans s'.u1.symm,s.u2.trans s'.u2.symm,?_,?_,hz,hd,hr1,hr2,
    h_ne x y hg he s.hs s.hsign s.hn,PreHit.z_ne x y hg he s.hs s.hz,s.c0,s.c0',
    s.cap1,s.cap2,s.cap3⟩
  · simp only [sign,hx]
  · simp only [sign,hy]

theorem Regular.legs (s : Regular V U C0 W K d n j ρ x y)
    (s' : Regular V U C0 W K d n j τ a b) : A x y * A y x = A a b * A b a := by
  simp only [A,PreHit.gamma,s.u1,s.u2,s'.u1,s'.u2]

theorem parts_count {ι : Type*} (I : Finset ι) (x y : ι → Sample g e) (ρ : ι → Both n)
    (hh : ∀ i ∈ I, Regular V U C0 W K d n j (ρ i) (x i) (y i)) :
    (I.image (fun i => parts (x i) (y i))).card ≤ 16*K^3 := by
  by_cases hn : I.Nonempty
  · obtain ⟨i,hi⟩ := hn
    let S := (A (x i) (y i) * A (y i) (x i)).divisors
    let B := (univ : Finset Bool)
    let J := S ×ˢ (S ×ˢ (S ×ˢ (B ×ˢ (B ×ˢ (B ×ˢ B)))))
    have hin : I.image (fun i => parts (x i) (y i)) ⊆ J := by
      intro p hp
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
      have h : S = (A (x k) (y k) * A (y k) (x k)).divisors := by
        unfold S
        rw [(hh i hi).legs (hh k hk)]
      have hne := (Nat.mul_pos (A_pos (x k) (y k)) (A_pos (y k) (x k))).ne'
      simp only [J,B,h,parts,mem_product,mem_univ,and_true,Nat.mem_divisors,hne,ne_eq,not_false_eq_true]
      exact ⟨dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _,
        dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _,
        D_q _ _ ▸ dvd_mul_left _ _⟩
    apply (card_le_card hin).trans
    have hs : S.card ≤ K := (hh i hi).cap4
    simp only [J,B,card_product,card_univ,Fintype.card_bool]
    apply le_trans (b := 16*S.card^3) (by exact le_of_eq (by ring))
    gcongr
  · rw [not_nonempty_iff_eq_empty.mp hn,image_empty,card_empty]
    exact Nat.zero_le _

end PrimeGap37.PreRegular
end
