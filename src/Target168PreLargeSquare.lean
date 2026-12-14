import Target168PreRootCount
/-! Backfill audit §4.5 (25). Exact large-square progression count,
including the +1 per complementary integer and residue. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem large_count {q a : ℕ} (hq : Squarefree q) (ha : a.Coprime q)
    {P R : ℝ} (hp : 0 ≤ P) (hr : 0 ≤ R)
    (S : Finset ℕ)
    (hs : ∀ n ∈ S, ∃ p r : ℕ, (p:ℝ) ≤ P ∧ 0 < r ∧ (r:ℝ) ≤ R ∧ n=r*(p*p)) :
    residueSum S (fun _ => (1:ℝ)) q a ≤ R*(tau q*(P/q+1)) := by
  let F := fun r : ℕ => (range (⌊P⌋₊ + 1)).filter fun p => Nat.ModEq q (r*(p*p)) a
  let D := Icc 1 ⌊R⌋₊
  let G := fun r : ℕ => (F r).image (fun p => r*(p*p))
  have h1 : S.filter (fun n => Nat.ModEq q n a) ⊆ D.biUnion G := by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨p,r,hp',hr',h,rfl⟩ := hs n hn
    exact mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr',Nat.le_floor h⟩,mem_image.mpr
      ⟨p,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp')),he⟩,rfl⟩⟩
  have h2 (r : ℕ) : ((G r).card:ℝ) ≤ tau q*(P/q+1) := by
    refine (Nat.cast_le.mpr (card_image_le (s:=F r) (f:=fun p => r*(p*p)))).trans ?_
    apply roots_cap hq (F r) hp
    · intro p h
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1))).trans
        (Nat.floor_le hp)
    intro p h u h'
    have hu := (mem_filter.mp h).2
    have hv := (mem_filter.mp h').2
    have hc : Nat.Coprime (r*(p*p)) q := by
      rw [Nat.coprime_iff_gcd_eq_one,hu.gcd_eq]
      exact ha.gcd_eq_one
    exact Nat.ModEq.cancel_left_of_coprime
      (hc.coprime_dvd_left (dvd_mul_right _ _)).symm.gcd_eq_one (hu.trans hv.symm)
  rw [residueSum,sum_const,nsmul_eq_mul,mul_one]
  refine (Nat.cast_le.mpr ((card_le_card h1).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun r _ => h2 r).trans ?_
  rw [sum_const,nsmul_eq_mul,show D.card = ⌊R⌋₊ by simp [D]]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le hr) (by unfold tau; positivity)

theorem large_support {x n p : ℕ} (hx : 1 ≤ (x:ℝ)) (hn : 0 < n) (h : (n:ℝ) ≤ 3*x)
    (hp : (x:ℝ)^(0.3:ℝ) < p) (hd : p*p ∣ n) :
    ∃ u r : ℕ, (u:ℝ) ≤ 2*(x:ℝ)^(0.5:ℝ) ∧ 0 < r ∧
      (r:ℝ) ≤ 3*(x:ℝ)^(0.4:ℝ) ∧ n=r*(u*u) := by
  have hx0 := zero_lt_one.trans_le hx
  have hp0 := (Real.rpow_pos_of_pos hx0 _).trans hp
  obtain ⟨r,rfl⟩ := hd
  have hr : 0 < r := Nat.pos_of_mul_pos_left hn
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  rw [Nat.cast_mul,Nat.cast_mul] at h
  refine ⟨p,r,?_,hr,?_,mul_comm _ _⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast hx0.le,
      show (0.5:ℝ)*(2:ℕ) = 1 by norm_num,Real.rpow_one]
    nlinarith [le_mul_of_one_le_right (show 0 ≤ (p:ℝ)*p by positivity) hr1]
  · apply le_of_mul_le_mul_left _ (mul_pos (Real.rpow_pos_of_pos hx0 (0.3:ℝ))
      (Real.rpow_pos_of_pos hx0 (0.3:ℝ)))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hp.le hp.le (by positivity)
      (by positivity)) (Nat.cast_nonneg r)).trans (h.trans_eq ?_)
    rw [← Real.rpow_add hx0,mul_left_comm _ (3:ℝ),← Real.rpow_add hx0]
    norm_num
#print axioms large_count
#print axioms large_support

end PrimeGap37.PreX
end

