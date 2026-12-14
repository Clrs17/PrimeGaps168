import Target168PreHitSegment
/-! last_solution §1. Keep the whole non-crossed anchor in one
factor. For the SW test only, pull its selected divisor into the
cofactor of the interval. The old and new slab constraints are both
retained on the unmarked quotient. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree ExtU
open PeriodFront.Outer (shortSW)
variable {x R A j b d k t q r a : ℕ} {V : Finset ℕ} {h l J : ℝ}
set_option maxHeartbeats 2000000

variable {N : ℝ}

def cofactorSet (x : ℕ) (N : ℝ) :=
  (Icc 1 (2*x) : Finset ℕ).filter (fun d : ℕ => (d:ℝ) ≤ 8*N/(x:ℝ)^(0.05:ℝ))

theorem cofactor_count (hN : 0 ≤ N) :
    ((cofactorSet x N).card:ℝ) ≤ 8*N/(x:ℝ)^(0.05:ℝ) := by
  have hs : cofactorSet x N ⊆ Icc 1 ⌊8*N/(x:ℝ)^(0.05:ℝ)⌋₊ := fun d hd =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,Nat.le_floor (mem_filter.mp hd).2⟩
  have h := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem segments_full (g : ℕ → ℝ) :
    side (conv g (remain V x h l J)) R x b =
      ∑ d ∈ Icc 1 (2*x), ∑ k ∈ parts x h l J d, segment x R b V d k g := by
  ext z
  rw [side_val,axis,Finsupp.finsetSum_apply]
  by_cases hz : z ∈ slab R x b
  · have hu := mem_Icc.mp (mem_filter.mp hz).1
    have he : z.divisors = (Icc 1 (2*x)).filter (fun d => d ∣ z) := by
      ext d
      rw [Nat.mem_divisors,mem_filter]
      exact ⟨fun hd => ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 hu.1,
        (Nat.le_of_dvd hu.1 hd.1).trans hu.2⟩,hd.1⟩,fun hd => ⟨hd.2,(show 0 < z from hu.1).ne'⟩⟩
    rw [ite_eq_left hz,remain_conv,he,Complex.ofReal_sum,sum_filter]
    refine sum_congr rfl fun d hd => ?_
    rw [Finsupp.finsetSum_apply]
    split
    next hdiv =>
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun k _ => by
        rw [segment_apply g hd]; simp only [hz,hdiv,true_and,apply_ite Complex.ofReal,Complex.ofReal_zero]
    next hdiv =>
      exact (sum_eq_zero fun k _ => by rw [segment_apply g hd];simp [hdiv]).symm
  rw [ite_eq_right hz,Complex.ofReal_zero]
  exact (sum_eq_zero fun d hd => by
    rw [Finsupp.finsetSum_apply]
    exact sum_eq_zero fun k _ => by rw [segment_apply g hd];simp [hz]).symm

theorem segments (g : ℕ → ℝ) (hx : 0 < x)
    (hb : ∀ n ∈ slab R x b, (n:ℝ) ≤ 4*N)
    (hv : ∀ u ∈ V, ∀ k ∈ parts x h l J u, (x:ℝ)^(0.05:ℝ) ≤ ((u/k:ℕ):ℝ)) :
    side (conv g (remain V x h l J)) R x b =
      ∑ d ∈ cofactorSet x N, ∑ k ∈ parts x h l J d, segment x R b V d k g := by
  rw [segments_full]
  symm
  refine sum_subset (filter_subset _ _) fun d hd hnot => sum_eq_zero fun k hk => ?_
  have he : ¬ (portion (rest x V k) x R b d).Nonempty := by
    rintro ⟨n,hn⟩
    have ht := mem_filter.mp hn
    have h₁ := hv _ (mem_filter.mp ht.1).2 k
      (mem_filter.mpr ⟨(mem_filter.mp hk).1,dvd_mul_right _ _⟩)
    rw [Nat.mul_div_cancel_left n (short_pos (mem_filter.mp hk).1)] at h₁
    apply hnot
    refine mem_filter.mpr ⟨hd,(le_div_iff₀ (by positivity)).mpr ?_⟩
    have h₂ := hb _ ht.2
    rw [Nat.cast_mul] at h₂
    exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans (by
      linarith [show (0:ℝ) ≤ (d:ℝ)*n by positivity])
  rw [segment,not_nonempty_iff_eq_empty.mp he,sum_empty]

#print axioms cofactor_count
#print axioms segments_full
#print axioms segments
end PrimeGap37.PreHit
end
