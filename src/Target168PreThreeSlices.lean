import Target168PreUXSlice
import Target168PreThreeMesh
/-! PrimeGaps186.lean, norm_fullDiscrepancy_weighted_prime_windows_le,
transport argument with a smooth integer in place of a prime.
Both masks are on the full product before transporting the unit. -/
noncomputable section
open Finset Filter PrimeGap186
open scoped Classical
namespace PrimeGap37.PreThree
open PreUX ExtU
set_option maxHeartbeats 2000000
variable {X R b j d n q r a : ℕ}

def live (R j X : ℕ) := (Icc 1 (2*X)).filter (fun n => sample R j n ≠ 0)

theorem live_connected (hR : 1 ≤ R) : Set.OrdConnected (live R j X : Set ℕ) := by
  obtain ⟨_,_,hb⟩ := PrimeGap186.heathBrown_geometric_profiles_uniform
  have ht := theta_range hR
  have he : Function.support (bump R) = Set.Ioo (theta R)⁻¹ (theta R) :=
    (hb _ ht.1 ht.2).2.1
  have hc : 0 < center R j := pow_pos (zero_lt_one.trans ht.1) _
  constructor
  intro p hp q hq n hn
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp).1.trans hn.1,hn.2.trans (mem_Icc.mp hq).2⟩,?_⟩
  change (n:ℝ)/center R j ∈ Function.support (bump R)
  change (p:ℝ)/center R j ∈ Function.support (bump R) at hp'
  change (q:ℝ)/center R j ∈ Function.support (bump R) at hq'
  rw [he] at hp' hq' ⊢
  exact ⟨hp'.1.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn.1) hc.le),
    lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn.2) hc.le) hq'.2⟩

def sliceD (X R b j : ℕ) := portions (live R j X) X R b
def sliceI (X R b j d : ℕ) := portion (live R j X) X R b d

theorem slice_lemma (hR : 1 ≤ R) (hd : d ∈ sliceD X R b j) :
    1 ≤ lo (sliceI X R b j d) ∧
    (hi (sliceI X R b j d):ℝ) ≤ 2*center R j ∧
    Icc (lo (sliceI X R b j d)) (hi (sliceI X R b j d)) = sliceI X R b j d := by
  obtain ⟨hl,hu,he⟩ := portion_ends (live_connected hR) hd
  have h := (mem_filter.mp (mem_filter.mp hu).1).2
  refine ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hl).1).1).1,?_,he⟩
  exact (present hR h).2.le.trans (mul_le_mul_of_nonneg_right (theta_range hR).2
    (pow_nonneg (zero_lt_one.trans (theta_range hR).1).le _))

theorem d_range {N : ℝ} (hR : 1 ≤ R) (hd : d ∈ sliceD X R b j)
    (hb : ∀ n ∈ slab R X b, (n:ℝ) ≤ 4*N) :
    (d:ℝ) ≤ 8*N / center R j := by
  obtain ⟨n,hn⟩ := (mem_filter.mp hd).2
  have he := (present hR (mem_filter.mp (mem_filter.mp hn).1).2).1
  have ht := theta_range hR
  have h := (div_lt_iff₀ (zero_lt_one.trans ht.1)).mp he
  have hc : 0 < center R j := pow_pos (zero_lt_one.trans ht.1) _
  rw [le_div_iff₀ hc]
  refine (mul_le_mul_of_nonneg_left (h.le.trans
    (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg n))) (Nat.cast_nonneg d)).trans ?_
  have hu := hb _ (mem_filter.mp hn).2
  rw [Nat.cast_mul] at hu
  linarith

#print axioms live_connected
#print axioms slice_lemma
#print axioms d_range
end PrimeGap37.PreThree
end
