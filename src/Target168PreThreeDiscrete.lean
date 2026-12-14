import Target168PreThreeTransport
import Target168PreThreeWindow
import Target168PreThreeBlock
noncomputable section
open Finset Filter PrimeGap186
open scoped Classical
namespace PrimeGap37.PreThree
open PreUX ExtU
set_option maxHeartbeats 2000000
variable {X R b j d n q r a : ℕ}

open PreX (power_log logCap)
open scoped ContDiff

variable {N : ℝ} {g : ℕ → ℝ}

theorem d_count (hN : 0 ≤ N) (hR : 1 ≤ R) (hb : ∀ n ∈ slab R X b, (n:ℝ) ≤ 4*N) :
    ((sliceD X R b j).card:ℝ) ≤ 8*N/center R j := by
  have hc : 0 < center R j := pow_pos (zero_lt_one.trans (theta_range hR).1) _
  have hsub : sliceD X R b j ⊆ Icc 1 ⌊8*N/center R j⌋₊ := by
    intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,
      Nat.le_floor (d_range hR hd hb)⟩
  have h := card_le_card hsub
  rw [Nat.card_Icc] at h
  simp only [Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem sw_discrete (e k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (R j b : ℕ) (N : ℝ) (g : ℕ → ℝ),
    1 ≤ R → (R:ℝ) ≤ Real.log X ^ e → 0 ≤ N →
    (∀ d, 0 < d → |g d| ≤ tau d^k*(Real.log X)^k) →
    (∀ n ∈ slab R X b, (n:ℝ) ≤ 4*N) →
    ∀ q r a : ℕ, 0 < q → 0 < r → a.Coprime q →
    ‖fullDiscrepancy ((side (conv g (sample R j)) R X b).filter
      (fun n => Nat.Coprime n r)) q a‖ ≤
      8*N/center R j * ((X:ℝ)^(0.01:ℝ) *
        (12*(X:ℝ)^(0.01:ℝ)*((q*r).divisors.card:ℝ))) := by
  filter_upwards [real_window e,PreDiv.coefficient_cap k k (by norm_num : (0:ℝ) < 0.01),
    eventually_ge_atTop 2] with X hi ht hx
  intro R j b N g hR hr hN hg hb q r a hq hr' ha
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [block_sum,filter_finset_sum,fullDiscrepancy_finset_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (d_count (j:=j) hN hR hb) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  have hd' := mem_Icc.mp (mem_filter.mp hd).1
  have hp : 0 < d := hd'.1
  let u : ℕ+ := ⟨d,hp⟩
  have hd2 : d ≤ X^2 := hd'.2.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hx)
  have hw : ‖(g d:ℂ)‖ ≤ (X:ℝ)^(0.01:ℝ) := by
    have hh := ht {u} (fun n => (g n.val:ℂ)) _ (le_refl ((Real.log X)^k))
    refine hh ?_ ?_ u (mem_singleton_self _)
    · intro n hn
      rw [mem_singleton.mp hn]
      exact hd2
    intro n hn
    rw [mem_singleton.mp hn,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact hg d hp
  rw [block,transport ha]
  split
  next h =>
    obtain ⟨hl,hu,he⟩ := slice_lemma hR hd
    have hW := hi R hR hr j _ _ hl hu q r _ hq hr'
      (inverse_unit ha (Nat.coprime_mul_iff_right.mp h).1)
    rw [he] at hW
    rw [norm_mul]
    refine mul_le_mul hw (hW.trans ?_) (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (tau_mono (Nat.mul_pos hq hr') (dvd_mul_left r q)) (by positivity)
  rw [norm_zero]
  positivity

#print axioms d_count
#print axioms sw_discrete
end PrimeGap37.PreThree
end
