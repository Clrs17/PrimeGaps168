import Target168PreHighTriple
import Target168PreFlatGroup
/-! At a fixed (radical,cube index), the remaining valuation and the
three allocations have multiplicity bounded by three divisor counts. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

theorem given_P (S : Finset Triple) (u : Triple) (h : ∀ t ∈ S, P t = P u) :
    (S.card:ℝ) ≤ tau (P u)^2 := by
  let D := (P u).divisors
  have hh : S.card ≤ (D ×ˢ D).card := by
    apply card_le_card_of_injOn firstTwo
    · intro t ht
      unfold D
      rw [← h t ht]
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
        (P_pos t).ne'⟩,Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
        (P_pos t).ne'⟩⟩
    · exact fun t ht v hv he => ext t v ((h t ht).trans (h v hv).symm) he
  rw [card_product] at hh
  rw [tau,sq]
  exact_mod_cast hh

theorem given_tag {L : ℝ} (S : Finset Triple) (u : Triple)
    (h : ∀ t ∈ S, tag t = tag u) (hb : tau (b u ^ 5) ≤ L)
    (hp : ∀ t ∈ S, tau (P t) ≤ L) :
    (S.card:ℝ) ≤ L^3 := by
  have hs : S.image short ⊆ (b u ^ 5).divisors := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    have he : b t = b u := congrArg Prod.fst (h t ht)
    rw [← he]
    exact Nat.mem_divisors.mpr ⟨short_dvd t,pow_ne_zero _ (b_pos t).ne'⟩
  have hh := (Nat.cast_le.mpr (card_le_card hs)).trans hb
  rw [pow_succ',← mul_one (S.card:ℝ),← nsmul_eq_mul,← sum_const]
  refine PreFlat.by_anchor S short (fun _ => (1:ℝ)) (sq_nonneg _) hh ?_
  intro v hv
  rw [sum_const,nsmul_eq_mul,mul_one]
  refine (given_P _ v ?_).trans (pow_le_pow_left₀ (by unfold tau; positivity) (hp _ hv) _)
  intro t ht
  obtain ⟨ht',he⟩ := mem_filter.mp ht
  have hk : k t = k v := congrArg Prod.snd ((h t ht').trans (h v hv).symm)
  rw [← recover t,← recover v,he,hk]
#print axioms given_P
#print axioms given_tag

end PrimeGap37.PreDiv
end

