import Target168PreCenterCount
/-! rows §1. Unweighted absolute majorant for c=0 after both exterior
zero transforms. Use a common divisor bound only on nonzero D. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter
set_option maxHeartbeats 1000000

theorem pair_count (S : Finset (ℕ × ℕ)) {X : ℝ} (hx : 0 ≤ X)
    (hs : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ X ∧ 0 < p.2 ∧ (p.2:ℝ) ≤ X) :
    (S.card:ℝ) ≤ X^2 := by
  let I := Icc 1 ⌊X⌋₊
  have h : S ⊆ I ×ˢ I := by
    intro p hp
    obtain ⟨ha,hb,hc,hd⟩ := hs p hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha,Nat.le_floor hb⟩,mem_Icc.mpr ⟨hc,Nat.le_floor hd⟩⟩
  have hi := card_le_card h
  simp only [I,card_product,Nat.card_Icc,Nat.add_sub_cancel] at hi
  have hh : (S.card:ℝ) ≤ (⌊X⌋₊:ℝ)^2 := by rw [sq]; exact_mod_cast hi
  exact hh.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hx) _)

def mass (u v g : ℕ) (P : Finset (ℕ × ℕ)) (S : ℕ × ℕ → Finset ℕ) : ℝ :=
  ∑ p ∈ P, ∑ s ∈ S p, (Nat.gcd (s*g) (D u v p.1 p.2) : ℝ)

theorem mass_bound {u v g : ℕ} {M U V K : ℝ}
    (hg : 0 < g) (hU : 0 < U) (hV : 0 < V) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hu : 0 < u) (hv : U ≤ (v:ℝ)) (hc : u.Coprime v)
    (P : Finset (ℕ × ℕ)) (S : ℕ × ℕ → Finset ℕ)
    (hp : ∀ p ∈ P, 0 < p.1 ∧ (p.1:ℝ) ≤ 2*M ∧ 0 < p.2 ∧ (p.2:ℝ) ≤ 2*M)
    (hs : ∀ p ∈ P, ∀ s ∈ S p, 0 < s ∧ (s:ℝ) ≤ 2*V)
    (hd : ∀ p ∈ P, D u v p.1 p.2 ≠ 0 → ((D u v p.1 p.2).divisors.card : ℝ) ≤ K) :
    mass u v g P S ≤
      2*M/U^3 * (2*V*(2*V*g)) + (2*M)^2 * (g*(2*V)*K) := by
  unfold mass
  rw [← sum_filter_add_sum_filter_not P (fun p => D u v p.1 p.2 = 0)]
  apply add_le_add
  · let J := P.filter fun p => D u v p.1 p.2 = 0
    have hz : (J.card:ℝ) ≤ 2*M/U^3 := by
      refine zero_count u v hM hU hu hv hc J fun p h => ?_
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      exact ⟨(hp p ha).1,(hp p ha).2.1,hb⟩
    refine le_trans (b := ∑ _p ∈ J, 2*V*(2*V*g)) ?_ ?_
    · refine sum_le_sum fun p h => ?_
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      refine le_trans (b := ∑ _s ∈ S p, 2*V*g) ?_ ?_
      · refine sum_le_sum fun s hh => ?_
        rw [hb,Nat.gcd_zero_right,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (hs p ha s hh).2 (Nat.cast_nonneg _)
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_cap _ (hs p ha) (by positivity)) (by positivity)
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hz (by positivity)
  · let J := P.filter fun p => ¬D u v p.1 p.2 = 0
    have hz : (J.card:ℝ) ≤ (2*M)^2 :=
      pair_count J (by positivity) (fun p h => hp p (mem_filter.mp h).1)
    refine le_trans (b := ∑ _p ∈ J, g*(2*V)*K) ?_ ?_
    · refine sum_le_sum fun p h => ?_
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      exact (gcd_price hg (Nat.pos_of_ne_zero hb) (S p) hV (hs p ha)).trans
        (mul_le_mul_of_nonneg_left (hd p ha hb) (by positivity))
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hz (by positivity)

#print axioms pair_count
#print axioms mass_bound
end PrimeGap37.PreCenter
end
