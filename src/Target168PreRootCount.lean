import Target168PreSpan
/-! Backfill audit §4.5 (25). Large repeated prime p: on fixing the
complement, divide the roots by the gcd of the sum with a fixed root.
There are at most τ(q) classes for the original squarefree q. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem sign_root {q p u v r : ℕ} (h : p.Prime) (hd : p ∣ q)
    (hu : Nat.ModEq q (u*u) (r*r)) (hv : Nat.ModEq q (v*v) (r*r))
    (he : Nat.gcd q (u+r) = Nat.gcd q (v+r)) : Nat.ModEq p u v := by
  let _ : Fact p.Prime := ⟨h⟩
  have hiff (w : ℕ) : p ∣ Nat.gcd q (w+r) ↔ (w:ZMod p) = -(r:ZMod p) := by
    rw [Nat.dvd_gcd_iff,and_iff_right hd,← ZMod.natCast_eq_zero_iff,Nat.cast_add,
      eq_neg_iff_add_eq_zero]
  have hz (w : ℕ) (h' : Nat.ModEq q (w*w) (r*r)) :
      (w:ZMod p) = r ∨ (w:ZMod p) = -(r:ZMod p) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [sq,sq,← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
    exact h'.of_dvd hd
  rw [← ZMod.natCast_eq_natCast_iff]
  by_cases hh : p ∣ Nat.gcd q (u+r)
  · exact ((hiff u).mp hh).trans ((hiff v).mp (he ▸ hh)).symm
  exact ((hz u hu).resolve_right (mt (hiff u).mpr hh)).trans
    ((hz v hv).resolve_right (mt (hiff v).mpr (he ▸ hh))).symm

theorem same_root {q u v r : ℕ} (hq : Squarefree q)
    (hu : Nat.ModEq q (u*u) (r*r)) (hv : Nat.ModEq q (v*v) (r*r))
    (he : Nat.gcd q (u+r) = Nat.gcd q (v+r)) : Nat.ModEq q u v := by
  rw [Nat.modEq_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  by_cases h : ((v:ℤ)-u).natAbs = 0
  · rw [h]; exact dvd_zero _
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hq]
  rw [Nat.prod_primeFactors_dvd_iff h]
  intro p hp
  have hh := sign_root (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    hu hv he
  rw [Nat.modEq_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hh
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hh,h⟩

theorem roots_cap {q : ℕ} (hq : Squarefree q) (S : Finset ℕ)
    {P : ℝ} (hp : 0 ≤ P) (hs : ∀ u ∈ S, (u:ℝ) ≤ P)
    (hr : ∀ u ∈ S, ∀ r ∈ S, Nat.ModEq q (u*u) (r*r)) :
    (S.card:ℝ) ≤ tau q*(P/q+1) := by
  by_cases hn : S.Nonempty
  · obtain ⟨r,h⟩ := hn
    have hc : S.card ≤ (q.divisors ×ˢ range (⌊P/q⌋₊ + 1)).card := by
      apply card_le_card_of_injOn (fun u => (Nat.gcd q (u+r),u/q))
      · intro u hu
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne_zero⟩,
          by simpa using mark_range (Nat.pos_of_ne_zero hq.ne_zero) (d:=1) (by decide) (hs u hu)⟩
      · intro u hu v hv he
        have hmod := same_root hq (hr u hu r h) (hr v hv r h) (congrArg Prod.fst he)
        have hdiv : u/q=v/q := congrArg Prod.snd he
        have hh := Nat.div_add_mod u q
        rw [hdiv,show u%q = v%q from hmod,Nat.div_add_mod] at hh
        exact hh.symm
    rw [card_product,card_range] at hc
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.floor_le (by positivity)) _) (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    unfold tau
    positivity
#print axioms sign_root
#print axioms same_root
#print axioms roots_cap

end PrimeGap37.PreX
end

