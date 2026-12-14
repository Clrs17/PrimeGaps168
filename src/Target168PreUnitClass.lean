import Target168PreSpan
/-! Exact coprime average over primitive classes, for large square
bounds and short free divisors. No φ(q) rounding loss. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem proj_unit {q : ℕ} (hq : 0 < q) (b : (ZMod q)ˣ) :
    b.val.val.Coprime q := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  exact b.isUnit

theorem full_unit {q : ℕ} (hq : 0 < q) [NeZero q] (S : Finset ℕ) (F : ℕ → ℝ) :
    unitMean S F q =
      (∑ u : (ZMod q)ˣ, residueSum S F q u.val.val)/(q.totient:ℝ) := by
  rw [unitMean,← sum_fiberwise_of_maps_to (fun n _ => mem_univ (residueUnit q n))]
  apply congrArg (· / (q.totient:ℝ))
  refine sum_congr rfl fun u _ => sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hs,hu⟩,he⟩
    rw [residueUnit,dite_eq_left hu] at he
    exact ⟨hs,by rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,
      ← he,ZMod.coe_unitOfCoprime]⟩
  · rintro ⟨hs,he⟩
    have hh : n.Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one,he.gcd_eq]
      exact (proj_unit hq u).gcd_eq_one
    refine ⟨⟨hs,hh⟩,?_⟩
    rw [residueUnit,dite_eq_left hh]
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime,← ZMod.natCast_zmod_val u.val,ZMod.natCast_eq_natCast_iff]
    exact he

theorem unit_bound {q : ℕ} (hq : 0 < q) (S : Finset ℕ) (F : ℕ → ℝ)
    {K : ℝ} (h : ∀ b : ℕ, b.Coprime q → residueSum S F q b ≤ K) : unitMean S F q ≤ K := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [full_unit hq,div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))]
  refine (sum_le_sum fun b _ => h b.val.val (proj_unit hq b)).trans_eq ?_
  rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,mul_comm]

theorem dev_bound {q a : ℕ} (hq : 0 < q) (S : Finset ℕ) (F : ℕ → ℝ)
    {K : ℝ} (h : ∀ b : ℕ, b.Coprime q → |residueSum S F q a - residueSum S F q b| ≤ K) :
    |discrepancy S F q a| ≤ K := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr hq)
  rw [discrepancy,full_unit hq,← mul_div_cancel_right₀ (residueSum S F q a) ht.ne',
    ← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  have he : (q.totient:ℝ) * residueSum S F q a =
      ∑ _u : (ZMod q)ˣ, residueSum S F q a := by
    rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  rw [mul_comm (residueSum S F q a),he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun b _ => h b.val.val (proj_unit hq b)).trans_eq ?_
  rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,mul_comm]
#print axioms full_unit
#print axioms unit_bound
#print axioms dev_bound

end PrimeGap37.PreX
end

