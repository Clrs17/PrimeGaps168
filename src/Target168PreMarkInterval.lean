import Target168PreSpan
/-! target168_rough_inverse, free short divisor. The modulus is qd on
the original interval, and all reduced classes agree up to rounding. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem card_shift (l h q a b : ℕ) (hq : 0 < q) :
    ((Ico l h).filter (fun n => Nat.ModEq q n a)).card ≤
      ((Ico l h).filter (fun n => Nat.ModEq q n b)).card + 2 := by
  let F := fun n c : ℕ => ((n:ℚ) - c)/q
  have hh : F h a - F l a = F h b - F l b := by unfold F; ring
  have ht : ((⌈F h a⌉ - ⌈F l a⌉ : ℤ) : ℚ) ≤ (⌈F h b⌉ - ⌈F l b⌉ + 2 : ℚ) := by
    push_cast
    linarith [Int.le_ceil (F l a),Int.ceil_lt_add_one (F h a),
      Int.le_ceil (F h b), Int.ceil_lt_add_one (F l b)]
  have hi : ⌈F h a⌉ - ⌈F l a⌉ ≤ ⌈F h b⌉ - ⌈F l b⌉ + 2 := by exact_mod_cast ht
  have ha := Nat.Ico_filter_modEq_card l h hq a
  have hb := Nat.Ico_filter_modEq_card l h hq b
  unfold F at hi
  omega

theorem residue_mark_eq {q d : ℕ} (h : q.Coprime d) (l r a : ℕ) :
    residueSum (Icc l r) (mark d) q a =
      (((Ico l (r+1)).filter (fun n => Nat.ModEq (q*d) n
        (Nat.chineseRemainder h a 0).val)).card:ℝ) := by
  let z := Nat.chineseRemainder h a 0
  rw [residueSum,show mark d = fun n => if d ∣ n then (1:ℝ) else 0 from rfl,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext n
  simp only [mem_filter,mem_Icc,mem_Ico,Nat.lt_succ_iff,
    ← Nat.modEq_and_modEq_iff_modEq_mul h,← Nat.modEq_zero_iff_dvd]
  exact ⟨fun ⟨⟨hh,ha⟩,hd⟩ => ⟨hh,ha.trans z.property.1.symm,hd.trans z.property.2.symm⟩,
    fun ⟨hh,ha,hd⟩ => ⟨⟨hh,ha.trans z.property.1⟩,hd.trans z.property.2⟩⟩

theorem mark_shift {q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (l r a b : ℕ) (ha : a.Coprime q) :
    residueSum (Icc l r) (mark d) q a ≤ residueSum (Icc l r) (mark d) q b + 2 := by
  by_cases h : q.Coprime d
  · rw [residue_mark_eq h,residue_mark_eq h]
    exact_mod_cast card_shift l (r+1) (q*d) (Nat.chineseRemainder h a 0).val
      (Nat.chineseRemainder h b 0).val (Nat.mul_pos hq hd)
  have he : residueSum (Icc l r) (mark d) q a = 0 := by
    refine sum_eq_zero fun n hn => ?_
    have hh := (mem_filter.mp hn).2
    have hc : n.Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one,hh.gcd_eq]; exact ha.gcd_eq_one
    exact ite_eq_right (fun h' => h (hc.coprime_dvd_left h').symm)
  rw [he]
  apply add_nonneg _ (by norm_num)
  exact sum_nonneg fun n _ => by unfold mark; split <;> norm_num
#print axioms card_shift
#print axioms residue_mark_eq
#print axioms mark_shift

end PrimeGap37.PreX
end

