import Target168PreRowsWOriginal
/-! The L supplied to rows_ready agrees on each observed key with the
unexpanded shared CRT factor of 182, including the true unit-label masks.
This file does not call rows_ready. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreShared
open PreW PreRows
variable {N e : ℕ}
set_option maxHeartbeats 2300000

theorem actual_eq (G : ℕ+) (a : Sample G.val e) (he : 0 < e) (j : Coherent)
    (m n : Fin N → ℕ) (x y : Fin N) :
    actual G e j m n (group a) x y =
      if Nat.Coprime (m x) (a.s.val*G.val) ∧ Nat.Coprime (n y) (a.s.val*G.val) then
        ∏ p ∈ (a.s.val*G.val).primeFactors, original a j (m x) (n y) p
      else 0 := by
  have hc := (split_coprime a).symm
  have hr : 0 < a.s.val*G.val/e :=
    Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos a.s.property G.property) a.edvd) he
  have hp : (a.s.val*G.val).primeFactors =
      e.primeFactors ∪ (a.s.val*G.val/e).primeFactors := by
    rw [← Nat.primeFactors_mul he.ne' hr.ne', Nat.mul_div_cancel' a.edvd]
  have hs : (group a).1 = a.s.val := rfl
  simp only [actual,hs,mask,source,primitive,kept,mem_filter,mem_univ,true_and]
  split
  next h =>
    rw [hp,prod_union hc.disjoint_primeFactors]
    congr 1
    · exact prod_congr rfl (fun _ h' => (original_inactive a j _ _
        G.property he h' h.1 h.2).symm)
    · exact prod_congr rfl (fun _ h' => (original_active a j _ _
        G.property he h').symm)
  next => exact mul_zero _

theorem e_eq (G : ℕ+) (a : Sample G.val e) :
    Nat.gcd ((e:ℤ)*a.c₀).natAbs (a.s.val*G.val) = e := by
  have h : a.s.val*G.val = e*(a.s.val*G.val/e) := (Nat.mul_div_cancel' a.edvd).symm
  rw [Int.natAbs_mul,Int.natAbs_natCast,h,Nat.gcd_mul_left,a.primitive.gcd_eq_one,mul_one]

theorem unit_labels (G : ℕ+) (a : Sample G.val e) {m n p : ℕ}
    (hp : p ∈ (a.s.val*G.val).primeFactors)
    (hm : Nat.Coprime m (a.s.val*G.val)) (hn : Nat.Coprime n (a.s.val*G.val)) :
    (atUnit p m).val = (m:ZMod p) ∧ (atUnit p n).val = (n:ZMod p) ∧
      (atUnit p a.u.val).val = (a.u.val:ZMod p) ∧
      (atUnit p a.v.val).val = (a.v.val:ZMod p) ∧
      (atUnit p (a.s.val*G.val/p)).val = ((a.s.val*G.val/p:ℕ):ZMod p) := by
  have h := Nat.dvd_of_mem_primeFactors hp
  have hh := inverse_unit a h
  exact ⟨at_val (hm.coprime_dvd_right h),at_val (hn.coprime_dvd_right h),
    at_val hh.1,at_val hh.2.1,at_val hh.2.2⟩

end PrimeGap37.PreShared
end

