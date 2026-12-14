import Target168PreLargeGateCount
import Target168PreWindow
/-! First take each original threshold as a whole, then the union
over the coarse keys. The two centres use precisely the same set. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

theorem gate_joint {x q a : ℕ} {Y δ D : ℝ} (hq : 0 < q) (ha : a.Coprime q)
    (hy : 0 < Y) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hδ : δ ≤ D)
    (hc : (q:ℝ) ≤ D*Y) (S M : Finset ℕ) (hs : S ⊆ Icc 1 (3*x))
    (hm : ∀ d ∈ M, |(d:ℝ)-Y| ≤ δ*Y) :
    (∑ n ∈ S, joint a (q,n) * exceptional M n) ≤ 36*x*D*(weight q/q) := by
  let P := fun n : ℕ => ∃ d ∈ M, d ∣ n
  let U := S.filter P
  have hq' : 0 < (q:ℝ) := by positivity
  have price : 6*x/Y*(2*δ*Y/q+1) ≤ 18*x*D/q := by
    have h1 : 2*δ*Y/(q:ℝ)+1 ≤ 3*D*Y/q := by
      rw [div_add_one hq'.ne',div_le_div_iff_of_pos_right hq']
      nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6*(x:ℝ)/Y)).trans_eq
      (by field_simp; ring)
  have h (b : ℕ) (hb : b.Coprime q) : residueSum U (fun _ => (1:ℝ)) q b ≤ 18*x*D/q :=
    (gate_count hq hb hy hd hd' U M ((filter_subset _ _).trans hs) hm
      (fun _ h => (mem_filter.mp h).2)).trans price
  have he : (∑ n ∈ S, joint a (q,n) * exceptional M n) =
      ∑ n ∈ U, joint a (q,n) * 1 := by
    unfold U
    rw [sum_filter]
    exact sum_congr rfl fun n _ => by
      unfold exceptional
      split <;> simp
  rw [he,joint_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add (h a ha) (unit_bound hq U _ h))
    (by unfold weight; positivity : 0 ≤ weight q)).trans_eq ?_
  ring

theorem cover_square {ι : Type*} (I : Finset ι) (M : ι → Finset ℕ) (n : ℕ) :
    exceptional (I.biUnion M) n ^ 2 ≤ ∑ l ∈ I, exceptional (M l) n := by
  have hn (l : ι) (_ : l ∈ I) : 0 ≤ exceptional (M l) n := by
    unfold exceptional; split <;> norm_num
  by_cases h : ∃ d ∈ I.biUnion M, d ∣ n
  · rw [exceptional,ite_eq_left h,one_pow]
    obtain ⟨d,hd,hdiv⟩ := h
    obtain ⟨l,hl,hm⟩ := mem_biUnion.mp hd
    have h' : exceptional (M l) n = 1 := by unfold exceptional; exact ite_eq_left ⟨d,hm,hdiv⟩
    exact h'.symm.le.trans (single_le_sum hn hl)
  rw [exceptional,ite_eq_right h]
  simpa using sum_nonneg hn

theorem gate_union {ι : Type*} {x a : ℕ} {δ D : ℝ} {Q : Finset ℕ}
    (hQ : Q ⊆ Icc 1 x) (ha : ∀ q ∈ Q, a.Coprime q)
    (I : Finset ι) (M : ι → Finset ℕ) (Y : ι → ℝ) (S : Finset ℕ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hδ : δ ≤ D)
    (hy : ∀ l ∈ I, 0 < Y l) (ht : ∀ q ∈ Q, ∀ l ∈ I, (q:ℝ) ≤ D*Y l)
    (hm : ∀ l ∈ I, ∀ d ∈ M l, |(d:ℝ)-Y l| ≤ δ*Y l) (hs : S ⊆ Icc 1 (3*x)) :
    (∑ p ∈ Q ×ˢ S, joint a p * exceptional (I.biUnion M) p.2 ^ 2) ≤
      8*x*(6*I.card*D)*logCap x^(2^7:ℕ) := by
  have hw : (∑ q ∈ Q, weight q/q) ≤ logCap x^(2^7:ℕ) :=
    (sum_le_sum_of_subset_of_nonneg hQ (fun q _ _ => by unfold weight; positivity)).trans
      (PrimeGap186.sum_card_divisors_pow_div_le_log_pow 7 x)
  have hp : 0 ≤ D := hd.trans hδ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [sum_product,mul_sum]
  refine sum_le_sum fun q hq => ?_
  refine (sum_le_sum (s:=S) fun n _ => mul_le_mul_of_nonneg_left (cover_square I M n)
    (joint_pos a (q,n))).trans ?_
  simp only [mul_sum (s:=I)]
  rw [sum_comm]
  refine (sum_le_sum (fun l hl => gate_joint (mem_Icc.mp (hQ hq)).1 (ha q hq)
    (hy l hl) hd hd' hδ (ht q hq l hl) S (M l) hs (hm l hl))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hn : 0 ≤ (I.card:ℝ)*x*D*(weight q/q) := by unfold weight; positivity
  linarith only [hn]

#print axioms gate_union

#print axioms gate_joint
#print axioms cover_square

end PrimeGap37.PreX
end
