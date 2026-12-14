import Target168PreSmallSquare
import Target168PreLargeSquare
import Target168PreUnitClass
/-! Both enumerations of backfill §4.5 on the same support. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

def hasSquare (x n : ℕ) := ∃ p : ℕ, (x:ℝ)^(0.089:ℝ)<p ∧ p*p ∣ n

def hitPrice (x q : ℕ) := 9*(x:ℝ)^(0.911:ℝ)*logCap x*(tau q/q) +
    4*(x:ℝ)^(0.4:ℝ)*tau q

theorem count_join {x q : ℕ} (hx : 1 ≤ (x:ℝ)) (hq : 0 < q) :
    3*(x:ℝ)^(0.911:ℝ)*logCap x/q + (x:ℝ)^(0.3:ℝ) +
      3*(x:ℝ)^(0.4:ℝ)*(tau q*(2*(x:ℝ)^(0.5:ℝ)/q+1)) ≤ hitPrice x q := by
  have ht := tau_one hq
  have ht0 := zero_lt_one.trans_le ht
  have hl : 1 ≤ logCap x := le_add_of_nonneg_right (Real.log_nonneg hx)
  have hl0 := zero_lt_one.trans_le hl
  have hh : (x:ℝ)^(0.4:ℝ)*(x:ℝ)^(0.5:ℝ) ≤ (x:ℝ)^(0.911:ℝ)*logCap x := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hx)]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num :
      (0.4:ℝ)+0.5 ≤ 0.911)).trans (le_mul_of_one_le_right (by positivity) hl)
  have h1 := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ tau q/q)
  have h2 : (x:ℝ)^(0.3:ℝ) ≤ (x:ℝ)^(0.4:ℝ)*tau q :=
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num :
      (0.3:ℝ) ≤ 0.4)).trans (le_mul_of_one_le_right (by positivity) ht)
  have h3 := le_mul_of_one_le_right
    (by positivity : 0 ≤ (x:ℝ)^(0.911:ℝ)*logCap x/q) ht
  unfold hitPrice
  simp only [div_eq_mul_inv] at h1 h3 ⊢
  linarith only [h1,h2,h3]

theorem repeat_count {x q a : ℕ} (hx : 1 ≤ (x:ℝ)) (hq : Squarefree q) (ha : a.Coprime q)
    (S : Finset ℕ) (hu : S ⊆ Icc 1 (3*x)) (hs : ∀ n ∈ S, hasSquare x n) :
    residueSum S (fun _ => (1:ℝ)) q a ≤ hitPrice x q := by
  let P := fun n : ℕ => ∃ p : ℕ, (x:ℝ)^(0.089:ℝ)<p ∧ (p:ℝ) ≤ (x:ℝ)^(0.3:ℝ) ∧ p*p ∣ n
  have h (n : ℕ) (hh : n ∈ S) : (n:ℝ) ≤ 3*x := by exact_mod_cast (mem_Icc.mp (hu hh)).2
  have he : residueSum S (fun _ => (1:ℝ)) q a =
      residueSum (S.filter P) (fun _ => (1:ℝ)) q a +
      residueSum (S.filter (fun n => ¬P n)) (fun _ => (1:ℝ)) q a := by
    unfold residueSum
    rw [sum_filter (s:=S),sum_filter (s:=S.filter P),sum_filter (s:=S.filter _),
      sum_filter_add_sum_filter_not]
  rw [he]
  refine (add_le_add (small_count hx (Nat.pos_of_ne_zero hq.ne_zero) ha _
    (fun n hn => h n (mem_filter.mp hn).1) (fun _ hh => (mem_filter.mp hh).2))
    (large_count hq ha (by positivity) (by positivity) _ ?_)).trans
      (count_join hx (Nat.pos_of_ne_zero hq.ne_zero))
  intro n hn
  obtain ⟨hn,hp⟩ := mem_filter.mp hn
  obtain ⟨p,hp',hd⟩ := hs n hn
  exact large_support hx (mem_Icc.mp (hu hn)).1 (h n hn)
    (lt_of_not_ge (fun h => hp ⟨p,hp',h,hd⟩)) hd
#print axioms count_join
#print axioms repeat_count

end PrimeGap37.PreX
end

