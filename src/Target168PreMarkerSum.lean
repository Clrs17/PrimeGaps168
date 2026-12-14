import Target168PreMarker

/-! Last solution §5 (5), both centres, including τ(q)^7. The marker set
can be a union of thin layers, with a single occurrence per integer. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open UnifiedError
set_option maxHeartbeats 2000000

def joint (a : ℕ) (p : ℕ × ℕ) : ℝ := weight p.1 *
  ((if Nat.ModEq p.1 p.2 a then 1 else 0) +
    (if p.2.Coprime p.1 then 1/(p.1.totient:ℝ) else 0))

theorem joint_pos (a : ℕ) (p : ℕ × ℕ) : 0 ≤ joint a p := by
  unfold joint weight
  split_ifs <;> positivity

theorem joint_one (a q : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ S, joint a (q,n)*f n) = weight q*(residueSum S f q a + unitMean S f q) := by
  rw [residueSum,unitMean,sum_filter,sum_filter,sum_div,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  dsimp only [joint]
  split_ifs <;> ring

theorem joint_abs (a : ℕ) (Q S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ Q, weight q * absoluteError S f q a) =
      ∑ p ∈ Q ×ˢ S, joint a p*|f p.2| := by
  rw [sum_product]
  exact sum_congr rfl fun q _ => (joint_one a q S (fun n => |f n|)).symm

def exceptional (D : Finset ℕ) (n : ℕ) : ℝ :=
  if ∃ d ∈ D, d ∣ n then 1 else 0

def markerPrice (Q D : Finset ℕ) (Y : ℝ) : ℝ :=
  2*Y*(∑ d ∈ D, 1/(d:ℝ))*(∑ q ∈ Q, weight q/q) + 2*D.card*(∑ q ∈ Q, weight q)

theorem marker_total (a : ℕ) (Q S D : Finset ℕ) {Y : ℝ}
    (hy : 0 ≤ Y) (hs : ∀ n ∈ S, (n:ℝ) ≤ Y)
    (hq : ∀ q ∈ Q, 0 < q ∧ a.Coprime q) (hd : ∀ d ∈ D, 0 < d) :
    (∑ p ∈ Q ×ˢ S, joint a p*exceptional D p.2) ≤ markerPrice Q D Y := by
  have h (n : ℕ) : exceptional D n ≤ ∑ d ∈ D, mark d n := by
    have h0 (d : ℕ) (_ : d ∈ D) : 0 ≤ mark d n := by unfold mark; split <;> norm_num
    unfold exceptional
    split
    next h1 =>
      obtain ⟨d,hd,hdiv⟩ := h1
      simpa [mark,hdiv] using single_le_sum h0 hd
    exact sum_nonneg h0
  rw [sum_product,markerPrice,mul_sum (s:=Q),mul_sum (s:=Q),← sum_add_distrib]
  refine sum_le_sum fun q hq' => ?_
  refine (sum_le_sum (s:=S) (fun n _ => mul_le_mul_of_nonneg_left (h n)
    (joint_pos a (q,n)))).trans ?_
  simp only [mul_sum (s:=D)]
  rw [sum_comm]
  obtain ⟨hp,ha⟩ := hq q hq'
  refine le_trans (b:=∑ d ∈ D, weight q*(Y/d/q+1+(Y/d/q+1))) ?_ ?_
  · refine sum_le_sum fun d h' => ?_
    rw [joint_one]
    exact mul_le_mul_of_nonneg_left (add_le_add (true_mark hp (hd d h') ha S hy hs)
      (unit_mark hp (hd d h') S hy hs)) (by unfold weight; positivity)
  · have h1 (d : ℕ) : weight q*(Y/d/q+1+(Y/d/q+1)) =
        (2*Y*(1/d)*(weight q/q)) + 2*weight q := by ring
    simp only [h1,sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)

def divisorWeight (r : ℕ) (L : ℝ) (n : ℕ) := (n.divisors.card:ℝ)^r*L^r
def moment (Q S : Finset ℕ) (a r : ℕ) (L : ℝ) :=
  ∑ p ∈ Q ×ˢ S, joint a p * (divisorWeight r L p.2)^2

theorem exceptional_cost (a r : ℕ) (Q S D : Finset ℕ) {Y L : ℝ}
    (hy : 0 ≤ Y) (hs : ∀ n ∈ S, (n:ℝ) ≤ Y)
    (hq : ∀ q ∈ Q, 0 < q ∧ a.Coprime q) (hd : ∀ d ∈ D, 0 < d)
    (f : ℕ → ℝ) (hf : ∀ n ∈ S, |f n| ≤ divisorWeight r L n * exceptional D n) :
    (∑ q ∈ Q, weight q * absoluteError S f q a) ≤
      Real.sqrt (moment Q S a r L * markerPrice Q D Y) := by
  let X := fun p : ℕ × ℕ => Real.sqrt (joint a p) * divisorWeight r L p.2
  let Z := fun p : ℕ × ℕ => Real.sqrt (joint a p) * exceptional D p.2
  have hx : (∑ p ∈ Q ×ˢ S, X p^2) = moment Q S a r L := by
    refine sum_congr rfl fun p _ => ?_
    dsimp only [X]
    rw [mul_pow,Real.sq_sqrt (joint_pos a p)]
  have hz : (∑ p ∈ Q ×ˢ S, Z p^2) ≤ markerPrice Q D Y := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (marker_total a Q S D hy hs hq hd)
    intro p _
    dsimp only [Z]
    rw [mul_pow,Real.sq_sqrt (joint_pos a p)]
    unfold exceptional
    split <;> norm_num
  rw [joint_abs]
  refine le_trans (b:=∑ p ∈ Q ×ˢ S, X p*Z p) ?_ ?_
  · refine sum_le_sum fun p hp => ?_
    refine (mul_le_mul_of_nonneg_left (hf p.2 (mem_product.mp hp).2) (joint_pos a p)).trans_eq ?_
    dsimp only [X,Z]
    rw [mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),← sq,Real.sq_sqrt (joint_pos a p)]
  · apply Real.le_sqrt_of_sq_le
    rw [← hx]
    exact (sum_mul_sq_le_sq_mul_sq _ X Z).trans
      (mul_le_mul_of_nonneg_left hz (by positivity))

#print axioms joint_abs
#print axioms marker_total
#print axioms exceptional_cost
end PrimeGap37.PreX
end
