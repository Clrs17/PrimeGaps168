import Target168PreInitial
/-! target168_rough_initial §1, target168_last_solution (6).
Ordered r,s,t and the complementary short variable m. The same global a
is used in both centres for the integer convolution. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PrePoisson
open UnifiedError
set_option maxHeartbeats 1400000
def coeff (a : FreeAxis) (n : ℕ) := a.F ((n:ℝ)/a.N)
def ordered (ms : Finset ℕ+) (α : ℕ+ → ℂ) (x y z : FreeAxis) (n : ℕ) : ℂ :=
  ∑ m ∈ ms, ∑ r ∈ x.I, ∑ s ∈ y.I, ∑ t ∈ z.I,
    if n = m.val*(r*s*t) then α m * (coeff x r * coeff y s * coeff z t) else 0

def physical (q a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ) (x y z : FreeAxis) : ℂ :=
  ∑ m ∈ ms, α m * integerSum q a m.val x.F y.F z.F x.N y.N z.N x.I y.I z.I

theorem ordered_sum (q a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ) (x y z : FreeAxis)
    (S : Finset ℕ)
    (hs : ∀ m ∈ ms, ∀ r ∈ x.I, ∀ s ∈ y.I, ∀ t ∈ z.I, m.val*(r*s*t) ∈ S) :
    (∑ n ∈ S, detect q a n * ordered ms α x y z n) = physical q a ms α x y z := by
  unfold ordered physical integerSum
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hy => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  simp only [mul_ite,mul_zero,sum_ite_eq',ite_eq_left (hs m hm r hr s hy t ht),coeff]
  ring

theorem ordered_window (q a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ) (x y z : FreeAxis)
    (S : Finset ℕ) (f : ℕ → ℝ)
    (hs : ∀ m ∈ ms, ∀ r ∈ x.I, ∀ s ∈ y.I, ∀ t ∈ z.I, m.val*(r*s*t) ∈ S)
    (hf : ∀ n ∈ S, (f n:ℂ) = ordered ms α x y z n) :
    (discrepancy S f q a : ℂ) = physical q a ms α x y z := by
  rw [PreX.discrepancy_eq,Complex.ofReal_sum,← ordered_sum q a ms α x y z S hs]
  refine sum_congr rfl fun n hn => ?_
  simp [detect,hf n hn,apply_ite Complex.ofReal]

def liveClass (q : ℕ+) (a : ℕ) (ha : a.Coprime q.val) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
    (x y z : FreeAxis) (t : ℝ) : ℂ :=
  ∑ m ∈ ms, if hm : m.val.Coprime q.val then α m *
    fullClass q (ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime m hm) x y z t else 0

theorem ordered_error (q : ℕ+) (a : ℕ) (ha : a.Coprime q.val) (ms : Finset ℕ+)
    (α : ℕ+ → ℂ) (x y z : FreeAxis) {X ε E L : ℝ} (hX : 0 < X) (hE : 0 ≤ E)
    (hcap : ∀ b ∈ ({x,y,z} : Finset FreeAxis), b.sup + E ≤ L ∧
      ∃ J, tailCost b.F J q.val b.N (X^(ε/2)/2) ≤ E) :
    ‖physical q.val a ms α x y z -
     (liveClass q a ha ms α x y z (X^(ε/2)) -
       removed X ε x.N y.N z.N (fun _ _ => x.ft) (fun _ _ => y.ft) (fun _ _ => z.ft)
         (fun _ m => α m) ms q)‖ ≤ (∑ m ∈ ms, ‖α m‖) * (6*(q.val.totient:ℝ)^2 * L^2 * E) := by
  rw [physical,liveClass,removed,← sum_sub_distrib,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  by_cases hm : m.val.Coprime q.val
  · rw [dite_eq_left hm,ite_eq_left hm,← mul_sub,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (poisson_three q a m ha hm x y z
      (Real.rpow_pos_of_pos hX (ε/2)) hE hcap) (norm_nonneg _)
  · rw [dite_eq_right hm,ite_eq_right hm,integer_nonunit a m ha hm,mul_zero,sub_zero,sub_zero,norm_zero]
    positivity

#print axioms ordered_sum
#print axioms ordered_window
#print axioms ordered_error
end PrimeGap37.PrePoisson
end
