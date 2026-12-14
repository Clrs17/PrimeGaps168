import Target168Helmert

/-!
research/dhl38/target168_helm_highloss.md §§2–4, signed contribution
of the 13 original F3 deletion classes against the one-high direction.
H = 48 Delta is used as the unit in the tail tests.
-/
open Finset
noncomputable section
namespace PrimeGap37.HelmHighLoss
open PrimeGap37.Helmert

/-- A label box from the one-high direction. -/
def box (j : Tag) (p r : ℕ) :=
  ∃ i : Fin 37, 2952 ≤ j i ∧ j i < r ∧ ∀ k, k ≠ i → j k < p

def Cells (x : Point 5904) (t : Fin 37 → ℝ) :=
  ∀ i, ((x i).val : ℝ) ≤ t i ∧ t i ≤ ((x i).val : ℝ) + 1

/-- v i is the entire mass of the selected tail in owner i. -/
def hit (t v : Fin 37 → ℝ) (q : ℝ) (n : ℕ) :=
  (∀ i, 0 ≤ v i ∧ v i ≤ t i ∧ (v i ≠ 0 → q ≤ v i)) ∧
  n*q ≤ ∑ i, v i ∧ (16384 : ℝ) < 2 * ∑ i, v i + 3*q

theorem rank_small {x y : ℝ} (hx : x ≤ 2952)
    (h : 16384 < 2*x + 5*y) : 2096 < y := by linarith

theorem tensor_off {t v : Fin 37 → ℝ} {q : ℝ} {p r n : ℕ}
    {x : Point 5904} {j : Tag}
    (hc : Cells x t) (he : hit t v q n)
    (hl : (p : ℝ) < q)
    (hr : (n = 3 ∧ r = 5461) ∨ (n = 2 ∧ r = 4681))
    (hb : box j p r) : tensor j x = 0 := by
  obtain ⟨i, _, hi, hk⟩ := hb
  by_contra hne
  have support (k : Fin 37) : (x k).val ≤ j k := by
    by_contra! h
    apply hne
    exact prod_eq_zero (mem_univ k) (by simp [D, raw, h.ne', h.not_gt])
  obtain ⟨ht,hq,hw⟩ := he
  have cut (k : Fin 37) (hne' : k ≠ i) : v k = 0 := by
    by_contra hv
    have he' : ((x k).val : ℝ) + 1 ≤ p := by
      exact_mod_cast (Nat.succ_le_of_lt ((support k).trans_lt (hk k hne')))
    linarith only [he', (hc k).2, (ht k).2.1, (ht k).2.2 hv, hl]
  have hs : ∑ k, v k = v i := by
    rw [sum_eq_single i (fun k _ h => cut k h) (by simp)]
  have hti : ((x i).val : ℝ) + 1 ≤ r := by
    exact_mod_cast (Nat.succ_le_of_lt ((support i).trans_lt hi))
  rw [hs] at hq hw
  have hvr := (ht i).2.1.trans ((hc i).2.trans hti)
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hq hvr <;> linarith only [hq,hw,hvr]

def packet (A : Finset Tag) (c : Tag → ℝ) (x : Point 5904) :=
  ∑ j ∈ A, c j * tensor j x

theorem box_off {t v : Fin 37 → ℝ} {q : ℝ} {p r n : ℕ}
    {x : Point 5904} {A : Finset Tag} (c : Tag → ℝ)
    (hc : Cells x t) (he : hit t v q n) (hl : (p : ℝ) < q)
    (hr : (n = 3 ∧ r = 5461) ∨ (n = 2 ∧ r = 4681))
    (hb : ∀ j ∈ A, box j p r) : packet A c x = 0 := by
  exact sum_eq_zero fun j hj => by rw [tensor_off hc he hl hr (hb j hj),mul_zero]

theorem pair {A B : Finset Tag} {L : ℕ} (c : Tag → ℝ)
    (hA : ∀ j ∈ A, valid 5904 L j)
    (ha : B ⊆ A) :
    ∑ x, packet A c x * packet B c x = ∑ j ∈ B, c j ^ 2 := by
  have row (k : Tag) (hk : k ∈ B) :
      (∑ x : Point 5904, packet A c x * tensor k x) = c k := by
    simp only [packet, Finset.sum_mul A, mul_assoc]
    rw [sum_comm]
    calc
      _ = ∑ j ∈ A, c j * (if j = k then 1 else 0) := by
        refine sum_congr rfl fun j hj => ?_
        rw [← mul_sum, tensor_pair (hA j hj) (hA k (ha hk))]
      _ = _ := by simp [ha hk]
  calc
    _ = ∑ k ∈ B, c k * ∑ x : Point 5904, packet A c x * tensor k x := by
      unfold packet
      simp only [Finset.mul_sum B, Finset.mul_sum univ]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
    _ = _ := sum_congr rfl fun k hk => by rw [row k hk, sq]

theorem packet_loss {A B : Finset Tag} {L : ℕ} (c : Tag → ℝ)
    (hA : ∀ j ∈ A, valid 5904 L j)
    (ha : B ⊆ A) :
    (∑ x, (packet A c x - packet B c x)^2) =
    (∑ j ∈ A, c j ^ 2) - ∑ j ∈ B, c j ^ 2 := by
  have f (a b : ℝ) : (a-b)^2 = a*a - 2*(a*b) + b*b := by ring
  simp only [f, sum_add_distrib, sum_sub_distrib]
  rw [← mul_sum, pair c hA (Subset.refl _), pair c hA ha,
      pair c (fun j hj => hA j (ha hj)) (Subset.refl _)]
  ring

/-- Conditional signed sum on one group at a specified total cell.
    The first two inequalities come from the insertion probability
    and the original unprojected square in the same group. -/
theorem signed_block {A B : Finset Tag} {L : ℕ} (c : Tag → ℝ)
    (hA : ∀ j ∈ A, valid 5904 L j) (ha : B ⊆ A)
    (z F2 : Point 5904 → ℝ) (prob d b : ℝ) (hp : 0 ≤ prob)
    (hz : ∀ x, z x ^ 2 ≤ prob * F2 x)
    (hd : (∑ x, F2 x) ≤ d)
    (hoff : ∀ x, z x * packet B c x = 0)
    (hg : (∑ j ∈ A, c j ^ 2) ≤ 0.00039368183)
    (hb : b ≤ ∑ j ∈ B, c j ^ 2) :
    (∑ x, z x * packet A c x)^2 ≤ prob*d*(0.00039368183-b) := by
  have e₁ : (∑ x, z x ^ 2) ≤ prob*d := by
    calc
      _ ≤ ∑ x, prob * F2 x := sum_le_sum fun x _ => hz x
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hd hp
  have e₂ : (∑ x, (packet A c x - packet B c x)^2) ≤ 0.00039368183-b := by
    rw [packet_loss c hA ha]
    exact sub_le_sub hg hb
  have he (x : Point 5904) :
      z x * (packet A c x - packet B c x) = z x * packet A c x := by
    rw [mul_sub, hoff, sub_zero]
  have h := sum_mul_sq_le_sq_mul_sq univ z (fun x => packet A c x - packet B c x)
  simp only [he] at h
  exact h.trans (mul_le_mul e₁ e₂ (sum_nonneg fun x _ => sq_nonneg _)
     ((sum_nonneg fun x _ => sq_nonneg _).trans e₁))

def mass : Fin 13 → ℝ :=
  ![60068877/1000000000000000, 357649/62500000000000, 71364573/1000000000000000, 27128487/50000000000000, 2861481203/1000000000000000, 503650733/500000000000000, 664509309/500000000000000, 1574117403/1000000000000000, 401268883/250000000000000, 408748379/500000000000000, 338358379/1000000000000000, 6286971011/500000000000000, 1118245777/250000000000000]

def energy : Fin 13 → ℝ :=
  ![0, 466397/12500000000, 2365269/25000000000, 8001491/50000000000, 4353241/20000000000, 26293919/100000000000, 14065259/50000000000, 7435791/25000000000, 6223751/20000000000, 4038013/12500000000, 7958541/25000000000, 8754603/25000000000, 7958541/25000000000]

def probability : Fin 13 → ℝ :=
  ![1, 47/200, 4/25, 29/200, 127/1000, 31/500, 3/50, 11/200, 1/20, 7/200, 19/50, 3/25, 19/100]

def cross : Fin 13 → ℝ :=
  ![4862923547/1000000000000000, 692266063/1000000000000000, 923971411/500000000000000, 4287425101/1000000000000000, 7997938239/1000000000000000, 2857486603/1000000000000000, 2993499559/1000000000000000, 2886693689/1000000000000000, 2573028861/1000000000000000, 284337939/200000000000000, 3112387209/1000000000000000, 810139013/100000000000000, 1600364027/200000000000000]

set_option maxHeartbeats 1500000 in
theorem inputs (i : Fin 13) :
    0 ≤ cross i ∧ probability i * mass i * (0.00039368183-energy i) ≤ (cross i)^2 := by
  fin_cases i <;> norm_num [cross, probability, mass, energy]

theorem cross_sum :
    (∑ i : Fin 13, cross i) = (0.000051636491653 : ℝ) := by
  norm_num [Fin.sum_univ_succ, cross]

theorem thirteen (s : Fin 13 → ℝ)
    (h : ∀ i, s i ^ 2 ≤ probability i * mass i * (0.00039368183-energy i)) :
    |∑ i, s i| ≤ 0.000051636491653 := by
  rw [← cross_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hi := (h i).trans (inputs i).2
  apply le_of_sq_le_sq _ (inputs i).1
  rw [sq_abs]
  exact hi

/-- Independent of the Type III distribution estimate. -/
theorem extra_price (m tail g loss : ℝ)
    (hm : 0.00039372372 ≤ m)
    (ht : tail ≤ 0.000000146317) (hg : g ≤ 0.00039368183)
    (hl : loss ≤ 0.000051636491653) :
    0.00029700021 < 2*0.86857173*(m-tail-loss) - 0.86857173^2*g := by
  linarith only [hm,ht,hg,hl]

theorem budget_floor :
    (0.001737309971687 : ℝ) = 0.000308573581687 + 0.00113173618 + 0.00029700021 ∧
    (0.000019074894277644766 : ℝ) =
      0.001737309971687 - 0.001718235077409355234 := by norm_num

#print axioms rank_small
#print axioms tensor_off
#print axioms box_off
#print axioms pair
#print axioms packet_loss
#print axioms signed_block
#print axioms inputs
#print axioms cross_sum
#print axioms thirteen
#print axioms extra_price
#print axioms budget_floor

end PrimeGap37.HelmHighLoss
