import Target168HelmCertReplayPeriod

section


/-! target168_helmcert_audit.md §9. The exact local 74-state factors
are expanded on residue classes after removing their constant term. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Interval
noncomputable section
open Box (Owner)
open Local (State positions factors count localScale)
variable {p : ℕ} {i : Owner}

def atom (a b : State i) (z : ZMod p) : ℝ :=
  factors (positions a) z * factors (positions b) z
def base (p : ℕ) (a b : State i) : ℝ :=
  1/((p:ℝ)-1)^((positions a).card+(positions b).card)

theorem local_expansion (hp : 168 < p) (a b : State i) (z : ZMod p) :
    atom a b z - base p a b =
      ((p:ℝ)^2*(count (positions a) z * count (positions b) z) -
        ((p:ℝ)*count (positions a) z + (p:ℝ)*count (positions b) z)) /
        ((p:ℝ)-1)^((positions a).card+(positions b).card) := by
  rw [atom,Local.product hp,Local.product hp,div_mul_div_comm,←pow_add,base,←sub_div]
  congr 1
  ring

theorem nonneg_count (S : Finset Owner) (z : ZMod p) : 0 ≤ count S z :=
  sum_nonneg fun _ _ => by unfold Local.hit; split_ifs <;> norm_num

theorem local_bound (hp : 168 < p) (a b : State i) (z : ZMod p) :
    |atom a b z - base p a b| ≤
      ((p:ℝ)^2*(count (positions a) z * count (positions b) z) +
        ((p:ℝ)*count (positions a) z + (p:ℝ)*count (positions b) z)) /
        ((p:ℝ)-1)^((positions a).card+(positions b).card) := by
  have ht : (168:ℝ) < p := by exact_mod_cast hp
  have hu : 0 < (p:ℝ)-1 := by linarith
  have ha := nonneg_count (positions a) z
  have hb := nonneg_count (positions b) z
  rw [local_expansion hp,abs_div,abs_of_pos (pow_pos hu _)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)])

theorem binomial_bound (u : ℝ) (hu : 0 ≤ u) (m c : ℕ)
    (hm : m ≤ 4) (hc : 2*c ≤ m) :
    1+u*m+u^2*c ≤ (u+1)^m := by
  have h : c ≤ 2 := by omega
  interval_cases m <;> interval_cases c <;> first | omega | norm_num
  all_goals nlinarith [pow_nonneg hu 2,pow_nonneg hu 3,pow_nonneg hu 4]

theorem ratio_bound (hp : 168 < p) (m c : ℕ) (hm : m ≤ 4) (hc : 2*c ≤ m) :
    (1+(p:ℝ)*m+(p:ℝ)^2*c)/((p:ℝ)-1)^m ≤ (localScale p)^8 := by
  have ht : (168:ℝ) < p := by exact_mod_cast hp
  have hu : 0 < (p:ℝ)-1 := by linarith
  have hl : 1 ≤ localScale p := le_add_of_nonneg_right (by positivity)
  have h₁ : ((p:ℝ)+1)/((p:ℝ)-1) ≤ (localScale p)^2 := by
    unfold localScale
    field_simp
    nlinarith
  refine le_trans (div_le_div_of_nonneg_right
    (binomial_bound _ (Nat.cast_nonneg p) m c hm hc) (pow_nonneg hu.le m)) ?_
  rw [←div_pow]
  refine le_trans (pow_le_pow_left₀ (by positivity) h₁ m) ?_
  rw [←pow_mul]
  exact pow_le_pow_right₀ hl (by omega)

variable [NeZero p]
theorem allowance (hp : 168 < p) (a b : State i) :
    |base p a b| + ∑ z : ZMod p, |atom a b z - base p a b| ≤ (localScale p)^8 := by
  let S := positions a
  let T := positions b
  have hm : S.card+T.card ≤ 4 := Nat.add_le_add (Local.order a) (Local.order b)
  have hc : 2*(S∩T).card ≤ S.card+T.card := by
    have h₁ : (S∩T).card ≤ S.card := card_le_card inter_subset_left
    have h₂ : (S∩T).card ≤ T.card := card_le_card inter_subset_right
    omega
  have ht : (168:ℝ) < p := by exact_mod_cast hp
  have hu : 0 < (p:ℝ)-1 := by linarith
  refine le_trans (add_le_add le_rfl (sum_le_sum fun z _ => local_bound hp a b z)) ?_
  refine le_trans ?_ (ratio_bound hp _ _ hm hc)
  rw [base,abs_of_nonneg (by positivity),←sum_div,sum_add_distrib,sum_add_distrib,
    ←mul_sum,Local.collision hp,←mul_sum,Local.single,←mul_sum,Local.single,←add_div]
  dsimp only [S,T]
  push_cast
  exact le_of_eq (by ring)

#print axioms local_expansion
#print axioms nonneg_count
#print axioms local_bound
#print axioms binomial_bound
#print axioms ratio_bound
#print axioms allowance
end
end PrimeGap37.Helmert.Interval

end

section


/-! target168_helmcert_audit.md §9. Single progression counts and
a prime-by-prime CRT identity for the actual pair of 74-state records.
The first lemma adapts PrimeGaps186:180024–180056 to the integer Ico. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Interval
noncomputable section
open Box (Owner)
open Local (Config Index)
open Harmonic (wheel)
variable {x W M : ℕ} {i : Owner}

theorem wheel_error (x b : ℕ) (hm : 0 < M) :
    |((wheel x M b).card:ℝ) - (x:ℝ)/M| ≤ 1 := by
  let u : ℚ := (((2*x:ℕ):ℚ)-b)/M
  let v : ℚ := ((x:ℚ)-b)/M
  have hq : (0:ℚ) < M := by exact_mod_cast hm
  have hvu : v ≤ u := by
    dsimp [u,v]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (by exact_mod_cast (show x ≤ 2*x by omega)) _) hq.le
  have hd : 0 ≤ (⌈u⌉:ℤ)-⌈v⌉ := sub_nonneg.mpr (Int.ceil_mono hvu)
  have hcard : ((wheel x M b).card:ℤ) = (⌈u⌉:ℤ)-⌈v⌉ := by
    change (({n ∈ Ico x (2*x) | Nat.ModEq M n b}.card):ℤ) = _
    simpa only [max_eq_left hd,u,v] using Nat.Ico_filter_modEq_card x (2*x) hm b
  have hr : ((wheel x M b).card:ℝ) = (((⌈u⌉:ℤ)-⌈v⌉:ℤ):ℝ) := by exact_mod_cast hcard
  have he : |((⌈u⌉:ℚ)-⌈v⌉) - (u-v)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil u,Int.ceil_lt_add_one u,Int.le_ceil v,Int.ceil_lt_add_one v]
  have ht : |(((⌈u⌉:ℤ)-⌈v⌉:ℤ):ℝ) - ((u-v:ℚ):ℝ)| ≤ 1 := by exact_mod_cast he
  have huv : ((u-v:ℚ):ℝ) = (x:ℝ)/M := by
    dsimp [u,v]
    push_cast
    ring
  rw [hr,←huv]
  exact ht

def combined {p : ℕ} (h : Nat.Coprime M p) (b : ℕ) (z : ZMod p) : ℕ :=
  (Nat.chineseRemainder h b z.val).val

theorem refine_wheel {p : ℕ} [NeZero p] (h : Nat.Coprime M p) (b : ℕ) (z : ZMod p) :
    (wheel x M b).filter (fun n : ℕ => (n : ZMod p) = z) = wheel x (M*p) (combined h b z) := by
  ext n
  simp only [wheel,mem_filter]
  have hz : (n : ZMod p) = z ↔ Nat.ModEq p n z.val := by
    rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  have hh := (Nat.chineseRemainder h b z.val).property
  rw [and_assoc,hz]
  apply and_congr_right
  intro _
  change Nat.ModEq M n b ∧ Nat.ModEq p n z.val ↔ Nat.ModEq (M*p) n (combined h b z)
  rw [←Nat.modEq_and_modEq_iff_modEq_mul h]
  exact ⟨fun q => ⟨q.1.trans hh.1.symm,q.2.trans hh.2.symm⟩,
    fun q => ⟨q.1.trans hh.1,q.2.trans hh.2⟩⟩

def part (a b : Config x W i) (S : Finset (Index x W)) (n : ℕ) : ℝ :=
  ∏ p ∈ S, atom (a p) (b p) (n : ZMod p.val)
def average (a b : Config x W i) (S : Finset (Index x W)) : ℝ :=
  ∏ p ∈ S, Local.K p (a p) (b p)
def delta (a b : Config x W i) (S : Finset (Index x W)) (M r : ℕ) : ℝ :=
  (∑ n ∈ wheel x M r, part a b S n) - (x:ℝ)/M * average a b S
def changeAt (a b : Config x W i) (p : Index x W) (z : ZMod p.val) : ℝ :=
  atom (a p) (b p) z - base p.val (a p) (b p)

theorem residue_sum (a b : Config x W i) (S : Finset (Index x W)) (p : Index x W)
    (h : Nat.Coprime M p.val) (r : ℕ) :
    (∑ z : ZMod p.val, changeAt a b p z *
      ∑ n ∈ wheel x (M*p.val) (combined h r z), part a b S n) =
    ∑ n ∈ wheel x M r, changeAt a b p (n:ZMod p.val) * part a b S n := by
  simp_rw [←refine_wheel h,Finset.sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_eq_single (n:ZMod p.val)]
  · simp
  · exact fun z _ hz => by simp [Ne.symm hz]
  · simp

theorem atom_mean (a b : Config x W i) (S : Finset (Index x W)) (p : Index x W) (hm : 0 < M) :
    base p.val (a p) (b p) * ((x:ℝ)/M * average a b S) +
        ∑ z : ZMod p.val, changeAt a b p z * ((x:ℝ)/(M*p.val:ℕ) * average a b S) =
      (x:ℝ)/M * (Local.K p (a p) (b p) * average a b S) := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast (Local.is_prime p).pos
  rw [←sum_mul,Nat.cast_mul]
  simp only [changeAt,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    atom,Local.K,Local.kernel]
  field_simp
  ring

theorem split_delta (a b : Config x W i) (S : Finset (Index x W)) (p : Index x W)
    (hp : p ∉ S) (hm : 0 < M) (h : Nat.Coprime M p.val) (r : ℕ) :
    delta a b (insert p S) M r =
      base p.val (a p) (b p) * delta a b S M r +
      ∑ z : ZMod p.val, changeAt a b p z * delta a b S (M*p.val) (combined h r z) := by
  have hmain : average a b (insert p S) = Local.K p (a p) (b p) * average a b S :=
    prod_insert hp
  have hparts : (∑ n ∈ wheel x M r, part a b (insert p S) n) =
      base p.val (a p) (b p) * ∑ n ∈ wheel x M r, part a b S n +
      ∑ z : ZMod p.val, changeAt a b p z *
        ∑ n ∈ wheel x (M*p.val) (combined h r z), part a b S n := by
    rw [residue_sum,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [part,prod_insert hp,changeAt,part]
    ring
  unfold delta
  rw [hmain,hparts,←atom_mean a b S p hm]
  simp only [mul_sub,sum_sub_distrib]
  ring

#print axioms wheel_error
#print axioms refine_wheel
#print axioms residue_sum
#print axioms atom_mean
#print axioms split_delta
end
end PrimeGap37.Helmert.Interval

end
