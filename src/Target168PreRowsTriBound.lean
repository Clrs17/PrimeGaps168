import Target168PreUXTriTensor

/-! The deterministic decomposition is counted by divisors of the
actual product. Smooth mesh points sharing a physical integer carry
total nonnegative weight at most one. No mesh cardinality multiplies
a boundary charge. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreThree
open ExtP (labelProd)
set_option maxHeartbeats 420000
variable {x A R m : ℕ} {D : Finset ShortTag} {y : ShortTag} {t b : Coords}

def allPoints (m : ℕ) := m.divisors ×ˢ m.divisors ×ˢ m.divisors
def lifts (D : Finset ShortTag) (m : ℕ) :=
  (D ×ˢ allPoints m).filter fun z => represented z.1 z.2 = m

theorem represented_dvd (hm : 0 < m) (h : represented y t = m) :
    y.2 ∈ allPoints m ∧ t ∈ allPoints m := by
  have hy : shortN y ∣ m := ⟨_,h.symm⟩
  have ht : t.1*t.2.1*t.2.2 ∣ m := ⟨shortN y,h.symm.trans (mul_comm _ _)⟩
  unfold shortN at hy
  have hd := dvd_of_mul_right_dvd hy
  have he := dvd_of_mul_right_dvd hd
  have hv := dvd_of_mul_right_dvd ht
  have hmem {d : ℕ} (h : d ∣ m) : d ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨h,hm.ne'⟩
  exact ⟨mem_product.mpr ⟨hmem (dvd_of_mul_left_dvd he),
      mem_product.mpr ⟨hmem (dvd_of_mul_left_dvd hd),hmem (dvd_of_mul_left_dvd hy)⟩⟩,
    mem_product.mpr ⟨hmem (dvd_of_mul_right_dvd hv),
      mem_product.mpr ⟨hmem (dvd_of_mul_left_dvd hv),hmem (dvd_of_mul_left_dvd ht)⟩⟩⟩

theorem lifts_count (hm : 0 < m) (hp : ∀ y ∈ D, ∀ p ∈ y.1, p.Prime) :
    ((lifts D m).card:ℝ) ≤ tau m ^ 6 := by
  let f (z : ShortTag × Coords) := (z.1.2,z.2)
  have hcard : (lifts D m).card ≤ (allPoints m ×ˢ allPoints m).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro z hz
      exact mem_product.mpr (represented_dvd hm (mem_filter.mp hz).2)
    rintro ⟨⟨S,d⟩,t⟩ hs ⟨⟨S',d'⟩,t'⟩ hs' he
    change (d,t) = (d',t') at he
    cases he
    have hp1 : (labelProd S).primeFactors = S :=
      Nat.primeFactors_prod (hp _ (mem_product.mp (mem_filter.mp hs).1).1)
    have hp2 : (labelProd S').primeFactors = S' :=
      Nat.primeFactors_prod (hp _ (mem_product.mp (mem_filter.mp hs').1).1)
    let K := d.1*(d.2.1*(d.2.2*(t.1*(t.2.1*t.2.2))))
    have h1 : labelProd S*K = m := by
      simpa only [K,represented,shortN,mul_assoc] using (mem_filter.mp hs).2
    have h2 : labelProd S'*K = m := by
      simpa only [K,represented,shortN,mul_assoc] using (mem_filter.mp hs').2
    have hK : 0 < K := Nat.pos_of_dvd_of_pos ⟨_,h1.symm.trans (mul_comm _ _)⟩ hm
    have hu := Nat.eq_of_mul_eq_mul_right hK (h1.trans h2.symm)
    rw [hu,hp2] at hp1
    rw [hp1]
  unfold allPoints at hcard
  simp only [card_product] at hcard
  exact (Nat.cast_le.mpr hcard).trans_eq (by unfold tau;push_cast;ring)

theorem grid_le_one (hx : 1 ≤ x) (hR : 1 ≤ R) (hm : 0 < m) (ht : t ∈ allPoints m) :
    ∑ b ∈ smoothKeys x R, gridWeight R b t ≤ 1 := by
  have aux (u : ℕ) (hu : u ∈ m.divisors) :
      0 ≤ ∑ j ∈ mesh x R, sample R j u ∧ ∑ j ∈ mesh x R, sample R j u ≤ 1 :=
    ⟨sum_nonneg fun _ _ => (bump_bound hR _).1,
      (partition hx hR).2.1 u (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1 hm)⟩
  obtain ⟨h1,h2,h3⟩ := show t.1 ∈ m.divisors ∧ t.2.1 ∈ m.divisors ∧ t.2.2 ∈ m.divisors by
    simpa only [allPoints,mem_product] using ht
  have h1' := aux _ h1
  have h2' := aux _ h2
  have h3' := aux _ h3
  rw [show (∑ b ∈ smoothKeys x R, gridWeight R b t) = _ from
    (sum_three (mesh x R) (mesh x R) (mesh x R) (fun j => sample R j t.1)
      (fun j => sample R j t.2.1) (fun j => sample R j t.2.2)).symm]
  exact (mul_le_of_le_one_right (mul_nonneg h1'.1 h2'.1) h3'.2).trans
    ((mul_le_of_le_one_right h1'.1 h2'.2).trans h1'.2)

theorem aggregate_le (hx : 1 ≤ x) (hR : 1 ≤ R) (hm : 0 < m)
    (hp : ∀ y ∈ D, ∀ p ∈ y.1, p.Prime) :
    (∑ b ∈ smoothKeys x R, ∑ y ∈ D, ∑ t ∈ gridPoints R b,
      if represented y t = m then gridWeight R b t else 0) ≤ tau m ^ 6 := by
  refine le_trans (b:=∑ b ∈ smoothKeys x R, ∑ z ∈ lifts D m, gridWeight R b z.2) ?_ ?_
  · refine sum_le_sum fun b _ => ?_
    let J := (D ×ˢ gridPoints R b).filter fun z => represented z.1 z.2 = m
    have hsub : J ⊆ lifts D m := by
      intro z hz
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨(mem_product.mp hz).1,(represented_dvd hm h).2⟩,h⟩
    simpa only [J,sum_filter,sum_product] using sum_le_sum_of_subset_of_nonneg (f:=
      fun z => gridWeight R b z.2) hsub (fun z _ _ => grid_nonneg hR b z.2)
  rw [sum_comm]
  refine le_trans (b:=∑ _ ∈ lifts D m, (1:ℝ)) ?_ ?_
  · refine sum_le_sum fun z hz => grid_le_one hx hR hm (mem_product.mp (mem_filter.mp hz).1).2
  simpa only [sum_const,nsmul_eq_mul,mul_one] using lifts_count hm hp

theorem sign_le (y : ShortTag) : |sign3 y| ≤ 1 := by
  have hd (d : ℕ) : |mob d| ≤ 1 := by
    unfold mob
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
  rw [sign3,abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hd _)).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (hd _)).trans (hd _))

theorem aggregate_abs (hx : 1 ≤ x) (hR : 1 ≤ R) (hm : 0 < m)
    (hp : ∀ y ∈ D, ∀ p ∈ y.1, p.Prime)
    (P : Coords → ShortTag → Coords → Prop) [∀ b y t, Decidable (P b y t)] (c : ℝ)
    (he : ∀ b y t, P b y t → represented y t = m) :
    |∑ b ∈ smoothKeys x R, ∑ y ∈ D, ∑ t ∈ gridPoints R b,
      if P b y t then c * sign3 y * gridWeight R b t else 0| ≤ |c| * tau m^6 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (aggregate_le hx hR hm hp) (abs_nonneg c))
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  by_cases h : P b y t
  · rw [ite_eq_left h,ite_eq_left (he b y t h),abs_mul,abs_mul,abs_of_nonneg (grid_nonneg hR _ _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg c) (sign_le y))
      (grid_nonneg hR _ _)
  rw [ite_eq_right h,abs_zero]
  exact mul_nonneg (abs_nonneg c) (by split; exact grid_nonneg hR _ _; exact le_rfl)

open Helmert.Box (Owner)
open GateAuditCenter (Test)
open PreX (divisorWeight)
variable {T : Test} {i : Owner} {s : TriKey}

theorem cubes_abs (hx : 1 ≤ x) (hR : 1 ≤ R) (hm : 0 < m) (T : Test) (i : Owner)
    (A : ℕ) (s : TriKey) :
    |unhitCubes T i x A R s m| ≤ |triCoeff T i x A s| * tau m ^ 6 := by
  rw [cube_expansion]
  exact aggregate_abs hx hR hm (D:=shortPool T i x A s) (fun _ h => (pool_data h).1)
    (fun b y t => meets i x A R s b y ∧ represented y t = m) (triCoeff T i x A s) (fun _ _ _ h => h.2)

theorem unhit_abs (hR : 1 ≤ R) (hx : 168 ≤ x) (hm : m ∈ ExtY.interval i x) (T : Test) (A : ℕ) (s : TriKey) :
    |unhitColumn T i x A s m| ≤ |triCoeff T i x A s| * tau m ^ 6 := by
  have h1 := (window_bounds hm hx).1
  rw [unhit_sample hx hR hm T A s,exactSample]
  exact aggregate_abs (by omega : 1 ≤ x) hR (by omega : 0 < m)
    (D:=shortPool T i x A s) (fun _ h => (pool_data h).1)
    (fun _ y t => rejoin y t ∈ coreTags x A m s) (triCoeff T i x A s) (fun _ _ _ h => rejoin_prod h)

theorem edge_bound (hc : 2 * |triCoeff T i x A s| ≤ Real.log x)
    (hl : 1 ≤ Real.log x) (hx : 168 ≤ x) (hR : 1 ≤ R) (hm : m ∈ ExtY.interval i x) :
    |unhitColumn T i x A s m - unhitCubes T i x A R s m| ≤ divisorWeight 6 (Real.log x) m := by
  have h1 := (window_bounds hm hx).1
  refine (abs_sub _ _).trans ((add_le_add (unhit_abs hR hx hm T A s)
    (cubes_abs (by omega : 1 ≤ x) hR (by omega : 0 < m) T i A s)).trans ?_)
  rw [←two_mul,←mul_assoc,mul_comm (2 * |triCoeff T i x A s|)]
  have hf : Real.log x ≤ Real.log x^6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hl (by decide : 1 ≤ 6)
  exact mul_le_mul_of_nonneg_left (hc.trans hf) (by unfold tau; positivity)

#print axioms represented_dvd
#print axioms sign_le
#print axioms lifts_count
#print axioms grid_le_one
#print axioms aggregate_le
#print axioms aggregate_abs
#print axioms cubes_abs
#print axioms unhit_abs
#print axioms edge_bound
end PrimeGap37.PreUX
