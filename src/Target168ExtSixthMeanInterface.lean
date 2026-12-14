import Target168ExtSixthMeanFiber
import Target168ExtSixthMeanTrace
import Target168ExtSixthMeanProcess

 

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtSixthMean

 

/-- `2√(ab) ≤ a+b`（`a,b ≥ 0`）。 -/
theorem two_sqrt_mul_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a * b) ≤ a + b := by
  have h1 : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
  rw [h1]
  have h2 : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  have h3 : (Real.sqrt a - Real.sqrt b) ^ 2 =
      a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
    rw [sq, mul_sub, sub_mul, sub_mul, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
    ring
  linarith

 
theorem middle_term_le {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) :
    r ^ (5 / 2 : ℝ) * M ^ 5 ≤ (r ^ 3 * M ^ 4 + r ^ 2 * M ^ 6) / 2 := by
  have hnn : 0 ≤ r ^ (5 / 2 : ℝ) * M ^ 5 := by positivity
  have hsq : (r ^ (5 / 2 : ℝ) * M ^ 5) ^ 2 = (r ^ 3 * M ^ 4) * (r ^ 2 * M ^ 6) := by
    rw [mul_pow]
    have ha : (r ^ (5 / 2 : ℝ)) ^ 2 = r ^ 3 * r ^ 2 := by
      have he : (5 / 2 : ℝ) + (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
      rw [sq, ← Real.rpow_add hr, he, Real.rpow_natCast, ← pow_add]
    have hb : (M ^ 5 : ℝ) ^ 2 = M ^ 4 * M ^ 6 := by
      rw [← pow_mul, ← pow_add]
    rw [ha, hb]
    ring
  have h1 : r ^ (5 / 2 : ℝ) * M ^ 5 = Real.sqrt ((r ^ 3 * M ^ 4) * (r ^ 2 * M ^ 6)) := by
    rw [← hsq, Real.sqrt_sq hnn]
  rw [h1]
  have h2 := two_sqrt_mul_le_add (a := r ^ 3 * M ^ 4) (b := r ^ 2 * M ^ 6)
    (by positivity) (by positivity)
  linarith

 

 
theorem tuple_count_bound {Q : Fin 6 → ℝ} {M d k : ℝ}
    (hQ : ∀ j, 1 ≤ Q j) (hM : 1 ≤ M) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hprod : (∏ j : Fin 6, Q j) = d ^ 2 * k)
    (hdiv : ∀ i : Fin 6, d ≤ ∏ j ∈ univ.erase i, Q j) :
    (∏ j : Fin 6, (1 + M / Q j)) ≤ 64 * (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k)) := by
  have hexp : (∏ j : Fin 6, (1 + M / Q j)) =
      ∑ t ∈ (univ : Finset (Fin 6)).powerset, M ^ t.card / ∏ x ∈ t, Q x := by
    have h1 : (∏ j : Fin 6, (1 + M / Q j)) = ∏ j : Fin 6, (M / Q j + 1) :=
      Finset.prod_congr rfl fun j _ => add_comm _ _
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_const_one, mul_one]
    simp_rw [div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  rw [hexp]
  have hterm : ∀ t ∈ (univ : Finset (Fin 6)).powerset,
      M ^ t.card / ∏ x ∈ t, Q x ≤ M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k) := by
    intro t ht
    have hsub : t ⊆ (univ : Finset (Fin 6)) := Finset.mem_powerset.mp ht
    have hcard : t.card ≤ 6 := by
      calc t.card ≤ (univ : Finset (Fin 6)).card := Finset.card_le_card hsub
        _ = 6 := Finset.card_fin 6
    have hQ1 : 1 ≤ ∏ x ∈ t, Q x := by
      have haux : ∀ s : Finset (Fin 6), (∀ x ∈ s, 1 ≤ Q x) → 1 ≤ ∏ x ∈ s, Q x := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s' ha' ih =>
          intro hs'
          rw [Finset.prod_insert ha']
          have h1 : 1 ≤ Q a := hs' a (Finset.mem_insert_self a s')
          have h2 : 1 ≤ ∏ x ∈ s', Q x := ih (fun x hx => hs' x (Finset.mem_insert_of_mem hx))
          nlinarith
      exact haux t (fun x _ => hQ x)
    have hpow1 : ∀ n : ℕ, 1 ≤ M ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ]; nlinarith
    have hM4 : 0 ≤ M ^ 4 := by positivity
    have hM5 : 0 ≤ M ^ 5 / d := by positivity
    have hM6 : 0 ≤ M ^ 6 / (d ^ 2 * k) := by positivity
    rcases Nat.lt_or_ge t.card 5 with hlt | hge
    · have hle : M ^ t.card ≤ M ^ 4 := by
        have h4 : M ^ 4 = M ^ t.card * M ^ (4 - t.card) := by
          rw [← pow_add]; congr 1; omega
        have hge1 : 1 ≤ M ^ (4 - t.card) := hpow1 (4 - t.card)
        have hpos : 0 ≤ M ^ t.card := by positivity
        nlinarith
      have h1 : M ^ t.card / ∏ x ∈ t, Q x ≤ M ^ t.card := div_le_self (by positivity) hQ1
      linarith
    · rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · have hcard5 : ∃ i : Fin 6, t = univ.erase i := by
          have hsd : (SDiff.sdiff (univ : Finset (Fin 6)) t).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
            omega
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hsd
          refine ⟨i, ?_⟩
          have h1 : t ⊆ (univ : Finset (Fin 6)).erase i := by
            intro x hx
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
            intro hxi
            have hx2 : x ∈ SDiff.sdiff (univ : Finset (Fin 6)) t := by
              rw [hi]
              exact Finset.mem_singleton.mpr hxi
            exact (Finset.mem_sdiff.mp hx2).2 hx
          have h2 : ((univ : Finset (Fin 6)).erase i).card = 5 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
          exact Finset.eq_of_subset_of_card_le h1 (by omega)
        obtain ⟨i, rfl⟩ := hcard5
        have hle : d ≤ ∏ x ∈ (univ : Finset (Fin 6)).erase i, Q x := hdiv i
        have h1 : M ^ ((univ : Finset (Fin 6)).erase i).card /
            ∏ x ∈ (univ : Finset (Fin 6)).erase i, Q x ≤ M ^ 5 / d := by
          have hcard' : ((univ : Finset (Fin 6)).erase i).card = 5 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
          rw [hcard']
          exact div_le_div_of_nonneg_left (by positivity) (by linarith) hle
        linarith
      · have hcard6 : t = (univ : Finset (Fin 6)) :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_fin]; omega)
        rw [hcard6, Finset.card_fin, hprod]
        linarith
  calc ∑ t ∈ (univ : Finset (Fin 6)).powerset, M ^ t.card / ∏ x ∈ t, Q x
      ≤ ∑ _t ∈ (univ : Finset (Fin 6)).powerset,
          (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k)) := Finset.sum_le_sum hterm
    _ = ((univ : Finset (Fin 6)).powerset.card : ℝ) *
          (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 64 * (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k)) := by
        rw [Finset.card_powerset, Finset.card_fin]
        norm_num

 

 
theorem local_times_count_le {r d k M : ℝ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hdk : d * k ≤ r) (hM : 1 ≤ M) :
    r ^ 2 * d * Real.sqrt k * (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k)) ≤
      r ^ 3 * M ^ 4 + r ^ (5 / 2 : ℝ) * M ^ 5 + r ^ 2 * M ^ 6 := by
  have hk1 : 0 ≤ k := by linarith
  have hsqrt_le : Real.sqrt k ≤ k := by
    have h1 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk1
    have h2 : 1 ≤ Real.sqrt k := by
      have h3 : Real.sqrt 1 ≤ Real.sqrt k := Real.sqrt_le_sqrt hk
      rw [Real.sqrt_one] at h3
      exact h3
    nlinarith [Real.sqrt_nonneg k]
  have hd_sqrt : d * Real.sqrt k ≤ r := by
    have : d * Real.sqrt k ≤ d * k := mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
    linarith
  have hk_le_r : k ≤ r := by
    have : 1 * k ≤ d * k := mul_le_mul_of_nonneg_right hd hk1
    linarith
  have hsqrt_k_le_sqrt_r : Real.sqrt k ≤ Real.sqrt r := Real.sqrt_le_sqrt hk_le_r
  have hd_sqrt_ge : 1 ≤ d * Real.sqrt k := by
    have h1 : 1 ≤ Real.sqrt k := by
      have h2 : Real.sqrt 1 ≤ Real.sqrt k := Real.sqrt_le_sqrt hk
      rw [Real.sqrt_one] at h2
      exact h2
    nlinarith
  have t1 : r ^ 2 * d * Real.sqrt k * M ^ 4 ≤ r ^ 3 * M ^ 4 := by
    have h2 : r ^ 2 * (d * Real.sqrt k) ≤ r ^ 2 * r :=
      mul_le_mul_of_nonneg_left hd_sqrt (by positivity)
    have h3 : (r ^ 2 * (d * Real.sqrt k)) * M ^ 4 ≤ (r ^ 2 * r) * M ^ 4 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : r ^ 2 * d * Real.sqrt k * M ^ 4 = (r ^ 2 * (d * Real.sqrt k)) * M ^ 4 := by ring
    have h5 : r ^ 3 * M ^ 4 = (r ^ 2 * r) * M ^ 4 := by ring
    linarith
  have t2 : r ^ 2 * d * Real.sqrt k * (M ^ 5 / d) ≤ r ^ (5 / 2 : ℝ) * M ^ 5 := by
    have h1 : r ^ 2 * d * Real.sqrt k * (M ^ 5 / d) = r ^ 2 * Real.sqrt k * M ^ 5 := by
      have hd0 : d ≠ 0 := by linarith
      field_simp [hd0]
    rw [h1]
    have h2 : r ^ 2 * Real.sqrt k ≤ r ^ (5 / 2 : ℝ) := by
      have h3 : r ^ (5 / 2 : ℝ) = r ^ 2 * Real.sqrt r := by
        have hrpos : 0 < r := by linarith
        have he : (5 / 2 : ℝ) = ((2 : ℕ) : ℝ) + (1 / 2 : ℝ) := by norm_num
        have hsq2 : r ^ (1 / 2 : ℝ) = Real.sqrt r := (Real.sqrt_eq_rpow r).symm
        rw [he, Real.rpow_add hrpos, Real.rpow_natCast, hsq2]
      rw [h3]
      exact mul_le_mul_of_nonneg_left hsqrt_k_le_sqrt_r (by positivity)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have t3 : r ^ 2 * d * Real.sqrt k * (M ^ 6 / (d ^ 2 * k)) ≤ r ^ 2 * M ^ 6 := by
    have h1 : r ^ 2 * d * Real.sqrt k * (M ^ 6 / (d ^ 2 * k)) =
        r ^ 2 * M ^ 6 / (d * Real.sqrt k) := by
      have hd0 : d ≠ 0 := by linarith
      have hk0 : k ≠ 0 := by linarith
      have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk1
      field_simp [hd0, hk0]
      nlinarith [hsq]
    rw [h1]
    exact div_le_self (by positivity) hd_sqrt_ge
  have hsplit : r ^ 2 * d * Real.sqrt k * (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k)) =
      r ^ 2 * d * Real.sqrt k * M ^ 4 + r ^ 2 * d * Real.sqrt k * (M ^ 5 / d) +
        r ^ 2 * d * Real.sqrt k * (M ^ 6 / (d ^ 2 * k)) := by ring
  rw [hsplit]
  linarith

 

 
def LocalCycleBound (r d k x ε C₁ cycle : ℝ) : Prop :=
  0 ≤ C₁ ∧ 0 ≤ cycle ∧ 1 ≤ r ∧ 1 ≤ d ∧ 1 ≤ k ∧ d * k ≤ r ∧ 0 < x ∧
    cycle ≤ C₁ * r ^ 2 * d * Real.sqrt k * x ^ ε

 
def PivotAssignment (d k : ℝ) (Q : Fin 6 → ℝ) : Prop :=
  (∀ j, 1 ≤ Q j) ∧ (∏ j : Fin 6, Q j) = d ^ 2 * k ∧
    (∀ i : Fin 6, d ≤ ∏ j ∈ univ.erase i, Q j)

 
def PinchingMultiplier (e x ε C mult : ℝ) : Prop :=
  0 ≤ mult ∧ 1 ≤ e ∧ 0 < x ∧ 0 ≤ C ∧ mult ≤ C * e ^ 5 * x ^ ε

 

 
theorem primitive_sixth_trace_bound
    {r d k M x ε C₁ cycle : ℝ} {Q : Fin 6 → ℝ}
    (hL : LocalCycleBound r d k x ε C₁ cycle) (hP : PivotAssignment d k Q)
    (hM : 1 ≤ M) :
    cycle * (∏ j : Fin 6, (1 + M / Q j)) ≤
      96 * C₁ * x ^ ε * (r ^ 3 * M ^ 4 + r ^ 2 * M ^ 6) := by
  obtain ⟨hC1, hcyc, hr, hd, hk, hdk, hx, hcyc_bound⟩ := hL
  obtain ⟨hQ1, hQprod, hQdiv⟩ := hP
  have hprod_nn : 0 ≤ ∏ j : Fin 6, (1 + M / Q j) := by
    refine Finset.prod_nonneg fun j _ => ?_
    have hQj : 1 ≤ Q j := hQ1 j
    have h1 : 0 ≤ M / Q j := div_nonneg (by linarith) (by linarith)
    linarith
  have hxε : 0 ≤ x ^ ε := Real.rpow_nonneg (by linarith) ε
  have h1 : cycle * (∏ j : Fin 6, (1 + M / Q j)) ≤
      (C₁ * r ^ 2 * d * Real.sqrt k * x ^ ε) * (∏ j : Fin 6, (1 + M / Q j)) :=
    mul_le_mul_of_nonneg_right hcyc_bound hprod_nn
  have h2 := tuple_count_bound hQ1 hM hd hk hQprod hQdiv
  have hcoef : 0 ≤ C₁ * r ^ 2 * d * Real.sqrt k * x ^ ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC1 (by positivity)) (by linarith))
      (Real.sqrt_nonneg k)) hxε
  have h3 : (C₁ * r ^ 2 * d * Real.sqrt k * x ^ ε) * (∏ j : Fin 6, (1 + M / Q j)) ≤
      (C₁ * r ^ 2 * d * Real.sqrt k * x ^ ε) * (64 * (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k))) :=
    mul_le_mul_of_nonneg_left h2 hcoef
  have h4 : (C₁ * r ^ 2 * d * Real.sqrt k * x ^ ε) *
      (64 * (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k))) =
      64 * C₁ * x ^ ε * (r ^ 2 * d * Real.sqrt k * (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k))) := by
    ring
  have h5 := local_times_count_le hr hd hk hdk hM
  have h6 := middle_term_le (r := r) (M := M) (by linarith) (by linarith)
  have h7 : r ^ 2 * d * Real.sqrt k * (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k)) ≤
      (3 / 2) * (r ^ 3 * M ^ 4 + r ^ 2 * M ^ 6) := by linarith
  have hcoef2 : 0 ≤ 64 * C₁ * x ^ ε := mul_nonneg (mul_nonneg (by norm_num) hC1) hxε
  have h8 : 64 * C₁ * x ^ ε *
      (r ^ 2 * d * Real.sqrt k * (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k))) ≤
      64 * C₁ * x ^ ε * ((3 / 2) * (r ^ 3 * M ^ 4 + r ^ 2 * M ^ 6)) :=
    mul_le_mul_of_nonneg_left h7 hcoef2
  calc cycle * (∏ j : Fin 6, (1 + M / Q j))
      ≤ (C₁ * r ^ 2 * d * Real.sqrt k * x ^ ε) * (∏ j : Fin 6, (1 + M / Q j)) := h1
    _ ≤ (C₁ * r ^ 2 * d * Real.sqrt k * x ^ ε) *
          (64 * (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k))) := h3
    _ = 64 * C₁ * x ^ ε *
          (r ^ 2 * d * Real.sqrt k * (M ^ 4 + M ^ 5 / d + M ^ 6 / (d ^ 2 * k))) := h4
    _ ≤ 64 * C₁ * x ^ ε * ((3 / 2) * (r ^ 3 * M ^ 4 + r ^ 2 * M ^ 6)) := h8
    _ = 96 * C₁ * x ^ ε * (r ^ 3 * M ^ 4 + r ^ 2 * M ^ 6) := by ring

 

 
theorem cube_fiber_le (d : ℕ) [NeZero d] (hd : Squarefree d) (c : (ZMod d)ˣ) :
    (univ.filter (fun s : (ZMod d)ˣ => s ^ 3 = c)).card ≤ 3 ^ d.primeFactors.card := by
  by_cases hne : (univ.filter (fun s : (ZMod d)ˣ => s ^ 3 = c)).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hs₀c : s₀ ^ 3 = c := (mem_filter.mp hs₀).2
    have hsub : univ.filter (fun s : (ZMod d)ˣ => s ^ 3 = c) ⊆
        (cubeRoots d).image (fun u => u * s₀) := by
      intro s hs
      have hsc : s ^ 3 = c := (mem_filter.mp hs).2
      have hu : s * s₀⁻¹ ∈ cubeRoots d := by
        simp only [cubeRoots, mem_filter, mem_univ, true_and]
        have h1 : (s * s₀⁻¹) ^ 3 = 1 := by
          rw [mul_pow, inv_pow, hsc, hs₀c, mul_inv_cancel]
        exact h1
      refine mem_image.mpr ⟨s * s₀⁻¹, hu, ?_⟩
      rw [mul_assoc, inv_mul_cancel, mul_one]
    calc (univ.filter (fun s : (ZMod d)ˣ => s ^ 3 = c)).card
        ≤ ((cubeRoots d).image (fun u => u * s₀)).card := Finset.card_le_card hsub
      _ ≤ (cubeRoots d).card := Finset.card_image_le
      _ ≤ 3 ^ d.primeFactors.card := card_cubeRoots_le d hd
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty]
    exact Nat.zero_le _

#print axioms two_sqrt_mul_le_add
#print axioms middle_term_le
#print axioms tuple_count_bound
#print axioms local_times_count_le
#print axioms primitive_sixth_trace_bound
#print axioms cube_fiber_le

end PrimeGap37.ExtSixthMean
end
