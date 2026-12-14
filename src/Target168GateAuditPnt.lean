import Target168GateAuditCenter
section


/-! target168_gateaudit_center.md §4.
Verbatim PrimeGaps186.lean lines 139709–139761, 140006–140182 and
142601–142625, in a private namespace to avoid colliding with the
original optional full module. The input theorems are the unchanged
PrimeGap186 declarations from the already checked prefix. -/
open scoped BigOperators Topology
open Filter Metric PrimeGap186
namespace PrimeGap37.GateAuditPnt

theorem real_primes_closed_compare (A B : ℝ) (hA : 0 ≤ A) :
    Nat.primesLE (Nat.floor B) \ Nat.primesLE (Nat.floor A) ⊆
      (Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime ∧
    (Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime ⊆
      insert (Nat.floor A) (Nat.primesLE (Nat.floor B) \ Nat.primesLE (Nat.floor A)) := by
  classical
  let S := Nat.primesLE (Nat.floor B) \ Nat.primesLE (Nat.floor A)
  let T := (Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime
  have hST : S ⊆ T := by
    intro p hp
    obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpB, hp⟩ := Nat.mem_primesLE.mp hpB
    have hAp : Nat.floor A < p :=
      lt_of_not_ge fun h => hpA (Nat.mem_primesLE.mpr ⟨h, hp⟩)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ((Nat.floor_lt hA).mp hAp).le, hpB⟩, hp⟩
  have hTS : T ⊆ insert (Nat.floor A) S := by
    intro p hp
    obtain ⟨hpI, hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hAp, hpB⟩ := Finset.mem_Icc.mp hpI
    by_cases hpA : p ≤ Nat.floor A
    · exact Finset.mem_insert.mpr
        (Or.inl (le_antisymm hpA ((Nat.floor_le_ceil A).trans hAp)))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hpB, hp⟩,
          fun h => hpA (Nat.mem_primesLE.mp h).1⟩))
  exact ⟨hST, hTS⟩

theorem abs_closed_prime_count_sub_primeCounting_le_one
    (A B : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) :
    |(((Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime).card : ℝ) -
      ((Nat.primeCounting (Nat.floor B) : ℝ) -
        (Nat.primeCounting (Nat.floor A) : ℝ))| ≤ 1 := by
  classical
  let S := Nat.primesLE (Nat.floor B) \ Nat.primesLE (Nat.floor A)
  let T := (Finset.Icc (Nat.ceil A) (Nat.floor B)).filter Nat.Prime
  have hsub := Nat.primesLE_mono (Nat.floor_mono hAB)
  have hcard : S.card = Nat.primeCounting (Nat.floor B) -
      Nat.primeCounting (Nat.floor A) := by
    simp [S, Finset.card_sdiff_of_subset hsub]
  obtain ⟨hST, hTS⟩ := real_primes_closed_compare A B hA
  have hlo : (S.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hST
  have hhi : (T.card : ℝ) ≤ (S.card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hTS).trans
      (Finset.card_insert_le (Nat.floor A) S)
  have hmono := Nat.monotone_primeCounting (Nat.floor_mono hAB)
  have hcardR : (S.card : ℝ) = (Nat.primeCounting (Nat.floor B) : ℝ) -
      (Nat.primeCounting (Nat.floor A) : ℝ) := by
    rw [hcard, Nat.cast_sub hmono]
  change |(T.card : ℝ) - _| ≤ 1
  rw [← hcardR, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

theorem exists_count_prefix_error :
    ∃ C Y : ℝ, 0 < C ∧ 2 ≤ Y ∧
      ∀ y : ℝ, Y ≤ y →
        |(Nat.primeCounting (Nat.floor y) : ℝ) - y / Real.log y| ≤
          C * y / (Real.log y) ^ 2 := by
  obtain ⟨C, c, hC, hc, N0, hN0, hExp⟩ :=
    exists_abs_chebyshevPsi_sub_natCast_le_exp_neg_sqrtLog
  obtain ⟨hK, hNat⟩ :=
    abs_psi_nat_sub_self_le_mul_div_log_of_exp_bound
      C c N0 hC hc hN0 hExp
  have hReal := abs_psi_sub_self_le_mul_div_log_of_nat_bound
    (2 * C / c ^ 2) N0 hK hN0 hNat
  exact exists_primeCounting_real_logSquare_error_of_psi_bound
    (2 * (2 * C / c ^ 2) + 1) (N0 : ℝ)
    (by positivity) (by exact_mod_cast hN0) hReal

theorem scaled_prefix_error_margin (C Y x eta p w : ℝ) (hC : 0 < C)
    (hpi : ∀ y : ℝ, Y ≤ y → |(Nat.primeCounting (Nat.floor y) : ℝ) - y / Real.log y|
      ≤ C * y / (Real.log y) ^ 2)
    (heta : 0 < eta) (hx : 1 < x) (hY : Y ≤ x ^ eta)
    (hp : 0 < p) (hpX : p ≤ x ^ (1 - eta)) (hw : 1 ≤ w) (hw' : w ≤ 2) :
    |Real.log x / x * (Nat.primeCounting (Nat.floor (w * x / p)) : ℝ) -
       w * (p * (1 - Real.logb x p))⁻¹| ≤
        2 * (C + 1) / (p * eta ^ 2 * Real.log x) := by
  let L : ℝ := Real.log x
  let D : ℝ := L - Real.log p
  let t : ℝ := w * x / p
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < w := by linarith
  have hL : 0 < L := Real.log_pos hx
  have hDlo : eta * L ≤ D := by
    have h := Real.log_le_log hp hpX
    rw [Real.log_rpow hx0] at h
    dsimp [L, D]
    linarith
  have hD : 0 < D := (mul_pos heta hL).trans_le hDlo
  have htY : Y ≤ t := by
    apply (le_div_iff₀ hp).2
    have heq : x ^ eta * x ^ (1 - eta) = x := by
      rw [← Real.rpow_add hx0]
      simp
    have hprod : Y * p ≤ x := by
      calc
        _ ≤ x ^ eta * x ^ (1 - eta) := mul_le_mul hY hpX hp.le (by positivity)
        _ = x := heq
    exact hprod.trans (by nlinarith)
  have hwlog0 : 0 ≤ Real.log w := Real.log_nonneg hw
  have hwlog1 : Real.log w ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos hw0
    linarith
  have htlogeq : Real.log t = D + Real.log w := by
    dsimp [t, D, L]
    rw [Real.log_div (mul_pos hw0 hx0).ne' hp.ne', Real.log_mul hw0.ne' hx0.ne']
    ring
  have htloglo : eta * L ≤ Real.log t := by rw [htlogeq]; linarith
  have htlog : 0 < Real.log t := lt_of_lt_of_le (mul_pos heta hL) htloglo
  have hsquare : (eta * L) ^ 2 ≤ (Real.log t) ^ 2 := by
    nlinarith [mul_self_le_mul_self (le_of_lt (mul_pos heta hL)) htloglo]
  have hprod : (eta * L) ^ 2 ≤ Real.log t * D := by
    nlinarith [mul_le_mul htloglo hDlo (le_of_lt (mul_pos heta hL)) (le_of_lt htlog)]
  have hscale0 : 0 ≤ L / x := by positivity
  have hpi' := mul_le_mul_of_nonneg_left (hpi t htY) hscale0
  have hcount :
      |L / x * (Nat.primeCounting (Nat.floor t) : ℝ) - L / x * (t / Real.log t)| ≤
        2 * C / (p * eta ^ 2 * L) := by
    calc
      _ = (L / x) * |(Nat.primeCounting (Nat.floor t) : ℝ) - t / Real.log t| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hscale0]
      _ ≤ (L / x) * (C * t / (Real.log t) ^ 2) := hpi'
      _ = C * w * L / (p * (Real.log t) ^ 2) := by
        dsimp [t]
        field_simp
      _ ≤ C * 2 * L / (p * (eta * L) ^ 2) := by
        apply div_le_div₀ (by positivity)
        · gcongr
        · positivity
        · exact mul_le_mul_of_nonneg_left hsquare hp.le
      _ = 2 * C / (p * eta ^ 2 * L) := by field_simp
  have hd : 1 - Real.logb x p = D / L := by
    change 1 - Real.log p / L = (L - Real.log p) / L
    field_simp
  have hmain : w * (p * (1 - Real.logb x p))⁻¹ = w * L / (p * D) := by
    rw [hd]
    field_simp
  have hshift :
      |L / x * (t / Real.log t) - w * (p * (1 - Real.logb x p))⁻¹| ≤
        2 / (p * eta ^ 2 * L) := by
    have hdiff : w * L / (p * D) - L / x * (t / Real.log t) =
        w * L * Real.log w / (p * (Real.log t * D)) := by
      rw [htlogeq]
      dsimp [t]
      have htlogD : 0 < D + Real.log w := by linarith
      field_simp [hp.ne', hD.ne', htlogD.ne', hx0.ne']
      dsimp only [D]
      ring
    rw [hmain, abs_sub_comm, hdiff, abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2 * L / (p * (eta * L) ^ 2) := by
        apply div_le_div₀ (by positivity)
        · calc
            w * L * Real.log w ≤ 2 * L * 1 := by gcongr
            _ = 2 * L := by ring
        · positivity
        · exact mul_le_mul_of_nonneg_left hprod hp.le
      _ = 2 / (p * eta ^ 2 * L) := by field_simp
  calc
    _ ≤ |L / x * (Nat.primeCounting (Nat.floor t) : ℝ) -
          L / x * (t / Real.log t)| +
        |L / x * (t / Real.log t) - w * (p * (1 - Real.logb x p))⁻¹| := abs_sub_le _ _ _
    _ ≤ 2 * C / (p * eta ^ 2 * L) + 2 / (p * eta ^ 2 * L) := add_le_add hcount hshift
    _ = _ := by ring

theorem exists_closed_final_prime_uniform :
    ∃ K Y : ℝ, 0 < K ∧ 2 ≤ Y ∧
      ∀ eta x p u v : ℝ, 0 < eta → 1 < x → Y ≤ x ^ eta →
        0 < p → p ≤ x ^ (1 - eta) → 1 ≤ u → u ≤ v → v ≤ 2 →
        |Real.log x / x *
            (((Finset.Icc (Nat.ceil (u * x / p)) (Nat.floor (v * x / p))).filter
              Nat.Prime).card : ℝ) -
            (v - u) * (p * (1 - Real.logb x p))⁻¹| ≤
          K / (p * eta ^ 2 * Real.log x) + Real.log x / x := by
  obtain ⟨C, Y, hC, hY, hpi⟩ := exists_count_prefix_error
  refine ⟨4 * (C + 1), Y, by positivity, hY, ?_⟩
  intro eta x p u v heta hx hYx hp hpx hu huv hv
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have huv' : u * x / p ≤ v * x / p := by gcongr
  have hclosed := abs_closed_prime_count_sub_primeCounting_le_one (u * x / p) (v * x / p)
    (by positivity) huv'
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hL : 0 < Real.log x / x := by positivity
  have hd :
      |(Real.log x / x *
          (((Finset.Icc (Nat.ceil (u * x / p)) (Nat.floor (v * x / p))).filter
              Nat.Prime).card : ℝ) -
        Real.log x / x * ((Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
          (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ)))| ≤ Real.log x / x := by
    calc
      _ = (Real.log x / x) *
        |((((Finset.Icc (Nat.ceil (u * x / p)) (Nat.floor (v * x / p))).filter
              Nat.Prime).card : ℝ) -
         ((Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
            (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ)))| := by
              rw [← mul_sub, abs_mul, abs_of_pos hL]
      _ ≤ (Real.log x / x) * 1 := mul_le_mul_of_nonneg_left hclosed hL.le
      _ = _ := by ring
  have hv' := scaled_prefix_error_margin C Y x eta p v hC hpi heta hx hYx hp hpx
    (by linarith) hv
  have hu' := scaled_prefix_error_margin C Y x eta p u hC hpi heta hx hYx hp hpx
    hu (huv.trans hv)
  have ht :
      |Real.log x / x *
            ((Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
              (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ)) -
         (v - u) * (p * (1 - Real.logb x p))⁻¹| ≤
            4 * (C + 1) / (p * eta ^ 2 * Real.log x) := by
    calc
      _ = |(Real.log x / x * (Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
           v * (p * (1 - Real.logb x p))⁻¹) -
          (Real.log x / x * (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ) -
           u * (p * (1 - Real.logb x p))⁻¹)| := by congr 1; ring
      _ ≤ _ := by
        calc
          _ ≤ _ := abs_sub _ _
          _ ≤ 2 * (C + 1) / (p * eta ^ 2 * Real.log x) +
            2 * (C + 1) / (p * eta ^ 2 * Real.log x) := add_le_add hv' hu'
          _ = _ := by ring
  calc
    _ = |(Real.log x / x *
          (((Finset.Icc (Nat.ceil (u * x / p)) (Nat.floor (v * x / p))).filter
              Nat.Prime).card : ℝ) -
          Real.log x / x * ((Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
            (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ))) +
        (Real.log x / x * ((Nat.primeCounting (Nat.floor (v * x / p)) : ℝ) -
            (Nat.primeCounting (Nat.floor (u * x / p)) : ℝ)) -
            (v - u) * (p * (1 - Real.logb x p))⁻¹)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hd ht).trans (le_of_eq (add_comm _ _)))

theorem closed_dyadic_prime_count_tendsto :
    Tendsto (fun x : ℝ => Real.log x / x *
      (((Finset.Icc (Nat.ceil x) (Nat.floor (2 * x))).filter Nat.Prime).card : ℝ))
      atTop (nhds 1) := by
  obtain ⟨K, Y, _, _, hcount⟩ := exists_closed_final_prime_uniform
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have herr : Tendsto (fun x : ℝ => K / Real.log x + Real.log x / x)
      atTop (nhds 0) := by
    simpa only [zero_add] using (Real.tendsto_log_atTop.const_div_atTop K).add hlog
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
    Filter.eventually_ge_atTop Y, herr.eventually_le_const (half_pos hepsilon)]
      with x hx hY herror
  have h := hcount 1 x 1 1 2 (by norm_num) hx
    (by simpa only [Real.rpow_one] using hY) (by norm_num)
    (by simp) (by norm_num) (by norm_num) (by norm_num)
  have hbound : |Real.log x / x *
      (((Finset.Icc (Nat.ceil x) (Nat.floor (2 * x))).filter Nat.Prime).card : ℝ) - 1| ≤
      K / Real.log x + Real.log x / x := by
    norm_num at h ⊢
    exact h
  simpa only [Real.dist_eq] using hbound.trans_lt (herror.trans_lt (half_lt_self hepsilon))

#print axioms PrimeGap186.exists_abs_chebyshevPsi_sub_natCast_le_exp_neg_sqrtLog
#print axioms PrimeGap186.abs_psi_nat_sub_self_le_mul_div_log_of_exp_bound
#print axioms PrimeGap186.abs_psi_sub_self_le_mul_div_log_of_nat_bound
#print axioms PrimeGap186.exists_primeCounting_real_logSquare_error_of_psi_bound
#print axioms PrimeGap186.prime_band_logarithmic_weight_tendsto
#print axioms real_primes_closed_compare
#print axioms abs_closed_prime_count_sub_primeCounting_le_one
#print axioms exists_count_prefix_error
#print axioms scaled_prefix_error_margin
#print axioms exists_closed_final_prime_uniform
#print axioms closed_dyadic_prime_count_tendsto
end PrimeGap37.GateAuditPnt

end
section


/-! target168_gateaudit_center.md §4. A single prime has unit mass.
Truncating both endpoints leaves at most 168 integers for each shift. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

open GateAuditOrdinary (radius physical)
open GateAuditSel (profile model kernels q)
open RoughLabel (A)

def bulk (x : ℕ) := (Icc x (2*x)).filter Nat.Prime
def detected (i : Owner) (x : ℕ) := (Icc (x+shift i) (2*x-168+shift i)).filter Nat.Prime

theorem prime_bulk_limit :
    Tendsto (fun x : ℕ => ((bulk x).card:ℝ) * (Real.log x/x)) atTop (𝓝 1) := by
  have h := GateAuditPnt.closed_dyadic_prime_count_tendsto.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  convert h using 1
  funext x
  rw [Function.comp_apply,mul_comm]
  simp only [bulk,Nat.ceil_natCast,show (2:ℝ)*x = ((2*x:ℕ):ℝ) by norm_num,Nat.floor_natCast]

theorem removed (i : Owner) (hx : 168 ≤ x) :
    ((bulk x).card : ℝ) - 168 ≤ (detected i x).card ∧
      ((detected i x).card : ℝ) ≤ (bulk x).card := by
  let L := Icc (x+shift i) (2*x-168+shift i)
  let U := Icc x (2*x)
  have hh := Local.shift_bound i
  have hs : L ⊆ U := by intro n hn; exact mem_Icc.mpr (by have := mem_Icc.mp hn; omega)
  have h : detected i x ⊆ bulk x := filter_subset_filter _ hs
  have hd : bulk x \ detected i x ⊆ U \ L := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hn
    obtain ⟨h₁,hp⟩ := mem_filter.mp h₁
    exact mem_sdiff.mpr ⟨h₁,fun hn' => h₂ (mem_filter.mpr ⟨hn',hp⟩)⟩
  have he := card_le_card hd
  rw [card_sdiff_of_subset h,card_sdiff_of_subset hs] at he
  have hf : U.card - L.card = 168 := by
    unfold U L
    rw [Nat.card_Icc,Nat.card_Icc]
    omega
  rw [hf] at he
  constructor
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show (bulk x).card ≤ (detected i x).card+168 by omega)
  exact_mod_cast card_le_card h

theorem detected_limit (i : Owner) :
    Tendsto (fun x : ℕ => ((detected i x).card:ℝ) * (Real.log x/x)) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℕ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := prime_bulk_limit.sub (h.const_mul 168)
  rw [mul_zero,sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht prime_bulk_limit ?_ ?_
  · filter_upwards [eventually_ge_atTop 168] with x hx
    rw [←sub_mul]
    exact mul_le_mul_of_nonneg_right (removed i hx).1
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))) (by positivity))
  filter_upwards [eventually_ge_atTop 168] with x hx
  exact mul_le_mul_of_nonneg_right (removed i hx).2
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))) (by positivity))

theorem unit_profile (a : GateAuditOrdinary.Arm) (hx : 1 < x) (hm : x ≤ m)
    (hp : m.Prime) : profile a x m = 1 := by
  have ht : 1 ≤ physical x m := by
    have h : (1:ℝ) < x := by exact_mod_cast hx
    rw [physical,le_div_iff₀ (Real.log_pos h),one_mul]
    exact Real.log_le_log (zero_lt_one.trans h) (Nat.cast_le.mpr hm)
  have hq : max (1-physical x m/radius a) 0 = 0 := by
    apply max_eq_right
    rw [sub_nonpos,le_div_iff₀ (GateAuditSel.radius_pos a),one_mul]
    exact le_trans (by cases a <;> norm_num [radius]) ht
  have he : ({m} : Finset ℕ).powerset = {∅,{m}} := by
    simpa using powerset_insert (∅ : Finset ℕ) m
  simp [profile,hp.primeFactors,he,hq]

theorem label_prime (t : Test) (hx : 1 < x) (hm : x ≤ m) (hp : m.Prime) :
    label t x m = 1 := by
  cases t <;> norm_num [label,RoughLabel.prime_value _ _ hp,kernels,q,model,
    unit_profile _ hx hm hp]

theorem only_prime (t : Test) (i : Owner)
    (ht : t = .single 0 ∨ (∃ k, t = .inner 0 k ∨ t = .inner k 0) ∨ t = .last 0) :
    Tendsto (scalar t i) atTop (𝓝 1) := by
  apply (detected_limit i).congr'
  filter_upwards [eventually_ge_atTop 168] with x hx
  have hx' : 1 < x := by omega
  have hs : (window i x).filter Nat.Prime = detected i x := by
    ext m
    simp only [window,detected,mem_filter,mem_Icc]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    intro h
    exact ⟨⟨h.1,RoughHilbert.prime_rough h.2
      ((GateAuditOrdinary.cut_bounds hx' .small).2.trans_le (by omega))⟩,h.2⟩
  have hz (m : ℕ) (h : m ∈ window i x) :
      label t x m = if m.Prime then 1 else 0 := by
    by_cases hp : m.Prime
    · rw [ite_eq_left hp]
      exact label_prime t hx' (mem_Icc.mp (mem_filter.mp (window_subset i hx' h)).1).1 hp
    rw [ite_eq_right hp]
    rcases ht with rfl | ⟨k,rfl|rfl⟩ | rfl <;> simp [label,RoughLabel.atom,hp]
  rw [scalar,sum_congr rfl hz,←sum_filter,hs,sum_const,nsmul_eq_mul,mul_one]

#print axioms prime_bulk_limit
#print axioms removed
#print axioms detected_limit
#print axioms unit_profile
#print axioms label_prime
#print axioms only_prime
end
end PrimeGap37.GateAuditCenter

end
