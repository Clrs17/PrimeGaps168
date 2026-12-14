import Target168PreSMiddleTotal

/-! Song–Yue 10_preli.tex:294–305, D=2r. In the exact 168 range
q ≤ X^.539 the already imported 186 source suffices. It is stated
for a unit residue, so first remove d = gcd(a,q), retaining the
factor tau(q)^(2r) and applying 186 at X/d, q/d. -/
open Finset Filter
open scoped Classical Pointwise
noncomputable section
namespace PrimeGap37.PreS
open UnifiedError
open PreX (tau logCap ProgressionMoment)
variable {x q a n d k : ℕ}

#print axioms PrimeGap186.long_progression_card_divisors_pow_bound

theorem tau_product (n d : ℕ) : tau (d*n) ≤ tau d * tau n := by
  have h : (d*n).divisors.card ≤ d.divisors.card*n.divisors.card := by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le
  unfold tau
  exact_mod_cast h

theorem residue_divide (x a k : ℕ) (hq : 0 < q) (hd : 0 < d)
    (hdq : d ∣ q) (hda : d ∣ a) :
    residueSum (Icc 1 (3*x)) (fun n => tau n^k) q a ≤
    tau q^k * ∑ n ∈ (Icc 1 ⌈3*((x:ℝ)/d)⌉₊).filter
      (fun n : ℕ => n % (q/d) = (a/d) % (q/d)), (n.divisors.card:ℝ)^k := by
  rw [residueSum,mul_sum]
  have hdiv {n : ℕ} (h : Nat.ModEq q n a) : d ∣ n := (h.dvd_iff hdq).mpr hda
  refine Finset.sum_le_sum_of_injOn (fun n : ℕ => n/d) ?_ ?_ ?_ ?_
  · intro n hn m hm h
    exact (Nat.mul_div_cancel' (hdiv (mem_filter.mp hn).2)).symm.trans
      ((congrArg (d * ·) h).trans (Nat.mul_div_cancel' (hdiv (mem_filter.mp hm).2)))
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hn,hh⟩ := mem_filter.mp hn
    obtain ⟨hn0,hn1⟩ := mem_Icc.mp hn
    have hd' := hdiv hh
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hd') hd,?_⟩,?_⟩
    · apply (Nat.cast_le (α:=ℝ)).mp
      refine le_trans ?_ (Nat.le_ceil _)
      rw [Nat.cast_div_charZero hd',←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn1) (Nat.cast_nonneg _)
    change Nat.ModEq (q/d) (n/d) (a/d)
    apply Nat.ModEq.mul_left_cancel' hd.ne'
    rwa [Nat.mul_div_cancel' hdq,Nat.mul_div_cancel' hd',Nat.mul_div_cancel' hda]
  · intro n hn
    have hg := hdiv (mem_filter.mp hn).2
    change tau n^k ≤ tau q^k * tau (n/d)^k
    rw [←mul_pow]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    calc
      _ = tau (d*(n/d)) := by rw [Nat.mul_div_cancel' hg]
      _ ≤ _ := (tau_product _ _).trans
        (mul_le_mul_of_nonneg_right (PreUX.tau_mono hq hdq) (Nat.cast_nonneg _))
  intro n _ _
  unfold tau
  positivity

theorem divide_range (hx : 1 ≤ (x:ℝ)) (hx' : Real.exp 1 ≤ (x:ℝ)^(0.461:ℝ))
    (hq : 0 < q) (hQ : (q:ℝ) ≤ (x:ℝ)^(0.539:ℝ)) (hd : 0 < d) (hdq : d ∣ q) :
    Real.exp 1 ≤ (x:ℝ)/d ∧ ((q/d:ℕ):ℝ) ≤ ((x:ℝ)/d)^(0.539:ℝ) := by
  have hxd := zero_lt_one.trans_le hx
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le h1
  have h2 : (d:ℝ) ≤ (x:ℝ)^(0.539:ℝ) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hq hdq)).trans hQ
  constructor
  · rw [le_div_iff₀ hd0]
    refine (mul_le_mul hx' h2 (by positivity) (by positivity)).trans_eq ?_
    rw [←Real.rpow_add hxd,show (0.461:ℝ)+0.539=1 by norm_num,Real.rpow_one]
  rw [Nat.cast_div_charZero hdq,Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  refine (div_le_div_of_nonneg_right hQ hd0.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  exact (Real.rpow_le_rpow_of_exponent_le h1
    (show (0.539:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)

theorem progression_moment (r : ℕ) :
    ∃ b : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ProgressionMoment x r b K := by
  obtain ⟨P,K,hK,h⟩ := PrimeGap186.long_progression_card_divisors_pow_bound 0.539
    (by norm_num) (by norm_num) (2*r) 3 (by norm_num)
  let b := max (2*r) P
  refine ⟨b,K,hK,?_⟩
  filter_upwards [eventually_ge_atTop 1,((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.461)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop (Real.exp 1))]
    with x hx hx'
  intro q hq hQ a
  let d := Nat.gcd a q
  have hd : 0 < d := Nat.gcd_pos_of_pos_right a hq
  have hdq : d ∣ q := Nat.gcd_dvd_right a q
  have hda : d ∣ a := Nat.gcd_dvd_left a q
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx
  obtain ⟨h0,h1⟩ := divide_range hx1 hx' hq hQ hd hdq
  have hc := h _ h0 (q/d) (a/d) (Nat.div_pos (Nat.le_of_dvd hq hdq) hd)
    h1 (Nat.coprime_div_gcd_div_gcd hd)
  refine (residue_divide x a (2*r) hq hd hdq hda).trans
    ((mul_le_mul_of_nonneg_left hc (pow_nonneg (Nat.cast_nonneg _) _)).trans ?_)
  have h2 : K*((x:ℝ)/d)/((q/d:ℕ):ℝ) = K*((x:ℝ)/q) := by
    rw [Nat.cast_div_charZero hdq]
    field_simp
  rw [h2,show tau q^(2*r)*(K*((x:ℝ)/q)*Real.log ((x:ℝ)/d)^P) =
    K*((x:ℝ)/q*tau q^(2*r)*Real.log ((x:ℝ)/d)^P) by ring]
  have h3 : 1 ≤ (x:ℝ)/d := (Real.one_le_exp (by norm_num)).trans h0
  have h4 : 1 ≤ logCap x := le_add_of_nonneg_right (Real.log_nonneg hx1)
  have h5 : Real.log ((x:ℝ)/d) ≤ logCap x := by
    refine (Real.log_le_log (zero_lt_one.trans_le h3) ?_).trans
      (le_add_of_nonneg_left zero_le_one)
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have h6 : Real.log ((x:ℝ)/d)^P ≤ logCap x^b :=
    (pow_le_pow_left₀ (Real.log_nonneg h3) h5 P).trans
      (pow_le_pow_right₀ h4 (le_max_right _ _))
  apply mul_le_mul_of_nonneg_left _ hK.le
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  have ht := PreX.tau_one hq
  have he : (x:ℝ)/q ≤ 3*(x:ℝ)/q :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact mul_le_mul (mul_le_mul he (pow_le_pow_right₀ ht (le_max_left _ _))
    (pow_nonneg (zero_le_one.trans ht) _) (by positivity)) h6
    (pow_nonneg (Real.log_nonneg h3) _) (mul_nonneg (by positivity)
      (pow_nonneg (zero_le_one.trans ht) _))

#print axioms tau_product
#print axioms residue_divide
#print axioms divide_range
#print axioms progression_moment

end PrimeGap37.PreS
end

