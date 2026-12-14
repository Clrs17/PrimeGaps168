import Target168HelmCertReplayInterval
section
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric
namespace PrimeGap186
theorem presieving_le_mul_log_eventually
    (H : Finset ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      (presievingModulus H x : ℝ) ≤ c * Real.log x := by
  classical
  let P : Finset ℕ :=
    H.biUnion (fun h => H.biUnion (fun k => (Nat.dist h k).primeFactors))
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    obtain ⟨h, _, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨k, _, hp⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hp
  have hlog2 : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlog3 : Tendsto (fun x : ℝ => Real.log (Real.log (Real.log x)))
      atTop atTop := Real.tendsto_log_atTop.comp hlog2
  have hsub : ∀ᶠ x : ℝ in atTop,
      P ⊆ Nat.primesLE ⌊Real.log (Real.log (Real.log x))⌋₊ := by
    apply (Filter.eventually_all_finset P).mpr
    intro p hp
    filter_upwards [hlog3.eventually_ge_atTop (p : ℝ)] with x hx
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff' (hP p hp).ne_zero).mpr hx, hP p hp⟩
  have hsmall : ∀ᶠ x : ℝ in atTop,
      ‖Real.log (Real.log x) ^ Real.log 4‖ ≤
        c * ‖Real.log x ^ (1 : ℝ)‖ :=
    Real.tendsto_log_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop (Real.log 4)
        (show (0 : ℝ) < 1 by norm_num)).bound hc)
  filter_upwards [hsub, hsmall,
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    hlog2.eventually_gt_atTop 0, hlog3.eventually_ge_atTop 0]
    with x hxsub hxsmall hl hll hlll
  have hW : presievingModulus H x =
      primorial ⌊Real.log (Real.log (Real.log x))⌋₊ := by
    change (∏ p ∈ Nat.primesLE ⌊Real.log (Real.log (Real.log x))⌋₊ ∪ P, p) = _
    rw [Finset.union_eq_left.mpr hxsub, primorial_eq_prod_primesLE]
  calc
    (presievingModulus H x : ℝ) ≤
        (4 : ℝ) ^ ⌊Real.log (Real.log (Real.log x))⌋₊ := by
      rw [hW]
      exact_mod_cast primorial_le_four_pow ⌊Real.log (Real.log (Real.log x))⌋₊
    _ = (4 : ℝ) ^ ((⌊Real.log (Real.log (Real.log x))⌋₊ : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ ≤ (4 : ℝ) ^ Real.log (Real.log (Real.log x)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hlll)
    _ = Real.log (Real.log x) ^ Real.log 4 := by
      rw [Real.rpow_def_of_pos (show (0 : ℝ) < 4 by norm_num),
        Real.rpow_def_of_pos hll]
      congr 1
      ring
    _ ≤ c * Real.log x := by
      simpa only [Real.rpow_one,
        Real.norm_of_nonneg (Real.rpow_nonneg hll.le _),
        Real.norm_of_nonneg hl.le] using hxsmall

end PrimeGap186
end

section


/-! target168_helmcert_audit.md §9. Uniform interval remainder for an
actual pair of 74-state records, then for their weighted square. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Interval
noncomputable section
open Box (Owner)
open Bridge (Tables)
open Local (Config Index localScale actualKernel)
open Harmonic (wheel majorant)
open Period (Leg encode weight value mean)
open Mass (fullMass)
variable {x W M : ℕ} {i : Owner}

theorem delta_bound (a b : Config x W i) (hp : ∀ p : Index x W, 168 < p.val)
    (S : Finset (Index x W)) (M r : ℕ) (hm : 0 < M)
    (hc : ∀ p ∈ S, Nat.Coprime M p.val) :
    |delta a b S M r| ≤ ∏ p ∈ S, (localScale p.val)^8 := by
  induction S using Finset.induction_on generalizing M r with
  | empty =>
    simpa only [delta,part,average,prod_empty,sum_const,nsmul_eq_mul,mul_one] using
      wheel_error x r hm
  | @insert p S hn ih =>
    have hh := hc p (mem_insert_self _ _)
    have hs : ∀ j ∈ S, Nat.Coprime M j.val := fun j hj => hc j (mem_insert_of_mem hj)
    have ht : ∀ j ∈ S, Nat.Coprime (M*p.val) j.val := by
      intro j hj
      refine Nat.Coprime.mul_left (hs j hj)
        ((Nat.coprime_primes (Local.is_prime p) (Local.is_prime j)).mpr ?_)
      exact fun h => hn ((Subtype.ext h : p = j).symm ▸ hj)
    rw [split_delta a b S p hn hm hh r,prod_insert hn]
    refine (abs_add_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (allowance (hp p) (a p) (b p))
      (prod_nonneg fun _ _ => by positivity))
    rw [add_mul,sum_mul,abs_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih M r hm hs) (abs_nonneg _))
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ih _ _ (Nat.mul_pos hm (Local.is_prime p).pos) ht)
      (abs_nonneg _)

theorem value_bound (a b : Config x W i) (hw : 0 < W)
    (hp : ∀ p : Index x W, 168 < p.val) (r : ℕ) :
    |(∑ n ∈ wheel x W r, value a n * value b n) - (x:ℝ)/W * actualKernel a b|
      ≤ (fullMass x W)^8 := by
  have hc : ∀ p ∈ (univ : Finset (Index x W)), Nat.Coprime W p.val :=
    fun p _ => ((Local.is_prime p).coprime_iff_not_dvd.mpr (Local.not_dvd p)).symm
  have h := delta_bound a b hp univ W r hw hc
  rw [prod_pow,Local.scale_product] at h
  simpa only [delta,part,average,atom,prod_mul_distrib,value,actualKernel,fullMass] using h

theorem majorant_expansion (t : Tables) (W r : ℕ) (i : Owner) (hx : 1 < x) :
    majorant t x W r i =
      ∑ u : Leg t x W i, ∑ v : Leg t x W i,
        weight u * weight v * ∑ n ∈ wheel x W r, value (encode u) n * value (encode v) n := by
  rw [majorant]
  simp_rw [←Period.expansion t W i _ hx]
  simp only [Period.series,pow_two,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  ring

def normOne (t : Tables) (x W : ℕ) (i : Owner) : ℝ :=
  ∑ u : Leg t x W i, |weight u|

theorem weighted_bound (t : Tables) (i : Owner) (hx : 1 < x) (hw : 0 < W)
    (hp : ∀ p : Index x W, 168 < p.val) (r : ℕ) :
    |majorant t x W r i - (x:ℝ)/W * mean t x W i| ≤
      (normOne t x W i)^2 * (fullMass x W)^8 := by
  rw [majorant_expansion t W r i hx,Period.mean_expansion,normOne,pow_two,sum_mul_sum]
  simp only [mul_sum,sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [←mul_sum,mul_left_comm ((x:ℝ)/W),←mul_sub,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (value_bound (encode u) (encode v) hw hp r)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

#print axioms delta_bound
#print axioms value_bound
#print axioms majorant_expansion
#print axioms weighted_bound
end
end PrimeGap37.Helmert.Interval

end

section


/-! target168_helmcert_audit.md §9. Sum over actual retained roots and
the auxiliary divisor. The factor G cancels after summing its full range. -/
open Finset PrimeGap186
open scoped Classical
namespace PrimeGap37.Helmert.Interval
noncomputable section
open Box (Owner)
open Bridge (Tables rho)
open Harmonic (Ret allowed ownerRoot retProduct phiRet BR Bx G)
open Period (Active Leg weight)
open Mass (fullMass names Q)
variable {x W : ℕ} {i : Owner} {t : Tables}

theorem phiRet_pos (s : Ret i x) : 0 < phiRet s := by
  refine prod_pos fun k _ => Nat.cast_pos.mpr (Nat.totient_pos.mpr ?_)
  exact Nat.succ_pos _

theorem phiRet_le (s : Ret i x) : phiRet s ≤ (retProduct s:ℝ) := by
  rw [retProduct,Nat.cast_prod]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_le.mpr (Nat.totient_le _))

theorem supported_leg (u : Leg t x W i) (hx : 1 < x) :
    1 ≤ (x:ℝ)^(0.499995:ℝ) * ((phiRet u.1.val)⁻¹ * (1/(u.2.val.totient:ℝ))) := by
  have hp := phiRet_pos u.1.val
  have hb : (0:ℝ) < u.2.val.totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Harmonic.allowed_iff.mp u.2.property).1.1)
  rw [one_div,←mul_inv,←div_eq_mul_inv,one_le_div₀ (mul_pos hp hb)]
  exact (mul_le_mul (phiRet_le _) (Nat.cast_le.mpr (Nat.totient_le _)) hb.le
    (Nat.cast_nonneg _)).trans
    (Harmonic.leg_support t i u.1.val hx u.1.property u.2.property)

theorem active_mass (t : Tables) (i : Owner) (W : ℕ) (hx : 1 < x) :
    (∑ u : Active t x W i, (phiRet u.val)⁻¹) ≤ (fullMass x W)^36 := by
  let e := fun u : Active t x W i => fun j : Fin 36 =>
    (⟨names u.val j, Mass.retained_Q t _ hx u.property j⟩ : ↥(Q x W))
  have hi : Function.Injective e := by
    intro a b h
    exact Subtype.ext (Mass.names_inj x i (funext fun j => congrArg Subtype.val (congrFun h j)))
  have hsum :
      (∑ v : Fin 36 → ↥(Q x W), ∏ j, ((v j).val.totient:ℝ)⁻¹) = (fullMass x W)^36 := by
    rw [←Fintype.prod_sum (fun _ : Fin 36 => fun a : ↥(Q x W) => (a.val.totient:ℝ)⁻¹)]
    simp only [prod_const,card_univ,Fintype.card_fin,Period.mass_eq,
      Finset.sum_coe_sort (Q x W) (fun a : ℕ => (a.totient:ℝ)⁻¹)]
  rw [←hsum]
  refine sum_le_sum_of_injOn e hi.injOn (subset_univ _) (fun u _ => ?_)
    (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
  exact (Mass.names_phi u.val).symm.le

theorem leg_count (t : Tables) (i : Owner) (W : ℕ) (hx : 1 < x) :
    (∑ _ : Leg t x W i, (1:ℝ)) ≤
      (x:ℝ)^(0.499995:ℝ) * ((fullMass x W)^36 * G x W) := by
  refine le_trans (sum_le_sum fun u _ => supported_leg u hx) ?_
  rw [←mul_sum,Fintype.sum_prod_type]
  simp only [←mul_sum,←sum_mul,Finset.sum_coe_sort (allowed x W) (fun a : ℕ => 1/(a.totient:ℝ))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (active_mass t i W hx) (Harmonic.G_pos hx W).le) (by positivity)

theorem normOne_bound (t : Tables) (i : Owner) (hx : 1 < x) (hw : 0 < W)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ q, |RealCell.lifted t q| ≤ C) :
    normOne t x W i ≤ (x:ℝ)^(0.499995:ℝ) * C * (fullMass x W / BR x W)^37 := by
  let A := (BR x W)⁻¹^36 * (C*(fullMass x W/Bx x W)/rho/G x W)
  have hB := Harmonic.Bx_pos hx hw
  have hR := Harmonic.BR_pos hx hw
  have hG := Harmonic.G_pos hx W
  have hρ := Mass.rho_positive
  have hF : 0 < fullMass x W := harmonic_fragment_mass_pos _ _ _
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    normOne t x W i ≤ ∑ _ : Leg t x W i, 1*A :=
      sum_le_sum fun u _ => by rw [one_mul]; exact Period.weight_bound t i hx hw hc hf u
    _ ≤ (x:ℝ)^(0.499995:ℝ) * ((fullMass x W)^36 * G x W) * A := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (leg_count t i W hx) ha
    _ = _ := by
      unfold A BR
      field_simp

#print axioms phiRet_pos
#print axioms phiRet_le
#print axioms supported_leg
#print axioms active_mass
#print axioms leg_count
#print axioms normOne_bound
end
end PrimeGap37.Helmert.Interval

end

section


/-! target168_helmcert_audit.md §9. Presieving, normalization and the
vanishing genuine, unmarked, prime square. The progression may vary with x. -/
open Finset Filter PrimeGap186
open scoped Topology
namespace PrimeGap37.Helmert.Interval
noncomputable section
open Box (Owner)
open Bridge (Tables rho)
open Harmonic (actual majorant independent BR Bx Pscale)
open Local (Index)
open Mass (fullMass W)
variable {x w : ℕ}

theorem W_log (H : Finset ℕ) : ∀ᶠ x : ℕ in atTop, (W H x:ℝ) ≤ Real.log x := by
  simpa only [W,one_mul] using (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (presieving_le_mul_log_eventually H 1 zero_lt_one)

theorem B_log (hx : 1 < x) (hw : 0 < w) : Bx x w ≤ Real.log x := by
  have hp : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hm : (w.totient:ℝ)/w ≤ 1 :=
    (div_le_one (by exact_mod_cast hw)).mpr (Nat.cast_le.mpr (Nat.totient_le _))
  exact mul_le_of_le_one_left hp.le hm

theorem x_split (hx : 1 < x) :
    ((x:ℝ)^(0.499995:ℝ))^2 = (x:ℝ)/(x:ℝ)^(0.00001:ℝ) := by
  have hx₀ : (0:ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  rw [eq_div_iff (Real.rpow_pos_of_pos hx₀ _).ne',pow_two,
    ←Real.rpow_add hx₀,←Real.rpow_add hx₀]
  norm_num

theorem normalized (hx : 1 < x) (hw : 0 < w) (C : ℝ) :
    ((x:ℝ)^(0.499995:ℝ) * C * (fullMass x w / BR x w)^37)^2 * (fullMass x w)^8 /
      Pscale x w =
    (C^2 * rho⁻¹^38 * (fullMass x w / Bx x w)^82) *
      ((w:ℝ) * (Bx x w)^45 / (x:ℝ)^(0.00001:ℝ)) := by
  have hρ := Mass.rho_positive
  have hB := Harmonic.Bx_pos hx hw
  have hx₀ : (0:ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  rw [Harmonic.Pscale_eq,BR,mul_pow,mul_pow,x_split hx]
  field_simp

def envelope (x w : ℕ) (C : ℝ) : ℝ :=
  (C^2 * rho⁻¹^38 * (fullMass x w / Bx x w)^82) *
    ((Real.log x)^46 / (x:ℝ)^(0.00001:ℝ))

theorem normalized_le (t : Tables) (i : Owner) (r : ℕ) (hx : 1 < x) (hw : 0 < w)
    (hw' : (w:ℝ) ≤ Real.log x) (hp : ∀ p : Index x w, 168 < p.val)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ q, |RealCell.lifted t q| ≤ C) :
    |majorant t x w r i - (x:ℝ)/w * Period.mean t x w i| / Pscale x w ≤ envelope x w C := by
  have hn : 0 ≤ normOne t x w i := sum_nonneg fun _ _ => abs_nonneg _
  have h₁ := (weighted_bound t i hx hw hp r).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (normOne_bound t i hx hw hc hf) 2)
      (by positivity))
  refine le_trans (div_le_div_of_nonneg_right h₁ (Harmonic.Pscale_pos hx hw).le) ?_
  rw [normalized hx hw,envelope]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
    (by positivity)
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  rw [show (Real.log x)^46 = Real.log x * (Real.log x)^45 by exact pow_succ' _ 45]
  exact mul_le_mul hw' (pow_le_pow_left₀ (Harmonic.Bx_pos hx hw).le (B_log hx hw) _)
    (pow_nonneg (Harmonic.Bx_pos hx hw).le _) hlog.le

theorem log_zero :
    Tendsto (fun x : ℕ => (Real.log x)^46 / (x:ℝ)^(0.00001:ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((46:ℕ):ℝ)
    (show (0:ℝ) < 0.00001 by norm_num)).tendsto_div_nhds_zero
  simpa only [Real.rpow_natCast,Function.comp_def] using
    h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem envelope_zero (H : Finset ℕ) (C : ℝ) :
    Tendsto (fun x : ℕ => envelope x (W H x) C) atTop (𝓝 0) := by
  simpa only [envelope,mul_zero] using
    ((((Mass.mass_limit H).pow 82).const_mul (C^2 * rho⁻¹^38)).mul log_zero)

theorem interval_zero (t : Tables) (i : Owner) (H : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => |majorant t x (W H x) (b x) i -
       (x:ℝ)/(W H x) * Period.mean t x (W H x) i| / Pscale x (W H x)) atTop (𝓝 0) := by
  obtain ⟨C,hc,hf⟩ := Period.value_bound t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (envelope_zero H C) ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_nonneg (abs_nonneg _) (Harmonic.Pscale_pos hx (Mass.W_positive H x)).le
  · filter_upwards [eventually_gt_atTop 1,W_log H,Period.eventually_large H] with x hx hw hp
    exact normalized_le t i (b x) hx (Mass.W_positive H x) hw hp hc hf

theorem diagonal_zero (t : Tables) (i : Owner) (H : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => |majorant t x (W H x) (b x) i -
       (x:ℝ)/(W H x) * independent t x (W H x) i| / Pscale x (W H x)) atTop (𝓝 0) := by
  have h := (interval_zero t i H b).add (Period.compare_limit t i H)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_nonneg (abs_nonneg _) (Harmonic.Pscale_pos hx (Mass.W_positive H x)).le
  · filter_upwards [eventually_gt_atTop 1] with x hx
    rw [←add_div]
    refine div_le_div_of_nonneg_right ?_ (Harmonic.Pscale_pos hx (Mass.W_positive H x)).le
    simpa only [←mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (x:ℝ)/(W H x) by positivity)] using
      abs_sub_le (majorant t x (W H x) (b x) i) ((x:ℝ)/(W H x) * Period.mean t x (W H x) i)
        ((x:ℝ)/(W H x) * independent t x (W H x) i)

theorem actual_zero (t : Tables) (i : Owner) (H : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => actual t x (W H x) (b x) i / Pscale x (W H x)) atTop (𝓝 0) :=
  Mass.prime_remaining t H i b (diagonal_zero t i H b)

#print axioms PrimeGap186.presieving_le_mul_log_eventually
#print axioms W_log
#print axioms B_log
#print axioms x_split
#print axioms normalized
#print axioms normalized_le
#print axioms log_zero
#print axioms envelope_zero
#print axioms interval_zero
#print axioms diagonal_zero
#print axioms actual_zero
end
end PrimeGap37.Helmert.Interval

end
