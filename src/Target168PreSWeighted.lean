import Target168PreSSettlement

/-! Bilinear §§1,2,7 and outer §3. Restore the exceptional tiny-prime
part with the 186 threshold. The physical convolution has the same
divisor/log growth as in PreU, and 186 interpolation restores any
fixed divisor power including J=7. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Opening PeriodFront.Bilinear PeriodFront.Sieved
open PeriodFront.SAudit PrimeGap37.MissingMacro PrimeGap37.MissingMacro.GateAudit

def Physical (x : ℕ) (γ : ℝ) (dual : Bool) (m : ℕ) : Prop :=
  Squarefree m ∧ ∃ r q v D : ℕ, m=r*q ∧ v ∣ q ∧ D ∣ r ∧
    Input (logAt x m) γ (γ-logAt x r) (Joint dual (logAt x v)) (logAt x D)

theorem physical_level {x : ℕ} (hx : 1<x) {γ : ℝ} {dual : Bool} {T : Finset ℕ}
    (ht : ∀ m ∈ T, Physical x γ dual m) :
    T ⊆ Icc 1 ⌊(x:ℝ)^(0.539:ℝ)⌋₊ := by
  intro m hm
  obtain ⟨hs,_,_,_,_,_,_,_,hi⟩ := ht m hm
  have hp := Nat.pos_of_ne_zero hs.ne_zero
  exact mem_Icc.mpr ⟨hp,level hx hp (hi.tu.trans (by norm_num))⟩

theorem physical_assign {x : ℕ} (hx : 1<x) {γ : ℝ} {dual : Bool} {T : Finset ℕ}
    (ht : ∀ m ∈ T, Physical x γ dual m)
    (hd : ∀ m : ℕ, Squarefree m → smallPrimePart (cut x) m ≤ Sieved.size x →
      logAt x (m.gcd (tiny (cut x))) ≤ drift) :
    ∃ F : ℕ → Member, ∀ m ∈ T.filter (fun m => ¬ Sieved.size x < (smallPrimePart (cut x) m:ℝ)),
      Squarefree m ∧ assigned x (tiny (cut x)) γ dual m (F m) := by
  let U := T.filter (fun m => ¬ Sieved.size x < (smallPrimePart (cut x) m:ℝ))
  have hex (m : ℕ) : ∃ z : Member, m ∈ U →
      Squarefree m ∧ assigned x (tiny (cut x)) γ dual m z := by
    by_cases hm : m ∈ U
    · obtain ⟨hs,r,q,v,D,he,hv,hD,hi⟩ := ht m (mem_filter.mp hm).1
      have ha := hd m hs (le_of_not_gt (mem_filter.mp hm).2)
      exact ⟨_,fun _ => ⟨hs,strip_integer hx hs ha he hv hD hi⟩⟩
    · exact ⟨(0,0),fun h => False.elim (hm h)⟩
  choose F hF using hex
  exact ⟨F,hF⟩

variable {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W : ℝ} {k s : ℕ}

set_option maxHeartbeats 1300000 in
theorem physical_unweighted
    (hDK : ExtR5.DeligneKatzRankFour 19) (u : EitherSide active M N α β c C W k s)
    (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ (γ : ℝ) (dual : Bool) (T : Finset ℕ) (G : ℕ),
      N x i = (x:ℝ)^γ → (∀ m ∈ T, Physical x γ dual m) →
      0<G → (∀ m ∈ T, m∣G) → ∀ a : ℕ, a.Coprime G →
        (∑ m ∈ T, ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) m a‖) ≤
          K*x/(Real.log x)^A := by
  obtain ⟨K,hK,h⟩ := high_range hDK u A hA
  obtain ⟨E,hE,he⟩ := convolution_exception k 0 C A u.upper hA
  refine ⟨E*W^2+K,by positivity,?_⟩
  filter_upwards [h,u.data,small_drift,eventually_gt_atTop 1,
     (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually he] with x hx hd hs hx' he'
  intro i hi γ dual T G hn ht hG hg a ha
  obtain ⟨_,hm,hm',hn',hf,hg'⟩ := hd i hi
  have hp : 0 < (x:ℝ)^(0.3:ℝ) := by positivity
  have hcost := he' T (fun _ => a) (α x i) (β x i) (M x i) (N x i) c W
    (physical_level hx' ht) (fun m h => ha.of_dvd_right (hg m h))
    (hp.trans_le hm') (hp.trans_le hn') u.lower u.bound hm
    (fun m h => ⟨(hf m h).1,(hf m h).2.1⟩) (fun m h => ⟨(hg' m h).1,(hg' m h).2.1⟩)
    (fun m h => (hf m h).2.2) (fun m h => (hg' m h).2.2)
  simp only [pow_zero,one_mul] at hcost
  obtain ⟨F,hF⟩ := physical_assign hx' ht hs
  have hrest := hx i hi γ dual _ F G hn hF hG (fun m h => hg m (mem_filter.mp h).1) a ha
  rw [←sum_filter_add_sum_filter_not T (fun m => Sieved.size x < (smallPrimePart (cut x) m:ℝ))]
  exact (add_le_add hcost hrest).trans_eq (by ring)

set_option maxHeartbeats 1100000 in
theorem weighted_high
    (hDK : ExtR5.DeligneKatzRankFour 19) (u : EitherSide active M N α β c C W k s)
    (J : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ (γ : ℝ) (dual : Bool) (T : Finset ℕ) (G : ℕ),
      N x i = (x:ℝ)^γ → (∀ m ∈ T, Physical x γ dual m) →
      0<G → (∀ m ∈ T, m∣G) → ∀ a : ℕ, a.Coprime G →
        (∑ m ∈ T, (m.divisors.card:ℝ)^J *
            ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) m a‖) ≤
          K*x/(Real.log x)^A := by
  obtain ⟨P,L,hL,growth⟩ := weighted_fullDiscrepancy_positiveSupport_log_growth
    0.539 (by norm_num) (by norm_num) (2*k+1) (2*J) ((2*k:ℕ):ℝ) (C^3) (one_le_pow₀ u.upper)
  obtain ⟨D,hD,h⟩ := physical_unweighted hDK u (2*A+P) (by positivity)
  refine ⟨D + (L*W^2+1),by positivity,?_⟩
  filter_upwards [h,u.data,eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Real.exp 1))]
      with x hv hdata hx' hx
  intro i hi γ dual T G hn ht hG hg a ha
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx'
  have hx0 := zero_lt_one.trans hx1
  let f := finiteConvolution (α x i) (β x i)
  have hsmall := hv i hi γ dual T G hn ht hG hg a ha
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hdata i hi
  have hpow := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1:ℝ)/8 ≤ 0.3)
  have hh : PreU.validEighth x (M x i) (N x i) c C W k (α x i) (β x i) :=
    ⟨h1,h2,hpow.trans h3,hpow.trans h4,h5,h6⟩
  have hd := PreU.masked_growth_data hx1.le u.lower u.upper u.bound hh 1
  have he : f.filter (fun t => t.Coprime 1) = f := by ext; simp
  rw [he] at hd
  have hb := growth x hx (W^2) (sq_nonneg W) T (physical_level hx' ht) (fun _ => a)
    (fun m h => ha.of_dvd_right (hg m h)) f hd.1 hd.2
  have hlarge : (∑ q ∈ T, (q.divisors.card:ℝ)^(2*J) * ‖fullDiscrepancy f q a‖) ≤
      (L*W^2+1) * x * (Real.log x)^P :=
    hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx0.le) (by positivity))
  exact sum_divisor_weighted_log_saving_of_two_bounds T J
    (fun q => ‖fullDiscrepancy f q a‖) (fun _ _ => norm_nonneg _)
    x (Real.log x) A D (L*W^2+1) P hx0.le (Real.log_pos hx1) hD (by positivity) hsmall hlarge

#print axioms physical_level
#print axioms physical_assign
#print axioms physical_unweighted
#print axioms weighted_high
end PrimeGap37.PreS
end
