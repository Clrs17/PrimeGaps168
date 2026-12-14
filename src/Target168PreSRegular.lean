import Target168PreSProfile

/-! Uniform 186 profile and support in the free column. The real
extension is a step in x, with derivatives taken in the argument t
only, exactly as in 186:132744. -/
open Finset Filter PrimeGap186
open scoped Classical ContDiff
noncomputable section
namespace PrimeGap37.PreSmooth
open PreUX
open PeriodFront.Outer (shortSW supported)
variable {x e : ℕ} {N : ℝ}

def psi (e : ℕ) (x : ℝ) := profile (resolution e ⌊x⌋₊)
def beta (e x : ℕ) (N : ℝ) := positiveCompactProfileSequence (psi e x) 4 N 0

theorem regular (e : ℕ) :
    ∀ᶠ x : ℝ in atTop, 12 ≤ (resolution e ⌊x⌋₊ : ℝ) ∧
      (resolution e ⌊x⌋₊ : ℝ) ≤ Real.log x ^ (e+4) := by
  filter_upwards [(tendsto_nat_floor_atTop (α:=ℝ)).eventually
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12)),(tendsto_nat_floor_atTop (α:=ℝ)).eventually
    (eventually_ge_atTop 1),eventually_ge_atTop (0:ℝ)] with x h1 h2 h3
  change 12 ≤ Real.log (⌊x⌋₊:ℝ) at h1
  have h := resolution_size e h1
  have hf : (0:ℝ) < ⌊x⌋₊ := by exact_mod_cast h2
  refine ⟨by exact_mod_cast h.1,?_⟩
  have hh : resolution e ⌊x⌋₊ ≤ cap (resolution e ⌊x⌋₊) ⌊x⌋₊ := by unfold cap; omega
  exact ((Nat.cast_le.mpr hh).trans h.2).trans (pow_le_pow_left₀ (by linarith)
    (Real.log_le_log hf (Nat.floor_le h3)) _)

theorem psi_d (e J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 12 ≤ (resolution e ⌊x⌋₊:ℝ) →
      (resolution e ⌊x⌋₊:ℝ) ≤ Real.log x ^ (e+4) → ∀ j ≤ J, ∀ t : ℝ,
      ‖iteratedDeriv j (psi e x) t‖ ≤ C * (Real.log x) ^ (((e+4)*J:ℕ):ℝ) := by
  obtain ⟨C,hC,h⟩ := profile_d J
  refine ⟨C,hC,fun x h1 h2 j hj t => ?_⟩
  rw [Real.rpow_natCast,pow_mul]
  exact (h (resolution e ⌊x⌋₊) (by linarith) j hj t).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 J) hC.le)

theorem beta_eval (hR : 12 ≤ resolution e x) (hN : 0 < N) (n : ℕ) :
    beta e x N n = (weight (resolution e x) ((n:ℝ)/N):ℂ) := by
  rw [beta,psi,Nat.floor_natCast]
  exact positiveCompactProfileSequence_apply (1/2) 4 N (by norm_num) hN _
    (profile_support (by exact_mod_cast hR)) n

theorem beta_supported (hR : 12 ≤ resolution e x) (hN : 0 < N) (hl : 1 ≤ Real.log x) :
    supported x N (1/2) 4 1 3 (beta e x N) := by
  intro n hn
  have hne := Finsupp.mem_support_iff.mp hn
  rw [beta_eval hR hN] at hne
  have ht := profile_support (R:=resolution e x) (by exact_mod_cast hR)
    (show ((n:ℝ)/N) ∈ Function.support (profile (resolution e x)) from hne)
  have h1 := (le_div_iff₀ hN).mp ht.1
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n from lt_of_lt_of_le (by positivity) h1)
  refine ⟨h1,(div_le_iff₀ hN).mp ht.2,?_⟩
  rw [beta_eval hR hN,Complex.norm_real,Real.norm_eq_abs,one_mul]
  exact (profile_bound _ _).trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (PreX.tau_one hn')) (one_le_pow₀ hl))

theorem beta_sw (e : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ N : ℝ, (x:ℝ)^((1:ℝ)/8) ≤ N →
      shortSW x N A K 1 (beta e x N) := by
  obtain ⟨C,hC,h⟩ := psi_d e 2
  obtain ⟨K,X,hK,_,hs⟩ := positiveCompactProfile_fixedMask_uniform_log_saving
    A (1/8) (1/2) 4 C (((e+4)*2:ℕ):ℝ) hA (by norm_num) (by norm_num) (by norm_num) hC.le
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((regular e).and (eventually_ge_atTop X))] with x hx
  intro N hN q r a hq hr ha
  rw [pow_one]
  refine hs x hx.2 N hN _ (profile_smooth _) (profile_support hx.1.1) ?_ q hq r hr a ha
  intro t
  exact ⟨by simpa only [psi,iteratedDeriv_zero] using h x hx.1.1 hx.1.2 0 (by omega) t,
    h x hx.1.1 hx.1.2 2 le_rfl t⟩

#print axioms regular
#print axioms psi_d
#print axioms beta_eval
#print axioms beta_supported
#print axioms beta_sw
end PrimeGap37.PreSmooth
end


/-! A label consists only of a physical integer m under the original
core. Normalization N=x/m and the logarithmic bin of m are shared.
The d≤x^.45 range can use the unconditional integer-interval estimate. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreSmooth
open PeriodFront.Outer
open PreUX PreU
open RoughLabel (a lam I)
variable {x e k m : ℕ}

def mainCore (k e x d : ℕ) :=
  if (x:ℝ)^(0.45:ℝ) < d then PreTag.core k x (resolution e x) d else 0

def M (_ : ℕ) (m : ℕ) : ℝ := m
def N (x m : ℕ) : ℝ := (x:ℝ)/m
def F (k e x m : ℕ) :=
  side (mainCore k e x) (resolution e x) x (bin (resolution e x) m)
def G (e x m : ℕ) := beta e x (N x m)

def live (k e : ℕ) (o : Bool) (x m : ℕ) : Prop :=
  m ∈ Icc 1 (2*x) ∧ mainCore k e x m ≠ 0 ∧
    (if o then N x m ≤ (x:ℝ)^(1/2:ℝ) else (x:ℝ)^(1/2:ℝ) < N x m)

theorem m_length {o : Bool} (hx : 1 < x) (h : live k e o x m) :
    (x:ℝ)^(0.45:ℝ) < M x m ∧ (x:ℝ)^(I k + 0.00002) < N x m ∧ M x m*N x m = x := by
  obtain ⟨hm,hf,_⟩ := h
  have hp : 0 < m := (mem_Icc.mp hm).1
  unfold mainCore at hf
  split at hf
  next ht =>
    have hp' : (0:ℝ) < m := by exact_mod_cast hp
    exact ⟨ht,PreTag.quotient_length hx hp hf,mul_div_cancel₀ _ hp'.ne'⟩
  exact (hf rfl).elim

theorem i_lower (hk : k < 18) : 0.3 ≤ I k := by
  have h := RoughLabel.index_valid hk
  unfold RoughLabel.I
  linarith only [h.1,h.2.2.2.2.2.1]

theorem main_bound (hk : k < 18) :
    ∀ᶠ x : ℕ in atTop, ∀ d, 0 < d →
      |mainCore k e x d| ≤ PreX.divisorWeight 3 (Real.log x) d := by
  obtain ⟨C,hC,h⟩ := PreTag.core_bound hk
  filter_upwards [eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop (max 1 C))]
    with x hx hL
  intro d hd
  change max 1 C ≤ Real.log x at hL
  have hl := (le_max_left _ _).trans hL
  have ht := PreX.tau_one hd
  unfold mainCore
  split
  · rw [PreX.divisorWeight,mul_comm]
    refine (h x hx _ d hd).trans (mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity))
    · exact ((le_max_right _ _).trans hL).trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hl (show 1 ≤ 3 by decide))
    exact pow_le_pow_right₀ ht (by decide)
  rw [abs_zero,PreX.divisorWeight]
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (zero_le_one.trans hl) _)

theorem uniform (hk : k < 18) (e : ℕ) (o : Bool) :
    Uniform (live k e o) M N (F k e) (G e) (1/2) 4 1 3 1 := by
  have hd : ∀ᶠ x : ℕ in atTop, ∀ m, live k e o x m →
    valid x (M x m) (N x m) (1/2) 4 1 3 (F k e x m) (G e x m) := by
    filter_upwards [main_bound (e:=e) hk,eventually_gt_atTop 1,
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12)] with x h hx hl
    intro m hact
    have hr := (resolution_size (x:=x) e hl).1
    obtain ⟨h1,h2,h3⟩ := m_length hx hact
    have hx1 : (1:ℝ) < x := by exact_mod_cast hx
    have hp := (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _).trans h2
    have hs : m ∈ slab (resolution e x) x (bin (resolution e x) m) := mem_filter.mpr ⟨hact.1,rfl⟩
    refine ⟨by rw [h3]; linarith,by rw [h3]; linarith,
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans h1.le,
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [i_lower hk])).trans h2.le,
      slab_support (by omega) hs (Y:=(m:ℝ)) le_rfl
        (by linarith [Nat.cast_nonneg (α:=ℝ) m]) h,
      beta_supported hr hp (le_trans (by norm_num) hl)⟩
  refine ⟨by norm_num,by norm_num,by norm_num,hd,?_⟩
  intro A hA
  obtain ⟨K,hK,hs⟩ := beta_sw e A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,hd,eventually_ge_atTop 1] with x h hdata hx
  intro m hm
  exact h _ ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx : (1:ℝ) ≤ x)
    (by norm_num : (1:ℝ)/8 ≤ 0.3)).trans (hdata m hm).2.2.2.1)

theorem size_short (k e : ℕ) : PreU.BOneSize (live k e true) N
    (1/2 - ExtT.b1I (I k)) := by
  filter_upwards [eventually_gt_atTop 1] with x hx
  intro m hm
  obtain ⟨_,h,_⟩ := m_length hx hm
  refine ⟨(Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx.le : (1:ℝ) ≤ x) ?_).trans h.le,by simpa using hm.2.2⟩
  unfold ExtT.b1I
  linarith

#print axioms m_length
#print axioms i_lower
#print axioms main_bound
#print axioms uniform
#print axioms size_short
end PrimeGap37.PreSmooth
end


/-! Apply 186:132744 with L₀=LN=1 and real extension of the same
compact profile on every active physical label. Obtain the same
τ^J norm through the positive-support estimate used in PreU. -/
open Finset Filter PrimeGap186
open scoped Classical ContDiff
noncomputable section
namespace PrimeGap37.PreSmooth
open PeriodFront.Outer
open PreU
variable {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
  {α : ℕ → ι → ℕ →₀ ℂ} {k e : ℕ} {«ω» δ γ : ℝ}

def column (e : ℕ) (N : ℕ → ι → ℝ) (x : ℕ) (i : ι) := beta e x (N x i)

set_option maxHeartbeats 1300000 in
theorem dense_free (u : UniformEighth active M N α (column e N) (1/2) 4 1 k 1)
    (hs : BOneSize active N (1/2-γ))
    (hω : 0<«ω») (hδ : 0<δ) (hγ : 0<γ) (hγ' : γ<1/2)
    (hgap : 1/4+7*«ω»+2*δ<γ)
    (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ∀ a : ℕ, a.Coprime (∏ p ∈ P, p) →
      (∑ q ∈ denseLevels x (1/2+2*«ω») δ P,
        ‖fullDiscrepancy (finiteConvolution (α x i) (column e N x i)) q a‖) ≤
        K*x/(Real.log x)^A := by
  obtain ⟨X₀,hX⟩ := eventually_atTop.mp ((eventually_ge_atTop (Real.exp 1)).and
    ((validReal u).and ((sizeReal hs (by linarith)).and (regular e))))
  have hX₀ := (hX X₀ le_rfl).1
  let m := scaleReal active M
  let n := scaleReal active N
  let f := coeffReal active α
  have hsize : ∀ x : ℝ, X₀ ≤ x → ∀ i,
      x/4 ≤ m x i*n x i ∧ m x i*n x i ≤ 4*x ∧
      x^γ ≤ n x i ∧ n x i ≤ Real.sqrt x * 1 := by
    intro x hx i
    obtain ⟨hl,hr,_⟩ := (hX x hx).2.1 i
    rw [mul_one,Real.sqrt_eq_rpow]
    simpa only [sub_sub_cancel,m,n] using
      And.intro hl (And.intro hr ((hX x hx).2.2.1 i))
  have hsup : ∀ x : ℝ, X₀ ≤ x → ∀ i b, b ∈ (f x i).support →
      1/2*m x i ≤ (b:ℝ) ∧ (b:ℝ) ≤ 4*m x i := by
    intro x hx i b hb
    have h := (hX x hx).2.1 i |>.2.2.2.2.1 b hb
    exact ⟨h.1,h.2.1⟩
  have hco : ∀ x : ℝ, X₀ ≤ x → ∀ i b,
      ‖f x i b‖ ≤ 1*(b.divisors.card:ℝ)^k*(Real.log x)^k := by
    intro x hx i b
    have hx' := Real.one_le_exp_iff.mpr zero_le_one |>.trans (hX x hx).1
    exact global_bound u.bound hx' ((hX x hx).2.1 i).2.2.2.2.1 b
  have hsmall : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℝ in atTop, 1 ≤ x^η ∧ 1 ≤ x^η := by
    intro η hη
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact ⟨Real.one_le_rpow hx hη.le,Real.one_le_rpow hx hη.le⟩
  have hd : ∀ J : ℕ, ∃ L E : ℝ, 0 ≤ L ∧
      ∀ x : ℝ, X₀ ≤ x → ∀ _i : ι, ∀ j : ℕ, j ≤ J → ∀ t : ℝ,
        ‖iteratedDeriv j (psi e x) t‖ ≤ L * (Real.log x)^E := by
    intro J
    obtain ⟨L,hL,h⟩ := psi_d e J
    exact ⟨L,(((e+4)*J:ℕ):ℝ),hL.le,fun x hx _ => h x (hX x hx).2.2.2.1 (hX x hx).2.2.2.2⟩
  obtain ⟨K,X,hK,_,h⟩ := sourceSmoothFactor_dense_uniform_log_saving «ω» δ γ hω hδ hγ
    hgap hγ'.le m n f (fun x _ => psi e x) (fun _ => 1) (fun _ => 1)
    (1/2) 4 1 X₀ k u.lower (by norm_num) u.upper u.bound hX₀
    (fun _ _ => ⟨zero_lt_one,zero_lt_one⟩) hsmall hsize hsup hco
    (fun _ _ _ => profile_smooth _) (fun x hx _ => profile_support (hX x hx).2.2.2.1)
    hd A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop X)] with x hx
  intro i hi P hp a ha
  have ht := h x hx i P hp a ha
  have ht' : atLabel active x i := by
    rw [atLabel,Nat.floor_natCast]
    exact ⟨rfl,hi⟩
  have he : n x i = N x i := by
    unfold n scaleReal
    rw [ite_eq_left ht',Nat.floor_natCast]
  unfold f at ht
  simp only [coeff_nat hi,mul_one,he] at ht
  exact ht

#print axioms dense_free
end PrimeGap37.PreSmooth
end
