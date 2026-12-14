import Target168PreRowsWideUniform
/-! Full 3X window, original test, colour, discrepancy and all physical
moduli. Pick the short direction from the two positive scales. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDirect
open PeriodFront.Outer
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
open PreThree (sample center)
set_option maxHeartbeats 1200000
variable {j l x R b c n m k e t : ℕ} {T : Test} {f g : ℕ → ℝ}
open PreThree (ShortTag liveLabel shortN fibreWeight signedCube clipped clip_mem clip_conv)
open ExtU
variable {u v w : ℕ} {D : Finset ShortTag} {N : ℝ}

theorem wide_orientation (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (e k κ : ℕ) (o : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ w, Wide.Active T e k o x w →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        w.value q r|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨u,v⟩ := wide_oriented hl e k o
  obtain ⟨D,hD,h⟩ := PreS.high_separated hDK u κ
  obtain ⟨B,hB,hb⟩ := through_b1 hl v (wide_b1 T e k o) κ
  refine ⟨B+D,by positivity,?_⟩
  filter_upwards [h,hb,eventually_gt_atTop 1] with x hd hlow hx
  intro col r ha w hw
  have hn := Wide.short_lo hw
  have hN := hw.small_hi
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hp := (Real.rpow_pos_of_pos hx0 _).trans_le hn
  have hγ := (Real.le_logb_iff_rpow_le hx1 hp).mpr hn
  have hγ' := (Real.logb_le_iff_le_rpow hx1 hp).mpr hN
  have hc := Wide.eq_conv hw
  have h1 := hlow i col r ha w hw _ _ hc
  have h2 := hd T i j l hl col r ha w hw (Real.logb x (Wide.small o x w))
    (Real.rpow_logb hx0 hx1.ne' hp).symm
    (by rw [←height_row]; linarith only [hγ]) (by linarith only [hγ']) _ _ hc
  rw [add_mul,add_div]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  unfold PreU.b1Moduli PreX.aboveB1
  simp only [←not_le]
  exact (sum_filter_add_sum_filter_not _ _ _).symm


theorem wide_payment (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (e k κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ s : Wide, 4 ≤ s.R → (s.R:ℝ) ≤ Real.log x^e →
      (x:ℝ)^(0.05:ℝ) ≤ center s.R s.t → s.M*s.N = x →
      (x:ℝ)^(height T - 0.000001) ≤ s.M → (x:ℝ)^(height T - 0.000001) ≤ s.N →
      bounded x (k+1) s.f → bounded x k s.g →
      (∀ d, 0 < d → s.f d ≠ 0 → s.M ≤ 64*d ∧ (d:ℝ) ≤ 64*s.M) →
      (∀ d, 0 < d → s.right d ≠ 0 → s.N ≤ 64*d ∧ (d:ℝ) ≤ 64*s.N) →
      (∀ d, 0 < d → s.f d ≠ 0 → ∀ n, 0 < n → s.right n ≠ 0 → d*n ≤ 3*x) →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        s.value q r|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨D,hD,hf⟩ := wide_orientation hDK hl i e k κ false
  obtain ⟨C,_,hg⟩ := wide_orientation hDK hl i e k κ true
  refine ⟨max D C,lt_max_of_lt_left hD,?_⟩
  filter_upwards [hf,hg,eventually_gt_atTop 1] with x hd hc hx
  intro col r ha s hR he ht hp hM hN hf hg hu hv hw
  have hlog := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)
  have hh : s.M ≤ (x:ℝ)^(1/2:ℝ) ∨ s.N ≤ (x:ℝ)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    by_contra! h
    have h' := (mul_le_mul_of_nonneg_right h.1.le (Real.sqrt_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left h.2 ((Real.sqrt_nonneg _).trans_lt h.1))
    rw [←sq,Real.sq_sqrt (Nat.cast_nonneg _),hp] at h'
    exact (lt_irrefl _ h')
  rcases hh with h|h
  · exact (hd col r ha s ⟨hR,he,ht,hp,hM,hN,hf,hg,hu,hv,hw,h⟩).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left D C) (Nat.cast_nonneg _)) (by positivity))
  exact (hc col r ha s ⟨hR,he,ht,hp,hM,hN,hf,hg,hu,hv,hw,h⟩).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right D C) (Nat.cast_nonneg _)) (by positivity))

#print axioms wide_orientation
#print axioms wide_payment

def goodPair (T : Test) (x R u v : ℕ) : Prop :=
  (x:ℝ)^(height T-0.00000002) ≤ center R u * center R v ∧
  center R u * center R v ≤ (x:ℝ)^(1-height T-0.00000002)

theorem pair_eq (hR : 1 ≤ R) (u v w : ℕ) (D : Finset ShortTag) (c : ℝ)
    (hd : ∀ z ∈ D, 0 < shortN z) :
    signedCube R u v w D c =
    conv (conv (fibreWeight D c) (sample R w)) (conv (sample R u) (sample R v)) := by
  rw [PreThree.signedCube_conv hR u v w D c hd,
    conv_assoc (fibreWeight D c) (sample R u) (sample R v),
    conv_assoc (fibreWeight D c) _ (sample R w),
    conv_comm (conv (sample R u) (sample R v)) (sample R w),←conv_assoc]

theorem conv_hit (h : conv f g n ≠ 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ f a ≠ 0 ∧ g b ≠ 0 ∧ n = a*b := by
  unfold conv at h
  obtain ⟨a,ha,h⟩ := exists_ne_zero_of_sum_ne_zero h
  have hp := Nat.pos_of_mem_divisors ha
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp ha
  obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp h
  exact ⟨a,n/a,hp,Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp,hf,hg,
    (Nat.mul_div_cancel' hd).symm⟩

theorem fibre_hit {c : ℝ} (h : fibreWeight D c n ≠ 0) :
    ∃ z ∈ D, shortN z = n := by
  unfold fibreWeight at h
  obtain ⟨z,hz,_⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨z,mem_filter.mp hz⟩

theorem pair_range (hR : 1 ≤ R) (hn : conv (sample R u) (sample R v) n ≠ 0) :
    center R u * center R v ≤ 64*n ∧ (n:ℝ) ≤ 64*(center R u * center R v) := by
  obtain ⟨a,b,_,_,ha,hb,rfl⟩ := conv_hit hn
  obtain ⟨ha₁,ha₂⟩ := PreThree.sample_size hR ha
  obtain ⟨hb₁,hb₂⟩ := PreThree.sample_size hR hb
  have hp : 0 < center R v := pow_pos (zero_lt_one.trans (PreThree.theta_range hR).1) _
  have hq : 0 < center R u := pow_pos (zero_lt_one.trans (PreThree.theta_range hR).1) _
  rw [Nat.cast_mul]
  constructor
  · linarith [mul_le_mul ha₁ hb₁ hp.le (by positivity),mul_nonneg (Nat.cast_nonneg (α:=ℝ) a)
      (Nat.cast_nonneg (α:=ℝ) b)]
  linarith [mul_le_mul ha₂ hb₂ (Nat.cast_nonneg _) (by positivity),mul_pos hq hp]

theorem other_range {c : ℝ} (hR : 1 ≤ R)
    (hd : ∀ z ∈ D, 0 < shortN z ∧ liveLabel x R u v w (shortN z))
    (hn : conv (fibreWeight D c) (sample R w) n ≠ 0) :
    (x:ℝ)/(center R u * center R v) ≤ 64*n ∧
    (n:ℝ) ≤ 64*((x:ℝ)/(center R u * center R v)) := by
  obtain ⟨a,b,_,_,ha,hb,rfl⟩ := conv_hit hn
  obtain ⟨z,hz,rfl⟩ := fibre_hit ha
  obtain ⟨h₁,h₂,_⟩ := PreThree.true_scales hR (hd z hz).2
  obtain ⟨hb₁,hb₂⟩ := PreThree.sample_size hR hb
  have hp : 0 < center R v := pow_pos (zero_lt_one.trans (PreThree.theta_range hR).1) _
  have hq : 0 < center R u := pow_pos (zero_lt_one.trans (PreThree.theta_range hR).1) _
  have h0 : 0 ≤ (shortN z:ℝ)*(center R u*center R v) := by positivity
  rw [Nat.cast_mul,div_le_iff₀ (mul_pos hq hp),←mul_div_assoc,le_div_iff₀ (mul_pos hq hp)]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hb₁ h0,
      mul_nonneg h0 (Nat.cast_nonneg (α:=ℝ) b)]
  linarith [mul_le_mul_of_nonneg_left hb₂ h0,Nat.cast_nonneg (α:=ℝ) x]

theorem axis_mem {d i : ℕ} (hR : 1 ≤ R) (h : sample R i d ≠ 0) :
    d ∈ PreThree.axisSet R i :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨PreThree.sample_pos hR h,Nat.le_floor (PreThree.present hR h).2.le⟩,h⟩

theorem pair_product {c : ℝ} (hR : 32 ≤ R)
    (hd : ∀ z ∈ D, 0 < shortN z ∧ liveLabel x R u v w (shortN z))
    (hm : conv (fibreWeight D c) (sample R w) m ≠ 0)
    (hn : conv (sample R u) (sample R v) n ≠ 0) : m*n ≤ 3*x := by
  obtain ⟨a,b,_,_,ha,hb,rfl⟩ := conv_hit hm
  obtain ⟨z,hz,rfl⟩ := fibre_hit ha
  obtain ⟨i,j,_,_,hi,hj,rfl⟩ := conv_hit hn
  have h : 1 ≤ R := by omega
  have hs := PreThree.slab_support hR (hd z hz).1 (hd z hz).2
    (axis_mem h hi) (axis_mem h hj) (axis_mem h hb)
  rw [mul_assoc,mul_comm b]
  exact (mem_Icc.mp hs).2

#print axioms pair_eq
#print axioms conv_hit
#print axioms fibre_hit
#print axioms pair_range
#print axioms other_range
#print axioms axis_mem
#print axioms pair_product

theorem pair_payment (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (e κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ (R u v w : ℕ) (D : Finset ShortTag) (c : ℝ),
      32 ≤ R → (R:ℝ) ≤ Real.log x^e → |c| ≤ Real.log x →
      (∀ z ∈ D, ∀ p ∈ z.1, p.Prime) →
      (∀ z ∈ D, 0 < shortN z ∧ liveLabel x R u v w (shortN z)) →
      (x:ℝ)^(0.125:ℝ) ≤ center R v → goodPair T x R u v →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (signedCube R u v w D c) q r|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨C,hC,h⟩ := wide_payment hDK hl i e 3 κ
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)]
      with x hs hx hlog
  intro col r ha R u v w D c hR he hc hp hd hv hy
  change 1 ≤ Real.log x at hlog
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hr : 1 ≤ R := by omega
  let Y := center R u * center R v
  have hY := (Real.rpow_pos_of_pos hx0 _).trans_le hy.1
  have hm : (x:ℝ)^(height T-0.000001) ≤ (x:ℝ)/Y := by
    refine (le_div_iff₀ hY).mpr ((mul_le_mul_of_nonneg_left hy.2 (by positivity)).trans ?_)
    rw [←Real.rpow_add hx0]
    exact (Real.rpow_le_rpow_of_exponent_le hx1.le
      (show height T-0.000001+(1-height T-0.00000002) ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have hn : (x:ℝ)^(height T-0.000001) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le
      (show height T-0.000001 ≤ height T-0.00000002 by linarith)).trans hy.1
  have hf : bounded x 3 (fibreWeight D c) := by
    intro d hz
    refine (PreThree.fibre_bound D c hz hp).trans ?_
    rw [mul_comm |c|]
    have hL : Real.log x ≤ Real.log x^3 := by simpa only [pow_one] using pow_le_pow_right₀ hlog (show 1 ≤ 3 by omega)
    exact mul_le_mul_of_nonneg_left (hc.trans hL) (by unfold tau; positivity)
  have hg : bounded x 3 (sample R u) := by
    intro d hz
    have hb := PreThree.bump_bound hr ((d:ℝ)/center R u)
    rw [abs_of_nonneg (show 0 ≤ sample R u d from hb.1)]
    exact hb.2.trans (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (PreX.tau_one hz)) (one_le_pow₀ hlog))
  let s : Wide := ⟨R,v,conv (fibreWeight D c) (sample R w),sample R u,(x:ℝ)/Y,Y⟩
  rw [pair_eq hr u v w D c (fun z hz => (hd z hz).1)]
  exact hs col r ha s (by change 4 ≤ R; omega) he
    ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (0.05:ℝ) ≤ 0.125)).trans hv)
    (div_mul_cancel₀ _ hY.ne') hm hn (bounded.axis hlog hr hf w) hg
    (fun _ _ h => other_range (c:=c) hr hd h) (fun _ _ h => pair_range (u:=u) (v:=v) hr h)
    (fun _ _ h _ _ h' => pair_product (c:=c) hR hd h h')

theorem any_pair (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (e κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ (R u v w : ℕ) (D : Finset ShortTag) (c : ℝ),
      32 ≤ R → (R:ℝ) ≤ Real.log x^e → |c| ≤ Real.log x →
      (∀ z ∈ D, ∀ p ∈ z.1, p.Prime) →
      (∀ z ∈ D, 0 < shortN z ∧ liveLabel x R u v w (shortN z)) →
      (x:ℝ)^(0.125:ℝ) ≤ center R u → (x:ℝ)^(0.125:ℝ) ≤ center R v →
      (x:ℝ)^(0.125:ℝ) ≤ center R w →
      (goodPair T x R u v ∨ goodPair T x R u w ∨ goodPair T x R v w) →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (signedCube R u v w D c) q r|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨C,hC,h⟩ := pair_payment hDK hl i e κ
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hs
  intro col r ha R u v w D c hR he hc hp hd _ hv hw hy
  have hr : 1 ≤ R := by omega
  have h₀ : ∀ z ∈ D, 0 < shortN z := fun z hz => (hd z hz).1
  rcases hy with h|h|h
  · exact hs col r ha R u v w D c hR he hc hp hd hv h
  · have heq : signedCube R u v w D c = signedCube R u w v D c := by
      rw [PreThree.signedCube_conv hr u v w D c h₀,PreThree.signedCube_conv hr u w v D c h₀,
        conv_assoc _ (sample R v) (sample R w),conv_comm (sample R v) (sample R w),
        ←conv_assoc _ (sample R w) (sample R v)]
    rw [heq]
    refine hs col r ha R u w v D c hR he hc hp ?_ hw h
    intro z hz
    obtain ⟨hz',a,b,d,ha',hb',hd',hm,hn⟩ := hd z hz
    exact ⟨hz',a,d,b,ha',hd',hb',by rw [mul_right_comm a d b]; exact hm,
      by rw [mul_right_comm a d b]; exact hn⟩
  have heq : signedCube R u v w D c = signedCube R v w u D c := by
    rw [PreThree.signedCube_conv hr u v w D c h₀,pair_eq hr v w u D c h₀,
      conv_assoc _ (sample R v) (sample R w)]
  rw [heq]
  refine hs col r ha R v w u D c hR he hc hp ?_ hw h
  intro z hz
  obtain ⟨hz',a,b,d,ha',hb',hd',hm,hn⟩ := hd z hz
  exact ⟨hz',b,d,a,hb',hd',ha',by rw [mul_comm (b*d),←mul_assoc a]; exact hm,
    by rw [mul_comm (b*d),←mul_assoc a]; exact hn⟩

#print axioms pair_payment
#print axioms any_pair
end PrimeGap37.PreDirect
end
