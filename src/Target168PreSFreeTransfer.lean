import Target168PreSRegular
import Target168PreUXRepeated
import Target168PreUXMarkPay
import Target168PreUXMarkTerminal



/-! Apply 186:132744 with L₀=LN=1 and real extension of the same
compact profile on every active physical label. Obtain the same
τ^J norm through the positive-support estimate used in PreU. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreSmooth
open PeriodFront.Outer
open PreU
variable {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
  {α : ℕ → ι → ℕ →₀ ℂ} {k e : ℕ} {«ω» δ γ : ℝ}

set_option maxHeartbeats 900000 in
theorem weighted_free (u : UniformEighth active M N α (column e N) (1/2) 4 1 k 1)
    (hs : BOneSize active N (1/2-γ))
    (hω : 0<«ω») (hδ : 0<δ) (hγ : 0<γ) (hγ' : γ<1/2)
    (hgap : 1/4+7*«ω»+2*δ<γ)
    (J : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → ∀ a : ℕ, a.Coprime (∏ p ∈ P, p) →
      ∀ S : Finset ℕ, S ⊆ denseLevels x (1/2+2*«ω») δ P →
      (∑ q ∈ S, (q.divisors.card:ℝ)^J *
        ‖fullDiscrepancy (finiteConvolution (α x i) (column e N x i)) q a‖) ≤
        K*x/(Real.log x)^A := by
  have hC : 1 ≤ (4:ℝ)^3 := one_le_pow₀ u.upper
  obtain ⟨E,G,hG,growth⟩ := weighted_fullDiscrepancy_positiveSupport_log_growth
    (1/2+2*«ω») (by positivity) (by linarith) (2*k+1) (2*J) ((2*k:ℕ):ℝ) ((4:ℝ)^3) hC
  obtain ⟨D,hD,hbv⟩ := dense_free u hs hω hδ hγ hγ' hgap (2*A+E) (by positivity)
  refine ⟨D + (G*(1:ℝ)^2+1),by positivity,?_⟩
  filter_upwards [hbv,u.data,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Real.exp 1))]
      with x hv hdata hx
  intro i hi P hp a ha S hS
  have hx1 : (1:ℝ) < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx
  have hx0 := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  let f := finiteConvolution (α x i) (column e N x i)
  have hsmall : (∑ q ∈ S, ‖fullDiscrepancy f q a‖) ≤ D*x/(Real.log x)^(2*A+E) :=
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => norm_nonneg _)).trans (hv i hi P hp a ha)
  have hd := masked_growth_data hx1.le u.lower u.upper u.bound (hdata i hi) 1
  have he : f.filter (fun t => t.Coprime 1) = f := by ext; simp
  rw [he] at hd
  have sub : S ⊆ Icc 1 ⌊(x:ℝ)^(1/2+2*«ω»)⌋₊ := fun _ h => (mem_filter.mp (hS h)).1
  have hg := growth x hx ((1:ℝ)^2) (sq_nonneg (1:ℝ)) S sub (fun _ => a)
    (fun q h => ha.of_dvd_right (mem_filter.mp (hS h)).2.1) f hd.1 hd.2
  have hlarge : (∑ q ∈ S, (q.divisors.card:ℝ)^(2*J) * ‖fullDiscrepancy f q a‖) ≤
      (G*(1:ℝ)^2+1) * x * (Real.log x)^E :=
    hg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx0.le) (by positivity))
  exact sum_divisor_weighted_log_saving_of_two_bounds S J
    (fun q => ‖fullDiscrepancy f q a‖) (fun _ _ => norm_nonneg _)
    x (Real.log x) A D (G*(1:ℝ)^2+1) E hx0.le hl hD (by positivity) hsmall hlarge


#print axioms weighted_free
end PrimeGap37.PreSmooth
namespace PrimeGap37.PreSmooth
open PeriodFront.Outer
open PreU
variable {k : ℕ}
open Helmert GateAuditFrozen RoughChoice ExtT ExtY
open RoughSchedule (read)
open UnifiedError (discrepancy)

def levels (k : ℕ) := (Icc 499986 (RoughSchedule.grid[k]!).1).image RoughSchedule.read

theorem level_spec {y : ℝ} (hy : y ∈ levels k) :
    0.499986 ≤ y ∧ MicroGap (read (RoughSchedule.grid[k]!).1) y := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨h1,h2⟩ := mem_Icc.mp hz
  have hh : (499986:ℝ) ≤ z := by exact_mod_cast h1
  refine ⟨by unfold RoughSchedule.read; linarith,⟨(RoughSchedule.grid[k]!).1-z,?_⟩⟩
  rw [Nat.cast_sub h2]
  unfold RoughSchedule.read micro
  ring

variable {j l x : ℕ} {i : Box.Owner}

set_option maxHeartbeats 3000000 in
theorem split_all {r : ℕ} (hx : 1 < x) (hl : Legal (.single k) j l)
    (hf : ∀ q ∈ PreX.moduli i j l x, PreFRO.LiveFacts (.single k) i j l x (Mass.W H x) r q)
    (g : ℕ → ℝ) :
    (∑ q ∈ PreX.moduli i j l x, g q) = (∑ q ∈ lowModuli i j l x, g q) +
      ∑ y ∈ levels k, ∑ q ∈ middleModuli i j l x y, g q := by
  let h := fun q => bareFloor x q < 0.499986
  let S := (PreX.moduli i j l x).filter fun q => ¬ h q
  have hm : ∀ q ∈ S, bareFloor x q ∈ levels k := by
    intro q hq
    have he := (PreDiv.at_live hx hl (hf q (mem_filter.mp hq).1)
      (l:=bareFloor x q) rfl).1
    have hh : bareFloor x q ≤ read (RoughSchedule.grid[k]!).1 := sub_nonneg.mp he.nonneg
    have hlo : 0.499986 ≤ bareFloor x q := le_of_not_gt (mem_filter.mp hq).2
    let z := ⌊1000000 * GateAuditOrdinary.physical x (q / Mass.W H x)⌋₊
    change 0.499986 ≤ (z:ℝ)/1000000 at hlo
    change (z:ℝ)/1000000 ≤ (↑(RoughSchedule.grid[k]!).1:ℝ)/1000000 at hh
    refine mem_image.mpr ⟨z,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
    · exact_mod_cast (show (499986:ℝ) ≤ z by linarith)
    exact_mod_cast (show (z:ℝ) ≤ (RoughSchedule.grid[k]!).1 by linarith)
  rw [←sum_filter_add_sum_filter_not (PreX.moduli i j l x) h g]
  change (∑ q ∈ lowModuli i j l x, g q) + (∑ q ∈ S, g q) = _
  rw [←sum_fiberwise_of_maps_to hm]
  apply congrArg (fun z : ℝ => (∑ q ∈ lowModuli i j l x, g q) + z)
  refine sum_congr rfl fun y hy => ?_
  have hh := (level_spec hy).1
  have he : S.filter (fun q => bareFloor x q = y) = middleModuli i j l x y := by
    ext q
    simp only [S,h,middleModuli,mem_filter]
    exact ⟨fun v => ⟨v.1.1,v.2⟩,fun v => ⟨⟨v.1,not_lt.mpr (hh.trans v.2.ge)⟩,v.2⟩⟩
  rw [he]

theorem short_level (hl : Legal (.single k) j l) {y : ℝ} (hy : y ∈ levels k) (e κ : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      ∀ i : Box.Owner, ∀ col : Colour x (Mass.W H x) i, ∀ r, Projects (root x) col r →
      ∀ m, live k e true x m → ∀ (window : Finset ℕ) (g : ℕ → ℝ),
        (∀ n, finiteConvolution (F k e x m) (G e x m) n =
          if n ∈ window then (g n : ℂ) else 0) →
        (∑ q ∈ middleModuli i j l x y, PreX.weight q * |discrepancy window g q r|) ≤
          D*x/(Real.log x)^(39+κ) := by
  have hk : k < 18 := hl.2.2.2.1
  obtain ⟨hlo,hg⟩ := level_spec hy
  obtain ⟨ho,hd,hg0,hg1,hgap,_⟩ := PreTag.free_parameters hk hlo hg
  have hu : UniformEighth (live k e true) M N (F k e) (column e N) (1/2) 4 1 3 1 :=
    PreTag.weaken (uniform hk e true)
  obtain ⟨D,hD,hb⟩ := weighted_free hu (size_short k e) ho hd hg0 hg1
    (by linarith only [hgap]) 7 ((39+κ:ℕ):ℝ) (by positivity)
  refine ⟨D,hD,?_⟩
  filter_upwards [hb,middle_moduli_eventually] with x h hv
  intro i col r ha b hact window g hconv
  obtain ⟨hp,hu',hsub⟩ := hv _ i j l hl col r ha
  rw [(actualRow_spec hl).2] at hsub
  have hS := hsub _ hlo hg (RoughLabel.index_valid hk).1
  have he : b1Theta y = 1/2+2*b1Omega y := by unfold b1Omega; ring
  rw [he] at hS
  have h1 := h b hact _ hp _ hu' _ hS
  rw [Real.rpow_natCast] at h1
  change (∑ q ∈ _, (q.divisors.card:ℝ)^7 * ‖fullDiscrepancy
    (finiteConvolution (F k e x b) (G e x b)) q r‖) ≤ _ at h1
  simp only [discrepancy_window hconv,PreX.weight] at h1 ⊢
  exact h1

theorem short_all (hl : Legal (.single k) j l) (e κ : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      ∀ i : Box.Owner, ∀ col : Colour x (Mass.W H x) i, ∀ r, Projects (root x) col r →
      ∀ m, live k e true x m → ∀ (window : Finset ℕ) (g : ℕ → ℝ),
        (∀ n, finiteConvolution (F k e x m) (G e x m) n =
          if n ∈ window then (g n : ℂ) else 0) →
        (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy window g q r|) ≤
          D*x/(Real.log x)^(39+κ) := by
  have hk : k < 18 := hl.2.2.2.1
  choose! D hD hb using fun y (hy : y ∈ levels k) => short_level hl hy e κ
  obtain ⟨K,hK,hlo⟩ := low_separated (Or.inl (PreTag.weaken (uniform hk e true))) κ
  refine ⟨K + ∑ y ∈ levels k, D y,
    add_pos_of_pos_of_nonneg hK (sum_nonneg fun y hy => (hD y hy).le),?_⟩
  filter_upwards [hlo,(eventually_all_finset (levels k)).mpr hb,
    PreFRO.live_facts_eventually,eventually_gt_atTop 1] with x hx hm hf h1
  intro i col r ha b hact window g hconv
  rw [split_all h1 hl (hf _ i j l hl col r ha).2,add_mul,add_div,sum_mul,sum_div]
  exact add_le_add (hx _ i j l hl col r ha b hact window g hconv)
    (sum_le_sum fun y hy => hm y hy i col r ha b hact window g hconv)

theorem long_all (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal (.single k) j l) (e κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ i : Box.Owner, ∀ col : Colour x (Mass.W H x) i, ∀ r, Projects (root x) col r →
      ∀ m, live k e false x m → ∀ (window : Finset ℕ) (g : ℕ → ℝ),
        (∀ n, finiteConvolution (F k e x m) (G e x m) n =
          if n ∈ window then (g n : ℂ) else 0) →
        (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy window g q r|) ≤
          C*x/(Real.log x)^(39+κ) := by
  have hk : k < 18 := hl.2.2.2.1
  have ha := (ExtQ.a_bounds hk).2
  have hs : BOneSize (live k e false) M
      (b1Sigma0 (read (actualRow (.single k)).2.1)) := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    intro m hm
    obtain ⟨h1,_,h2⟩ := m_length hx hm
    have hx1 : (1:ℝ) < x := by exact_mod_cast hx
    have hlt : (x:ℝ)^(1/2:ℝ) < N x m := by simpa using hm.2.2
    have hp := (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _).trans hlt
    have hsl := PreUX.size_slack (.single k)
    rw [PreTag.height_single] at hsl
    refine ⟨(Real.rpow_le_rpow_of_exponent_le hx1.le
      (hsl.trans (by linarith))).trans h1.le,?_⟩
    rw [←Real.sqrt_eq_rpow] at hlt ⊢
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [h2]
    exact (Real.mul_self_sqrt (Nat.cast_nonneg x)).ge.trans
      (mul_le_mul_of_nonneg_left hlt.le (Real.sqrt_nonneg _))
  have u := uniform hk e false
  obtain ⟨D,hD,h⟩ := PreS.high_separated hDK (Or.inr u) κ
  obtain ⟨B,hB,hb⟩ := through_b1 hl (Or.inr (PreTag.weaken u)) hs κ
  refine ⟨B+D,by positivity,?_⟩
  filter_upwards [h,hb,hs,eventually_gt_atTop 1] with x hd hlow hr hx
  intro i col r hproj m hm win g hconv
  obtain ⟨h1,_,_⟩ := m_length hx hm
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hp := (Real.rpow_pos_of_pos hx0 _).trans h1
  have hγ := (Real.lt_logb_iff_rpow_lt hx1 hp).mpr h1
  have hγ' := (Real.logb_le_iff_le_rpow hx1 hp).mpr (hr m hm).2
  have hc (n : ℕ) : finiteConvolution (G e x m) (F k e x m) n =
      if n ∈ win then (g n:ℂ) else 0 := by rw [convolve_comm]; exact hconv n
  have hL := hlow i col r hproj m hm _ _ hc
  have hH := hd _ i j l hl col r hproj m hm (Real.logb x (M x m))
    (Real.rpow_logb hx0 hx1.ne' hp).symm
    (by rw [←PreUX.height_row,PreTag.height_single]; linarith only [hγ,ha])
    (by linarith only [hγ']) _ _ hc
  rw [add_mul,add_div]
  refine le_trans (le_of_eq ?_) (add_le_add hL hH)
  unfold PreU.b1Moduli PreX.aboveB1
  simp only [←not_le]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

#print axioms long_all
#print axioms level_spec
#print axioms split_all
#print axioms short_level
#print axioms short_all
end PrimeGap37.PreSmooth
end

/-! Remove the nonsquarefree correction BEFORE the Möbius quotient is
opened. The repeated prime lies in the original rough support. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreTag
open Helmert GateAuditFrozen RoughChoice PreUX ExtY UnifiedError
open RoughInner (wt)
variable {x R k j l m : ℕ}

theorem frozen_rough (hk : k < 18) (hx : 1 < x) (hm : 0 < m)
    (h : frozenMark k x R m ≠ 0) : allRough x m := by
  rw [frozenMark,markPanel,←sum_filter] at h
  obtain ⟨p,hp,hf⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1,hd⟩ := mem_filter.mp hp
  obtain ⟨_,hpr,hl,_⟩ := mem_filter.mp h1
  unfold conv at hf
  obtain ⟨d,hd',hprod⟩ := exists_ne_zero_of_sum_ne_zero hf
  have h2 := (slot_support hx (left_ne_zero_of_mul hprod)).2.1
  have h3 : ExtQ.rough k x (m/p/d) := by
    by_contra hn
    exact (right_ne_zero_of_mul hprod) (ite_eq_right hn)
  have hu := Nat.div_dvd_of_dvd hd
  have hv := Nat.pos_of_dvd_of_pos hu hm
  have h4 := (Nat.mem_divisors.mp hd').1
  intro q hq
  obtain ⟨hprim,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
  apply (RoughLabel.lambda_large hk).trans_le
  rw [← Nat.mul_div_cancel' hd] at hdiv
  rcases hprim.dvd_mul.mp hdiv with hq|hq
  · rwa [((Nat.prime_dvd_prime_iff_eq hprim hpr).mp hq)]
  rw [← Nat.mul_div_cancel' h4] at hq
  rcases hprim.dvd_mul.mp hq with hq|hq
  · exact h2 q (Nat.mem_primeFactors.mpr ⟨hprim,hq,(Nat.pos_of_dvd_of_pos h4 hv).ne'⟩)
  exact h3 q (Nat.mem_primeFactors.mpr ⟨hprim,hq,
    (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h4) hv).ne'⟩)

theorem frozen_bound (hk : k < 18) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, 1 < x → ∀ R m, 0 < m →
      |frozenMark k x R m| ≤ PreUX.tau m ^ 2 * C := by
  obtain ⟨C,hC,h⟩ := slot_cap hk
  refine ⟨C,hC,fun x hx R m hm => ?_⟩
  let V := (marks k x).filter fun p => p ∣ m
  have hv : (V.card:ℝ) ≤ PreUX.tau m := Nat.cast_le.mpr (card_le_card
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hm.ne'⟩)
  rw [frozenMark,markPanel,←sum_filter,sq,mul_assoc]
  refine (bound_by_card _ _ ?_).trans (mul_le_mul_of_nonneg_right hv
    (mul_nonneg (Nat.cast_nonneg _) hC.le))
  intro p hp
  have h1 := (mem_filter.mp hp).1
  have h2 := (mem_filter.mp hp).2
  refine (bound_by_card _ _ ?_).trans
    (mul_le_mul_of_nonneg_right (tau_mono hm (Nat.div_dvd_of_dvd h2)) hC.le)
  intro d hd
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (by unfold ExtQ.phi; split <;> norm_num)).trans (h _ hx _ (prime_weights hx hk h1 R).2 d)

def repeatMark (k x R m : ℕ) := if Squarefree m then 0 else frozenMark k x R m

theorem repeated_mark_paid (hl : Legal (.single k) j l) (i : Box.Owner) (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ (col : Colour x (Mass.W H x) i) (r : ℕ),
    Projects (root x) col r → ∀ R,
    (∑ q ∈ PreX.moduli i j l x, PreX.weight q *
      absoluteError (interval i x) (repeatMark k x R) q r) ≤ (x:ℝ)/(Real.log x)^A := by
  have hk : k < 18 := hl.2.2.2.1
  obtain ⟨C,hC,h⟩ := frozen_bound hk
  filter_upwards [rough_repeated_paid _ i j l hl A 2 C hC,eventually_ge_atTop 168] with x hp hx
  intro col r ha R
  have hu : interval i x ⊆ Icc 1 (3*x) := PreX.in_outer hx
  refine hp col r ha _ _ hu ?_ ?_
  · intro n hn
    rw [repeatMark]
    split
    · rw [abs_zero]
      exact mul_nonneg (sq_nonneg _) hC.le
    exact h x (by omega) R n (mem_Icc.mp (hu hn)).1
  intro n hn hne
  rw [repeatMark] at hne
  split at hne
  · exact (hne rfl).elim
  exact ⟨frozen_rough hk (by omega) (mem_Icc.mp (hu hn)).1 hne,by assumption⟩

#print axioms frozen_rough
#print axioms frozen_bound
#print axioms repeated_mark_paid
end PrimeGap37.PreTag
end


/-! Free divisor below .45. Use the original integer rounding result
and the divisor-square growth bound. The exponent .45+.539<1. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreSmooth
open Helmert GateAuditFrozen RoughChoice UnifiedError PreX
set_option maxHeartbeats 1400000

def leftCore (k e x d : ℕ) :=
  if (x:ℝ)^(0.45:ℝ) < d then 0 else PreTag.core k x (PreUX.resolution e x) d

def smallColumn (k e x : ℕ) := PreUX.conv (leftCore k e x) (fun _ => 1)

theorem small_formula (k e : ℕ) {x n : ℕ} (hn : 0 < n) :
    smallColumn k e x n = ∑ d ∈ Icc 1 ⌊(x:ℝ)^(0.45:ℝ)⌋₊, leftCore k e x d * mark d n := by
  let U := Icc 1 ⌊(x:ℝ)^(0.45:ℝ)⌋₊
  rw [smallColumn,PreUX.conv]
  simp only [mul_one]
  have hU : ∀ d ∈ n.divisors, d ∉ U → leftCore k e x d = 0 := by
    intro d h hd
    have h' : (x:ℝ)^(0.45:ℝ) < d :=
      lt_of_not_ge fun ht => hd (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,Nat.le_floor ht⟩)
    rw [leftCore,ite_eq_left h']
  rw [← sum_subset (inter_subset_left (s₁:=n.divisors) (s₂:=U)) (fun d h h' =>
    hU d h (fun hd => h' (mem_inter.mpr ⟨h,hd⟩)))]
  change _ = ∑ d ∈ U, _
  rw [inter_comm,← filter_mem_eq_inter,sum_filter]
  exact sum_congr rfl fun d _ => by simp [mark,Nat.mem_divisors,hn.ne',mul_ite]

theorem small_sum {k x : ℕ} (e : ℕ) (hx : 1 < x) {C : ℝ} (hc : 0 < C)
    (h : ∀ R n, 0 < n → |PreTag.core k x R n| ≤ C * PreUX.tau n ^ 2) :
    (∑ d ∈ Icc 1 ⌊(x:ℝ)^(0.45:ℝ)⌋₊, |leftCore k e x d|) ≤
      C*(x:ℝ)^(0.45:ℝ)*logCap x^(2^2) := by
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hd := Nat.floor_le (by positivity : 0 ≤ (x:ℝ)^(0.45:ℝ))
  have h1 : ⌊(x:ℝ)^(0.45:ℝ)⌋₊ ≤ x := Nat.cast_le (α:=ℝ) |>.mp
    (hd.trans ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (0.45:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)))
  have hu := weighted_tau x (Icc 1 ⌊(x:ℝ)^(0.45:ℝ)⌋₊) (Icc_subset_Icc_right h1) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ C*(x:ℝ)^(0.45:ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hp : 0 < n := (mem_Icc.mp hn).1
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  have hb := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hd
  rw [leftCore,ite_eq_right (not_lt.mpr hb)]
  refine (h _ _ hp).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hc.le)
      (show 0 ≤ tau n^2/n by unfold tau; positivity)))
  unfold tau PreUX.tau
  field_simp

theorem small_paid {k j l : ℕ} (i : Box.Owner)
    (hl : ExtY.Legal (.single k) j l) (e A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ),
    ExtY.Projects (root x) ω a →
    (∑ q ∈ moduli i j l x, PreX.weight q * |discrepancy (ExtY.interval i x) (smallColumn k e x) q a|) ≤
      (x:ℝ)/(Real.log x)^A := by
  obtain ⟨C,hc,hb⟩ := PreTag.core_bound (k:=k) hl.2.2.2.1
  have hz := power_log (by norm_num : (0.539:ℝ)+0.45 < 1)
    (2*C) (by positivity) (2^7+2^2+A)
  filter_upwards [hz,PreFRO.live_facts_eventually,eventually_gt_atTop 1] with x hp h0 hx
  intro ω a ha
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hL := Real.log_pos hx1
  have hP : 0 < logCap x := by unfold logCap; positivity
  have hu := (h0 _ i j l hl ω a ha).2
  let F := leftCore k e x
  let S := Icc 1 ⌊(x:ℝ)^(0.45:ℝ)⌋₊
  have h1 := small_sum (k:=k) e hx hc (hb x hx)
  have h2 := short_weight x (moduli i j l x) hx1.le
    (fun q h => ⟨(hu q h).positive,(hu q h).level_lt.le⟩) 7
  let D := 2*(C*(x:ℝ)^(0.45:ℝ)*logCap x^(2^2))
  refine le_trans (b:= ∑ q ∈ moduli i j l x, tau q^7*D) ?_ ?_
  · refine sum_le_sum fun q h => mul_le_mul_of_nonneg_left ?_ (by unfold PreX.weight; positivity)
    refine (free_dev (hu q h).positive (hu q h).unit _ _ F S
      (fun d h' => (mem_Icc.mp h').1) (smallColumn k e x) ?_).trans
        (mul_le_mul_of_nonneg_left h1 (by norm_num))
    intro n hn
    exact small_formula k e (lt_of_lt_of_le (by omega : 0 < x + Harmonic.shift i) (mem_Icc.mp hn).1)
  · rw [← sum_mul,le_div_iff₀ (by positivity)]
    have h3 : Real.log x^A ≤ logCap x^A :=
      pow_le_pow_left₀ hL.le (by unfold logCap; linarith) _
    have hd' : 0 ≤ D := by unfold D; positivity
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h2 hd') h3 (by positivity)
      (by positivity)).trans ?_
    rw [Real.rpow_one,Real.rpow_add (by positivity : (0:ℝ)<x),pow_add,pow_add] at hp
    unfold D
    exact le_trans (le_of_eq (by ring)) hp
#print axioms small_formula
#print axioms small_sum
#print axioms small_paid

end PrimeGap37.PreSmooth
end




/-! Exact transfer of the smooth free column to original integer
products. Every live bin has a representative m before the colour
and modulus are chosen. Enlargements are confined to the end bands. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreSmooth
open Helmert GateAuditFrozen RoughChoice PreUX PreU ExtY
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
variable {k e x R m n d t b j l : ℕ} {i : Owner}

def groupSet (k e x : ℕ) :=
  ((Icc 1 (2*x)).filter fun d => mainCore k e x d ≠ 0).image (bin (resolution e x))

def chooseM (k e x b : ℕ) :=
  if h : b ∈ groupSet k e x then (mem_image.mp h).choose else 1

theorem chosen (hb : b ∈ groupSet k e x) :
    chooseM k e x b ∈ Icc 1 (2*x) ∧ mainCore k e x (chooseM k e x b) ≠ 0 ∧
    bin (resolution e x) (chooseM k e x b) = b := by
  rw [chooseM,dite_eq_left hb]
  exact ⟨(mem_filter.mp (mem_image.mp hb).choose_spec.1).1,
    (mem_filter.mp (mem_image.mp hb).choose_spec.1).2,(mem_image.mp hb).choose_spec.2⟩

theorem group_count (k e : ℕ) (hl : 12 ≤ Real.log x) :
    ((groupSet k e x).card:ℝ) ≤ Real.log x^(e+4) := by
  have hs : groupSet k e x ⊆ range (PreUX.cap (resolution e x) x) := by
    intro b hb
    rw [←(chosen hb).2.2]
    exact mem_cap _ (chosen hb).1
  exact (Nat.cast_le.mpr ((card_le_card hs).trans_eq (card_range _))).trans
    (resolution_size e hl).2

theorem plateau (hR : 12 ≤ R) (hx : 1 < x) (hm : 0 < m)
    (he : bin R d = bin R m) (h1 : x ≤ d*t) (h2 : d*t ≤ 2*x) :
    weight R ((t:ℝ) / N x m) = 1 := by
  have ha := bin_rel (show 4 ≤ R by omega) he.symm
  have hl : (x:ℝ) ≤ (d:ℝ)*t := by exact_mod_cast h1
  have hu : (d:ℝ)*t ≤ 2*x := by exact_mod_cast h2
  have hr : (12:ℝ) ≤ R := by exact_mod_cast hR
  have hp : (0:ℝ) < R := by linarith
  have hx' : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h3 : ((R:ℝ)-2)*d ≤ (R:ℝ)*m := by
    have h := ha.1
    field_simp at h
    linarith
  have h4 : (R:ℝ)*m ≤ ((R:ℝ)+2)*d := by
    have h := ha.2
    field_simp at h
    linarith
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg _
  apply profile_plateau
  · unfold N
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right h3 ht,
      mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ R-2 by linarith)]
  unfold N
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h4 ht,
    mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ R+2 by positivity)]

set_option maxHeartbeats 850000 in
theorem near_edge (hR : 12 ≤ R) (hx : 1 < x) (hm : 0 < m)
    (he : bin R d = bin R m) (hw : weight R ((t:ℝ)/N x m) ≠ 0) :
    (x:ℝ)-6/R*x ≤ (d:ℝ)*t ∧ (d:ℝ)*t ≤ 2*x+10/R*x ∧ d*t ≤ 3*x := by
  have ha := bin_rel (show 4 ≤ R by omega) he
  have hr : (12:ℝ) ≤ R := by exact_mod_cast hR
  have hp : (0:ℝ) < R := by linarith
  have hx' : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h3 : ((R:ℝ)-2)*m ≤ (R:ℝ)*d := by
    have h := ha.1
    field_simp at h
    linarith
  have h4 : (R:ℝ)*d ≤ ((R:ℝ)+2)*m := by
    have h := ha.2
    field_simp at h
    linarith
  obtain ⟨hlo,hhi⟩ := profile_edges hr hw
  unfold N at hlo hhi
  field_simp at hlo hhi
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have hlow : (x:ℝ)-6/R*x ≤ (d:ℝ)*t := by
    field_simp
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [mul_le_mul_of_nonneg_right h3 (mul_nonneg ht hp.le),
      mul_le_mul_of_nonneg_left hlo.le (show (0:ℝ) ≤ R-2 by linarith),
      mul_nonneg hp.le hx'.le,hx']
  have hu : (d:ℝ)*t ≤ 2*x+10/R*x := by
    field_simp
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [mul_le_mul_of_nonneg_right h4 (mul_nonneg ht hp.le),
      mul_le_mul_of_nonneg_left hhi.le (show (0:ℝ) ≤ R+2 by positivity),
      mul_le_mul_of_nonneg_right hr hx'.le,hx']
  have h5 : 10/(R:ℝ) ≤ 1 := (div_le_one hp).mpr (by linarith)
  exact ⟨hlow,hu,by exact_mod_cast (show (d:ℝ)*t ≤ 3*x by
    linarith [mul_le_mul_of_nonneg_right h5 hx'.le])⟩

def packet (k e x b : ℕ) :=
  conv (axis (mainCore k e x) (resolution e x) x b)
    (fun t => weight (resolution e x) ((t:ℝ) / N x (chooseM k e x b)))
def extended (k e x n : ℕ) := ∑ b ∈ groupSet k e x, packet k e x b n

theorem term_support (hx : 1 < x) (hR : 12 ≤ resolution e x)
    (hb : b ∈ groupSet k e x) (h : packet k e x b n ≠ 0) :
    (x:ℝ)-6/(resolution e x:ℝ)*x ≤ n ∧
      (n:ℝ) ≤ 2*x+10/(resolution e x:ℝ)*x ∧ n ≤ 3*x := by
  unfold packet PreUX.conv at h
  obtain ⟨d,hd,hf⟩ := exists_ne_zero_of_sum_ne_zero h
  have ha := left_ne_zero_of_mul hf
  rw [axis] at ha
  split at ha
  next hc =>
    have he := near_edge hR hx (m:=chooseM k e x b) (d:=d) (t:=n/d)
      (mem_Icc.mp (chosen hb).1).1 ((mem_filter.mp hc).2.trans (chosen hb).2.2.symm)
      (right_ne_zero_of_mul hf)
    rwa [←Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at he
  exact (ha rfl).elim

#print axioms chosen
#print axioms group_count
#print axioms plateau
#print axioms near_edge
#print axioms term_support
theorem as_conv (hx : 1 < x) (hR : 12 ≤ resolution e x)
    (hb : b ∈ groupSet k e x) (n : ℕ) :
    finiteConvolution (F k e x (chooseM k e x b)) (G e x (chooseM k e x b)) n =
      if n ∈ Icc 1 (3*x) then (packet k e x b n:ℂ) else 0 := by
  let m := chooseM k e x b
  have hm : 0 < m := (mem_Icc.mp (chosen hb).1).1
  have hN : 0 < N x m := by unfold N; positivity
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_right (by simp),←point_sum _ 0,finiteConvolution_pairing]
    refine sum_eq_zero fun d hd => sum_eq_zero fun t ht => ?_
    have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp (side_support hd)).1).1
    have ht' : 0 < t := by
      have hne := Finsupp.mem_support_iff.mp ht
      rw [G,beta_eval hR hN] at hne
      by_contra! h
      obtain ⟨ha,_⟩ := profile_edges (R:=resolution e x) (t:=(t:ℝ)/N x m)
        (by exact_mod_cast hR) (fun hz => hne (by rw [hz]; simp))
      rw [show t = 0 by omega,Nat.cast_zero,zero_div,mul_zero] at ha
      linarith [show (12:ℝ) ≤ resolution e x by exact_mod_cast hR]
    rw [ite_eq_right (Nat.mul_pos hd' ht').ne',mul_zero]
  have hne := Nat.pos_of_ne_zero hn
  have he : finiteConvolution (F k e x m) (G e x m) n = (packet k e x b n:ℂ) := by
    rw [finite_apply _ _ hne,packet,PreUX.conv,Complex.ofReal_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [F,G,side_val,beta_eval hR hN,Complex.ofReal_mul]
    exact congrArg (fun j => (axis (mainCore k e x) (resolution e x) x j d:ℂ) *
      (weight (resolution e x) ((n/d:ℕ)/N x m):ℂ)) (chosen hb).2.2
  split
  · exact he
  next h =>
    have hz : packet k e x b n = 0 := by
      by_contra hf
      exact h (mem_Icc.mpr ⟨hne,(term_support hx hR hb hf).2.2⟩)
    rw [hz,Complex.ofReal_zero] at he
    exact he

theorem group_inside (hx : 168 ≤ x) (hR : 12 ≤ resolution e x)
    (hn : n ∈ interval i x) :
    extended k e x n + smallColumn k e x n =
      PreTag.looseColumn k x (resolution e x) n := by
  obtain ⟨hl,hu⟩ := window_bounds hn hx
  have hn' : 0 < n := by omega
  rw [PreTag.core_conv,smallColumn,extended]
  unfold packet PreUX.conv
  rw [sum_comm,←sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have hd1 := (Nat.mem_divisors.mp hd).1
  have hd2 : d ∈ Icc 1 (2*x) := mem_Icc.mpr ⟨hd0,(Nat.le_of_dvd hn' hd1).trans hu⟩
  have hs : mainCore k e x d + leftCore k e x d =
      PreTag.core k x (resolution e x) d := by
    unfold mainCore leftCore
    split <;> simp
  simp only [mul_one]
  rw [←hs]
  apply congrArg (fun y : ℝ => y + leftCore k e x d)
  by_cases hm : mainCore k e x d = 0
  · simp [axis,hm]
  let b := bin (resolution e x) d
  have hb : b ∈ groupSet k e x := mem_image_of_mem _ (mem_filter.mpr ⟨hd2,hm⟩)
  rw [sum_eq_single_of_mem b hb]
  · have hz := plateau hR (show 1 < x by omega) (d:=d) (t:=n/d)
      (show 0 < chooseM k e x b from (mem_Icc.mp (chosen hb).1).1) (chosen hb).2.2.symm
      (by rw [Nat.mul_div_cancel' hd1]; exact hl) (by rw [Nat.mul_div_cancel' hd1]; exact hu)
    rw [hz,mul_one,axis,ite_eq_left (show d ∈ slab (resolution e x) x b from mem_filter.mpr ⟨hd2,rfl⟩)]
  intro c _ hc
  rw [axis,ite_eq_right (fun h => hc (mem_filter.mp h).2.symm),zero_mul]

theorem extended_bound (hk : k < 18) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, 1 < x → ∀ e n, 0 < n →
      |extended k e x n| ≤ PreUX.tau n ^ 3*C := by
  obtain ⟨C,hC,h⟩ := PreTag.core_bound hk
  refine ⟨C,hC,fun x hx e n hn => ?_⟩
  rw [extended]
  unfold packet PreUX.conv
  rw [sum_comm,show PreUX.tau n^3*C=PreUX.tau n*(C*PreUX.tau n^2) by ring]
  refine bound_by_card _ _ fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have hd1 := (Nat.mem_divisors.mp hd).1
  have hpos : 0 ≤ C*PreUX.tau n^2 := mul_nonneg hC.le (sq_nonneg _)
  by_cases hb : bin (resolution e x) d ∈ groupSet k e x
  · rw [sum_eq_single_of_mem _ hb]
    · rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (profile_bound _ _)).trans ?_
      rw [axis,mainCore]
      have he := (h x hx (resolution e x) d hd0).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hn hd1) 2) hC.le)
      split_ifs <;> first | exact he | exact (abs_zero.le.trans hpos)
    intro c _ hc
    rw [axis,ite_eq_right (fun h => hc (mem_filter.mp h).2.symm),zero_mul]
  refine le_trans (le_of_eq ?_) hpos
  rw [abs_eq_zero]
  refine sum_eq_zero fun c hc => ?_
  have hnot : d ∉ slab (resolution e x) x c := by
    intro ht
    exact hb ((mem_filter.mp ht).2.symm ▸ hc)
  rw [axis,ite_eq_right hnot,zero_mul]

#print axioms as_conv
#print axioms group_inside
#print axioms extended_bound

theorem linear_cost {ι : Type*} (U : Finset ι) (J V : Finset ℕ) (g : ι → ℕ → ℝ) (r : ℕ) :
    (∑ q ∈ V, PreX.weight q * |discrepancy J (fun n => ∑ b ∈ U, g b n) q r|) ≤
      ∑ b ∈ U, ∑ q ∈ V, PreX.weight q * |discrepancy J (g b) q r| := by
  rw [sum_comm (s:=U)]
  refine sum_le_sum fun q _ => ?_
  have he : discrepancy J (fun n => ∑ b ∈ U, g b n) q r =
      ∑ b ∈ U, discrepancy J (g b) q r := by
    simp only [PreX.discrepancy_eq,mul_sum]
    exact sum_comm
  rw [he,←mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by unfold PreX.weight; positivity)

theorem all_bins (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal (.single k) j l) (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ i : Owner, ∀ col : Colour x (Mass.W H x) i, ∀ r, Projects (root x) col r →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (extended k e x) q r|) ≤ C*x/(Real.log x)^39 := by
  obtain ⟨B,hB,hs⟩ := short_all hl e (e+4)
  obtain ⟨D,_,hd⟩ := long_all hDK hl e (e+4)
  refine ⟨max B D,lt_max_of_lt_left hB,?_⟩
  filter_upwards [hs,hd,eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 12)]
    with x hshort hlong hx hL
  intro i col r ha
  change 12 ≤ Real.log x at hL
  have hlog : 0 < Real.log x := by linarith
  have hgroup (b : ℕ) (hb : b ∈ groupSet k e x) :
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (packet k e x b) q r|) ≤ max B D*x/(Real.log x)^(39+(e+4)) := by
    obtain ⟨hm,hf,_⟩ := chosen hb
    have hc := as_conv hx (resolution_size e hL).1 hb
    rcases le_or_gt (N x (chooseM k e x b)) ((x:ℝ)^(1/2:ℝ)) with h|h
    · refine (hshort i col r ha _ ⟨hm,hf,h⟩ _ _ hc).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Nat.cast_nonneg _)) (by positivity)
    refine (hlong i col r ha _ ⟨hm,hf,h⟩ _ _ hc).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Nat.cast_nonneg _)) (by positivity)
  have hM : 0 < max B D := lt_max_of_lt_left hB
  refine (linear_cost (groupSet k e x) _ _ (packet k e x) _).trans ((sum_le_sum hgroup).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (group_count k e hL) (by positivity)).trans_eq ?_
  rw [pow_add _ 39 (e+4)]
  field_simp

#print axioms linear_cost
#print axioms all_bins
end PrimeGap37.PreSmooth
end
