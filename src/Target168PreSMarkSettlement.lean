import Target168PreSFreeTransfer

/-! Edge charges on the true interval. Sum the b fibres before
applying the progression moment. The exponent remains 4. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreTag
open PreUX Helmert GateAuditFrozen RoughChoice ExtY UnifiedError
open Helmert.Box (Owner)
open Harmonic (shift)
open RoughLabel (a lam)
variable {x m n y z R k j l b e : ℕ} {i : Owner}

def batch (k : ℕ) (i : Owner) (x R m : ℕ) :=
  ∑ t ∈ family k i x R, entry k x R t.1 t.2 m

def sizeB (k x R b z : ℕ) : ℝ :=
  ((fibre k x R b).filter fun p => p ∣ z).card

theorem size_total (k x R : ℕ) (hz : 0 < z) :
    ∑ b ∈ tags k x R, sizeB k x R b z ≤ PreUX.tau z := by
  have hmap : ∀ p ∈ marks k x, bin R p ∈ tags k x R := fun _ h => mem_image_of_mem _ h
  have hcard (b : ℕ) : sizeB k x R b z =
      ∑ p ∈ fibre k x R b, if p ∣ z then (1:ℝ) else 0 := by
    rw [sizeB,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hcard,fibre]
  rw [sum_fiberwise_of_maps_to hmap,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card fun _ hp =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2,hz.ne'⟩)

theorem active_bound (F G : ℕ → ℝ) (U : Finset (ℕ × ℕ)) (R x y z : ℕ) :
    |∑ u ∈ U, axis F R x u.1 y * axis G R x u.2 z| ≤ |F y| * |G z| := by
  by_cases hy : y ∈ Icc 1 (2*x)
  swap
  · simp [axis,slab,hy]
    positivity
  by_cases hz : z ∈ Icc 1 (2*x)
  swap
  · simp [axis,slab,hz]
    positivity
  rw [own_sum hy hz]
  split
  · rw [abs_mul]
  rw [abs_zero]
  positivity

theorem axis_size (k x R b c z : ℕ) : |second k x R b c z| ≤ sizeB k x R b z := by
  rw [second,attachP,←sum_filter,sizeB]
  refine (bound_by_card (M:=1) _ _ (fun _ _ => ?_)).trans_eq (mul_one _)
  unfold frozenAfter
  split <;> norm_num

theorem batch_slice {C : ℝ} (hC : 0 < C) (hm : 0 < m) (hy : y ∣ m)
    (hf : ∀ b ∈ tags k x R, ∀ d, |tagHead k x R b d| ≤ C) (i : Owner) :
    |∑ b ∈ tags k x R, ∑ c ∈ PreUX.cells ((x:ℝ)^lam k) R,
      ∑ u ∈ boxes i R x (first k x R b c),
        axis (first k x R b c) R x u.1 y * axis (second k x R b c) R x u.2 (m/y)| ≤
      PreUX.tau m^3*C := by
  have ht : 0 ≤ PreUX.tau m := Nat.cast_nonneg _
  have hz := Nat.div_dvd_of_dvd hy
  have hsize := (size_total k x R (Nat.pos_of_dvd_of_pos hz hm)).trans (tau_mono hm hz)
  have hd (b : ℕ) (hb : b ∈ tags k x R) :
      ∑ c ∈ PreUX.cells ((x:ℝ)^lam k) R, |first k x R b c y| ≤
        PreUX.tau m * (PreUX.tau m*C) :=
    head_sum_bound hC.le hm (fun d _ => hf b hb d) hy _ _ _
  rw [show PreUX.tau m^3*C = PreUX.tau m*(PreUX.tau m*C)*PreUX.tau m by ring]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hsize (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (hd b hb) (Nat.cast_nonneg _)))
  rw [sum_mul]
  exact sum_le_sum fun c _ => (active_bound _ _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (axis_size _ _ _ _ _ _) (abs_nonneg _))

theorem batch_bound (hk : k < 18) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, 1 < x → ∀ (i : Owner) R m, 0 < m →
      |batch k i x R m| ≤ PreUX.tau m^4*C := by
  obtain ⟨C,hC,h⟩ := slot_cap hk
  refine ⟨C,hC,fun x hx i R m hm => ?_⟩
  have hf (b : ℕ) (hb : b ∈ tags k x R) (d : ℕ) : |tagHead k x R b d| ≤ C := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    exact h _ hx _ (prime_weights hx hk hp R).2 d
  rw [batch,family,sum_sigma]
  simp_rw [family_split,PreUX.box,PreUX.conv]
  have he (b c : ℕ) := sum_comm (s:=boxes i R x (first k x R b c)) (t:=m.divisors)
    (f:=fun u d => axis (first k x R b c) R x u.1 d *
      axis (second k x R b c) R x u.2 (m/d))
  simp_rw [he]
  have he' (b : ℕ) := sum_comm (s:=PreUX.cells ((x:ℝ)^lam k) R) (t:=m.divisors)
    (f:=fun c d => ∑ u ∈ boxes i R x (first k x R b c),
      axis (first k x R b c) R x u.1 d * axis (second k x R b c) R x u.2 (m/d))
  simp_rw [he']
  rw [sum_comm,show PreUX.tau m^4*C = PreUX.tau m*(PreUX.tau m^3*C) by ring]
  exact bound_by_card _ _ fun d hd => batch_slice hC hm (Nat.mem_divisors.mp hd).1 hf i

#print axioms size_total
#print axioms active_bound
#print axioms axis_size
#print axioms batch_slice
#print axioms batch_bound
def combined (k : ℕ) (i : Owner) (x e n : ℕ) :=
  batch k i x (resolution e x) n + PreSmooth.extended k e x n

theorem combined_bound (hk : k < 18) :
    ∀ᶠ x : ℕ in atTop, ∀ i e n, 0 < n →
      |combined k i x e n| ≤ PreX.divisorWeight 4 (Real.log x) n := by
  obtain ⟨B,hB,h⟩ := batch_bound hk
  obtain ⟨D,hD,f⟩ := PreSmooth.extended_bound hk
  filter_upwards [eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop (max 1 (B+D)))]
    with x hx hL
  intro i e n hn
  change max 1 (B+D) ≤ Real.log x at hL
  have h1 := (le_max_left _ _).trans hL
  have h2 := (le_max_right _ _).trans hL
  have ht : 1 ≤ PreUX.tau n := PreX.tau_one hn
  refine (abs_add_le _ _).trans ((add_le_add (h x hx i (resolution e x) n hn)
    ((f x hx e n hn).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ht (show 3 ≤ 4 by decide)) hD.le))).trans ?_)
  rw [←mul_add,PreX.divisorWeight]
  have h4 : Real.log x ≤ Real.log x^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 4 by decide)
  exact mul_le_mul_of_nonneg_left (h2.trans h4) (pow_nonneg (Nat.cast_nonneg _) _)

theorem edge_size (e : ℕ) :
    ∀ᶠ x : ℕ in atTop, 168*(resolution e x:ℝ) ≤ x := by
  filter_upwards [PreX.power_log (by norm_num : (0:ℝ)<1) 168 (by norm_num) (e+4),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12)] with x h hl
  rw [Real.rpow_one,Real.rpow_zero,mul_one] at h
  have h1 : resolution e x ≤ cap (resolution e x) x := by unfold cap; omega
  have h2 := (Nat.cast_le.mpr h1).trans (resolution_size e hl).2
  change 12 ≤ Real.log x at hl
  refine le_trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (by norm_num : (0:ℝ) ≤ 168)) h
  exact pow_le_pow_left₀ (by linarith) (by unfold PreX.logCap; linarith) _

theorem combined_edge (hx : 168 ≤ x) (hR : 12 ≤ resolution e x)
    (he : 168*(resolution e x:ℝ) ≤ x)
    (hn : n ∈ Icc 1 (3*x)) (ho : n ∉ interval i x)
    (hf : combined k i x e n ≠ 0) :
    n ∈ band i x (resolution e x) false ∨ n ∈ band i x (resolution e x) true := by
  have h1 : (↑n:ℝ) ≥ (↑(x + shift i : ℕ):ℝ) - 12/(resolution e x:ℝ)*x ∧
      (n:ℝ) ≤ ((2*x-168 + shift i : ℕ):ℝ) + 12/(resolution e x:ℝ)*x := by
    by_cases hb : batch k i x (resolution e x) n = 0
    · rw [combined,hb,zero_add] at hf
      unfold PreSmooth.extended at hf
      obtain ⟨b,hb,hp⟩ := exists_ne_zero_of_sum_ne_zero hf
      obtain ⟨hl,hu,_⟩ := PreSmooth.term_support (by omega) hR hb hp
      have hs := Local.shift_bound i
      have hs' : (↑(x+shift i:ℕ):ℝ) ≤ x+168 := by exact_mod_cast (show x+shift i ≤ x+168 by omega)
      have hs'' : (2:ℝ)*x ≤ (↑(2*x-168+shift i:ℕ):ℝ)+168 := by
        exact_mod_cast (show 2*x ≤ 2*x-168+shift i+168 by omega)
      have hpos : (0:ℝ) < resolution e x := by exact_mod_cast (show 0 < resolution e x by omega)
      have h6 : (6:ℝ)/(resolution e x)*x + 168 ≤ 12/(resolution e x:ℝ)*x := by
        field_simp; linarith
      have h10 : (10:ℝ)/(resolution e x)*x + 168 ≤ 12/(resolution e x:ℝ)*x := by
        field_simp; linarith
      exact ⟨by linarith,by linarith⟩
    unfold batch at hb
    obtain ⟨t,ht,hh⟩ := exists_ne_zero_of_sum_ne_zero hb
    have hu := (decoded (mem_sigma.mp ht).2).2
    obtain ⟨d,hd,hb⟩ := box_overhang (G:=second k x (resolution e x) t.1 (decode t.2).1)
      (show 4 ≤ resolution e x by omega) hx hu hh
    have hl : (↑(x + shift i : ℕ):ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
    have hu' : (d:ℝ) ≤ (↑(2*x-168 + shift i : ℕ):ℝ) := by exact_mod_cast (mem_Icc.mp hd).2
    exact ⟨by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2]⟩
  rw [interval,mem_Icc] at ho
  simp only [band,mem_filter,hn,true_and,Bool.false_eq_true,↓reduceIte]
  by_cases hlo : n < x + shift i
  · exact Or.inl ⟨hlo,by linarith [h1.1]⟩
  exact Or.inr ⟨by omega,by linarith [h1.2]⟩

theorem edge_paid (hl : Legal (.single k) j l) (i : Owner)
    (e b A : ℕ) (K : ℝ) (hK : 0 < K) (he : PreX.degree 4 b A ≤ e) :
    ∀ᶠ x : ℕ in atTop, PreX.ProgressionMoment x 4 b K →
    ∀ (hi : Bool) (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * absoluteError (band i x (resolution e x) hi)
        (combined k i x e) q r) ≤ x/(Real.log x)^A := by
  filter_upwards [PreX.window_paid _ i j l hl 4 b A K hK 12 (by norm_num),
    combined_bound (k:=k) hl.2.2.2.1,(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)] with x hw h hL
  intro hP hi col r ha
  refine hw hP _ _ (filter_subset _ _) ?_ ?_ col r ha
  · exact fun n hn => h i e n (mem_Icc.mp (mem_filter.mp hn).1).1
  intro n hn m hm
  refine (band_span hi hn hm).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  change 1 ≤ Real.log x at hL
  have hpos := zero_lt_one.trans_le hL
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    ((pow_le_pow_right₀ hL (by omega : PreX.degree 4 b A + 1 ≤ e+2)).trans
      (resolution_ge e x))

#print axioms combined_bound
#print axioms edge_size
#print axioms combined_edge
#print axioms edge_paid

def markSource (k x m : ℕ) :=
  if Squarefree m then conv (qMark k x) (ExtQ.phi k x) m else 0

theorem source_inside (hk : 1 ≤ k) (hx : 168 ≤ x) (hR : 12 ≤ resolution e x) (hn : n ∈ interval i x) :
    markSource k x n =
      batch k i x (resolution e x) n + PreSmooth.extended k e x n + PreSmooth.smallColumn k e x n +
      markTerminal k x (resolution e x) n + hardMark k x (resolution e x) n +
      softMark k x (resolution e x) n - repeatMark k x (resolution e x) n := by
  rw [add_assoc (batch _ _ _ _ _) (PreSmooth.extended _ _ _ _) _,PreSmooth.group_inside hx
    hR hn,batch,joint_inside k hx hn,markTerminal,markSource,repeatMark]
  split
  next hs =>
    rw [mark_exact hk (by omega) hs (window_bounds hn hx).2 (resolution e x)]
    ring
  next hs =>
    simp only [hardMark,softMark,errMark,ite_eq_right hs,ite_self]
    ring

set_option maxHeartbeats 1600000 in
theorem source_charge (hk : 1 ≤ k) (hx : 168 ≤ x) (hR : 12 ≤ resolution e x)
    (he : 168*(resolution e x:ℝ) ≤ x) (i : Owner) (q r : ℕ) :
    |discrepancy (interval i x) (markSource k x) q r| ≤
      |discrepancy (Icc 1 (3*x)) (batch k i x (resolution e x)) q r| +
      |discrepancy (Icc 1 (3*x)) (PreSmooth.extended k e x) q r| +
      |discrepancy (interval i x) (PreSmooth.smallColumn k e x) q r| +
      absoluteError (interval i x) (markTerminal k x (resolution e x)) q r +
      absoluteError (interval i x) (hardMark k x (resolution e x)) q r +
      absoluteError (interval i x) (softMark k x (resolution e x)) q r +
      absoluteError (interval i x) (repeatMark k x (resolution e x)) q r +
      absoluteError (band i x (resolution e x) false) (combined k i x e) q r +
      absoluteError (band i x (resolution e x) true) (combined k i x e) q r := by
  have hid : discrepancy (interval i x) (markSource k x) q r =
      discrepancy (Icc 1 (3*x)) (batch k i x (resolution e x)) q r +
      discrepancy (Icc 1 (3*x)) (PreSmooth.extended k e x) q r +
      discrepancy (interval i x) (PreSmooth.smallColumn k e x) q r +
      discrepancy (interval i x) (markTerminal k x (resolution e x)) q r +
      discrepancy (interval i x) (hardMark k x (resolution e x)) q r +
      discrepancy (interval i x) (softMark k x (resolution e x)) q r -
      discrepancy (interval i x) (repeatMark k x (resolution e x)) q r -
      discrepancy (band i x (resolution e x) false) (combined k i x e) q r -
      discrepancy (band i x (resolution e x) true) (combined k i x e) q r := by
    have hs : interval i x ⊆ Icc 1 (3*x) := PreX.in_outer hx
    have hb (u : Bool) : band i x (resolution e x) u ⊆ Icc 1 (3*x) := filter_subset _ _
    rw [←PreX.restrict_disc hs,←PreX.restrict_disc hs,←PreX.restrict_disc hs,
      ←PreX.restrict_disc hs,←PreX.restrict_disc hs,←PreX.restrict_disc hs,
      ←PreX.restrict_disc (hb false),←PreX.restrict_disc (hb true)]
    simp only [PreX.discrepancy_eq,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    by_cases h : n ∈ interval i x
    · have h1 : n ∉ band i x (resolution e x) false := fun hh =>
        (not_lt.mpr (mem_Icc.mp h).1) (show n < x+shift i from (mem_filter.mp hh).2.1)
      have h2 : n ∉ band i x (resolution e x) true := fun hh =>
        (not_lt.mpr (mem_Icc.mp h).2) (show 2*x-168+shift i < n from (mem_filter.mp hh).2.1)
      simp only [ite_eq_left h,ite_eq_right h1,ite_eq_right h2,source_inside hk hx hR h]
      ring
    simp only [ite_eq_right h,mul_zero,add_zero,sub_zero]
    have hdis : n ∈ band i x (resolution e x) false → n ∉ band i x (resolution e x) true := by
      intro h1 h2
      have hh : n < x + shift i := (mem_filter.mp h1).2.1
      have hh' : 2*x-168+shift i < n := (mem_filter.mp h2).2.1
      omega
    by_cases h1 : n ∈ band i x (resolution e x) false
    · rw [ite_eq_left h1,ite_eq_right (hdis h1),combined]
      ring
    rw [ite_eq_right h1]
    by_cases h2 : n ∈ band i x (resolution e x) true
    · rw [ite_eq_left h2,combined]
      ring
    have hz : combined k i x e n = 0 := by
      by_contra hf
      exact (combined_edge hx hR he hn h hf).elim h1 h2
    rw [ite_eq_right h2,←mul_add,←combined,hz]
    ring
  rw [hid]
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)


set_option maxHeartbeats 1700000 in
theorem mark_source_paid (hDK : ExtR5.DeligneKatzRankFour 19)
    (hk : 1 ≤ k) (hl : Legal (.single k) j l) (i : Owner)
    (e b : ℕ) (K : ℝ) (hK : 0 < K) (he : PreX.degree 4 b 39 ≤ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, PreX.ProgressionMoment x 4 b K →
    ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (interval i x)
        (markSource k x) q r|) ≤ C*x/(Real.log x)^39 := by
  have hk' : k < 18 := hl.2.2.2.1
  obtain ⟨B,hB,hb⟩ := all_marked hDK hl i e
  obtain ⟨D,hD,hd⟩ := PreSmooth.all_bins hDK hl e
  refine ⟨B+D+7,by positivity,?_⟩
  filter_upwards [hb,hd,PreSmooth.small_paid i hl e 39,
    mark_terminal_paid _ i j l hl hk' b 39 K hK,
    mark_paid _ i j l hl hk' b 39 K hK,repeated_mark_paid hl i 39,
    edge_paid hl i e b 39 K hK he,edge_size e,eventually_ge_atTop 168,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12)] with x hg hf hs ht hp hr hw hu hx hL
  intro hP col r ha
  change 12 ≤ Real.log x at hL
  have hR := (resolution_size e hL).1
  have h4 : 4 ≤ resolution e x := by omega
  have hR' : Real.log x^(PreX.degree 4 b 39+2) ≤ resolution e x :=
    (pow_le_pow_right₀ (show 1 ≤ Real.log x by linarith)
      (Nat.add_le_add_right he 2)).trans (resolution_ge e x)
  have hh : interval i x ⊆ Icc 1 (3*x) := PreX.in_outer hx
  obtain ⟨h₁,h₂⟩ := hp hP _ h4 hR' _ hh col r ha
  have hb' : (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (batch k i x (resolution e x)) q r|) ≤ B*x/(Real.log x)^39 :=
    (PreSmooth.linear_cost (family k i x (resolution e x)) _ _
      (fun t => entry k x (resolution e x) t.1 t.2) _).trans (hg col r ha)
  have hs1 := add_le_add (add_le_add hb' (hf i col r ha)) (hs col r ha)
  have hs2 := add_le_add (add_le_add (add_le_add hs1 (ht hP _ h4 hR' _ hh col r ha)) h₁) h₂
  have hs3 := add_le_add (add_le_add (add_le_add hs2 (hr col r ha (resolution e x)))
    (hw hP false col r ha)) (hw hP true col r ha)
  refine le_trans ?_ (hs3.trans_eq (by ring))
  simp only [←sum_add_distrib,←mul_add]
  exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (source_charge hk hx hR hu i q r) (by unfold PreX.weight; positivity)

#print axioms source_inside
#print axioms source_charge
#print axioms mark_source_paid
end PrimeGap37.PreTag
end
