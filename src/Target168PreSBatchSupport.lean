import Target168PreSAnchorPrice

/-! Complete the first-crossing cells only if both original factors
occur at the same point of the shifted interval. Apply the endpoint
estimate to the sum of all coarse keys at once. No factor depending
on the fine mesh appears in the edge charge. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreRough
open Helmert GateAuditFrozen RoughChoice PreUX ExtY UnifiedError
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open Harmonic (shift)
open PreDirect (bounded)
set_option maxHeartbeats 1500000
variable {j l x R b c n m k e t : ℕ} {T : Test} {F G : ℕ → ℝ}
variable {i : Owner} {ι : Type*} {u : ℕ × ℕ}

def selected (i : Owner) (R x : ℕ) (F G : ℕ → ℝ) :=
  (boxes i R x F).filter fun u => ∃ n ∈ slab R x u.1, ∃ m ∈ slab R x u.2,
    n*m ∈ interval i x ∧ F n ≠ 0 ∧ G m ≠ 0

def openedBox (i : Owner) (R x : ℕ) (F G : ℕ → ℝ) (n : ℕ) :=
  ∑ u ∈ selected i R x F G, box R x F G u n

theorem sumInside (hx : 168 ≤ x) (hm : m ∈ interval i x) :
    openedBox i R x F G m = conv F G m := by
  rw [openedBox,←box_sum_inside F G R hx hm]
  refine sum_subset (filter_subset _ _) ?_
  intro u hu hn
  by_contra h
  unfold PreUX.box conv at h
  obtain ⟨d,hd,hg⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hy : d ∈ slab R x u.1
  swap
  · exact hg (by simp [axis,hy])
  by_cases hz : m/d ∈ slab R x u.2
  swap
  · exact hg (by simp [axis,hz])
  rw [axis,axis,ite_eq_left hy,ite_eq_left hz] at hg
  exact hn (mem_filter.mpr ⟨hu,d,hy,m/d,hz,by rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1],
    left_ne_zero_of_mul hg,right_ne_zero_of_mul hg⟩)

theorem offWindow (hx : 168 ≤ x) (hR : 12 ≤ R) (ho : n ∉ interval i x)
    (hf : openedBox i R x F G n ≠ 0) :
    n ∈ band i x R false ∨ n ∈ band i x R true := by
  obtain ⟨u,hu,h⟩ := exists_ne_zero_of_sum_ne_zero hf
  have hpos : 0 < n := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at h
    exact h (by simp [PreUX.box,conv])
  have hn : n ∈ Icc 1 (3*x) := by
    by_contra hn
    have hh := box_window (G:=G) hR hx (mem_filter.mp hu).1 n
    rw [box_conv _ _ _ _ _ hpos,ite_eq_right hn] at hh
    exact h (Complex.ofReal_eq_zero.mp hh)
  obtain ⟨m,hm,hs⟩ := box_overhang (G:=G) (by omega : 4 ≤ R) hx (mem_filter.mp hu).1 h
  have h1 : ((x + shift i : ℕ):ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
  have h2 : (m:ℝ) ≤ ((2*x-168 + shift i : ℕ):ℝ) := by exact_mod_cast (mem_Icc.mp hm).2
  rw [interval,mem_Icc] at ho
  simp only [band,mem_filter,hn,true_and,Bool.false_eq_true,↓reduceIte]
  by_cases hlo : n < x+shift i
  · exact Or.inl ⟨hlo,by linarith [(abs_le.mp hs).1]⟩
  exact Or.inr ⟨by omega,by linarith [(abs_le.mp hs).2]⟩

theorem outside (hx : 168 ≤ x) (hR : 12 ≤ R) (ho : n ∉ Icc 1 (3*x)) :
    openedBox i R x F G n = 0 := by
  by_contra h
  have hh := offWindow hx hR (fun hn => ho (PreX.in_outer hx hn)) h
  exact hh.elim (fun hf => ho (mem_filter.mp hf).1) (fun hf => ho (mem_filter.mp hf).1)

def absolute (F : ℕ → ℝ) (d : ℕ) := |F d|

theorem boxAbsolute (U : Finset (ℕ × ℕ)) (R x n : ℕ) (F G : ℕ → ℝ) :
    ∑ u ∈ U, |box R x F G u n| ≤ conv (absolute F) (absolute G) n := by
  unfold PreUX.box conv
  refine (sum_le_sum fun u (_ : u ∈ U) => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  have hh := PreTag.active_bound (absolute F) (absolute G) U R x d (n/d)
  simp only [absolute,abs_abs] at hh
  refine le_trans ?_ ((le_abs_self _).trans hh)
  refine sum_le_sum fun u _ => ?_
  simp only [abs_mul,axis,apply_ite abs,abs_zero]
  exact le_rfl

def joined (i : Owner) (R x : ℕ) (U : Finset ι) (F G : ι → ℕ → ℝ) (n : ℕ) :=
  ∑ t ∈ U, openedBox i R x (F t) (G t) n

theorem joined_bound (i : Owner) (R x : ℕ) (U : Finset ι) (F G : ι → ℕ → ℝ) (n : ℕ) :
    |joined i R x U F G n| ≤ ∑ t ∈ U, conv (absolute (F t)) (absolute (G t)) n := by
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ =>
    (abs_sum_le_sum_abs _ _).trans (boxAbsolute _ _ _ _ _ _))

theorem joined_support (U : Finset ι) (F G : ι → ℕ → ℝ) (hx : 168 ≤ x) (hR : 12 ≤ R)
    (ho : n ∉ interval i x) (hf : joined i R x U F G n ≠ 0) :
    n ∈ band i x R false ∨ n ∈ band i x R true := by
  obtain ⟨t,_,h⟩ := exists_ne_zero_of_sum_ne_zero hf
  exact offWindow hx hR ho h

#print axioms sumInside
#print axioms offWindow
#print axioms outside
#print axioms boxAbsolute
#print axioms joined_bound
#print axioms joined_support

theorem joined_charge (i : Owner) (U : Finset ι) (F G : ι → ℕ → ℝ) (hx : 168 ≤ x)
    (hR : 12 ≤ R) (q a : ℕ) :
    |discrepancy (interval i x) (fun n => ∑ t ∈ U, conv (F t) (G t) n) q a| ≤
    |discrepancy (Icc 1 (3*x)) (joined i R x U F G) q a| +
    absoluteError (band i x R false) (joined i R x U F G) q a +
    absoluteError (band i x R true) (joined i R x U F G) q a := by
  have hid : discrepancy (interval i x) (fun n => ∑ t ∈ U, conv (F t) (G t) n) q a =
      discrepancy (Icc 1 (3*x)) (joined i R x U F G) q a -
      discrepancy (band i x R false) (joined i R x U F G) q a -
      discrepancy (band i x R true) (joined i R x U F G) q a := by
    have hs : interval i x ⊆ Icc 1 (3*x) := PreX.in_outer hx
    have hb (u : Bool) : band i x R u ⊆ Icc 1 (3*x) := filter_subset _ _
    rw [←PreX.restrict_disc hs,←PreX.restrict_disc (hb false),←PreX.restrict_disc (hb true)]
    simp only [PreX.discrepancy_eq,←sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n ∈ interval i x
    · have h1 : n ∉ band i x R false := fun hh =>
        (not_lt.mpr (mem_Icc.mp h).1) (show n < x+shift i from (mem_filter.mp hh).2.1)
      have h2 : n ∉ band i x R true := fun hh =>
        (not_lt.mpr (mem_Icc.mp h).2) (show 2*x-168+shift i < n from (mem_filter.mp hh).2.1)
      simp only [ite_eq_left h,ite_eq_right h1,ite_eq_right h2,joined,sumInside hx h,mul_zero,sub_zero]
    have hdis : n ∈ band i x R false → n ∉ band i x R true := by
      intro h1 h2
      have hh : n < x + shift i := (mem_filter.mp h1).2.1
      have hh' : 2*x-168+shift i < n := (mem_filter.mp h2).2.1
      omega
    by_cases h1 : n ∈ band i x R false
    · rw [ite_eq_right h,ite_eq_left h1,ite_eq_right (hdis h1)]
      ring
    rw [ite_eq_right h,ite_eq_right h1]
    by_cases h2 : n ∈ band i x R true
    · rw [ite_eq_left h2]
      ring
    have hz : joined i R x U F G n = 0 := by
      by_contra hf
      exact (joined_support U F G hx hR h hf).elim h1 h2
    rw [ite_eq_right h2,hz]
    ring
  rw [hid]
  refine (abs_sub _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  exact (abs_sub _ _).trans (add_le_add le_rfl (abs_discrepancy_le_absoluteError ..))

theorem edge_cost (hl : Legal T j l) (i : Owner)
    (r b A : ℕ) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, PreX.ProgressionMoment x r b K →
    ∀ (R : ℕ), (Real.log x)^(PreX.degree r b A+2) ≤ R →
    ∀ (U : Finset ι) (F G : ι → ℕ → ℝ),
    (∀ n ∈ Icc 1 (3*x), (∑ t ∈ U, conv (absolute (F t)) (absolute (G t)) n) ≤
      PreX.divisorWeight r (Real.log x) n) →
    ∀ (hi : Bool) (col : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) col a →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * absoluteError (band i x R hi)
        (joined i R x U F G) q a) ≤ x/(Real.log x)^A := by
  filter_upwards [PreX.window_paid _ i j l hl r b A K hK 12 (by norm_num),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with x hw hL
  intro hP R hR U F G hmass hi col a ha
  refine hw hP _ _ (filter_subset _ _) ?_ ?_ col a ha
  · exact fun n hn => (joined_bound i R x U F G n).trans (hmass _ (mem_filter.mp hn).1)
  intro n hn m hm
  refine (band_span hi hn hm).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  change 1 ≤ Real.log x at hL
  have hpos := zero_lt_one.trans_le hL
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    ((pow_le_pow_right₀ hL (Nat.le_succ _)).trans hR)

theorem box_count (F G : ℕ → ℝ) (i : Owner) (e : ℕ)
    (hR : R ≤ resolution e x) (hL : 12 ≤ Real.log x) :
    ((selected i R x F G).card:ℝ) ≤ Real.log x ^ ((e+4)*2) := by
  have hc : PreUX.cap R x ≤ PreUX.cap (resolution e x) x := by
    unfold PreUX.cap
    refine Nat.add_le_add (by omega) (Nat.floor_mono ?_)
    have h1 : 1 ≤ (x:ℝ) := by
      by_contra! hx
      linarith [Real.log_nonpos (Nat.cast_nonneg x) hx.le]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) (Real.log_nonneg (by linarith))
  have hc' := (Nat.cast_le (α:=ℝ)).mpr hc |>.trans (resolution_size e hL).2
  have hb : (selected i R x F G).card ≤ (PreUX.cap R x)^2 :=
    (card_le_card (filter_subset _ _)).trans (PreUX.box_count i R x F)
  rw [pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hc' 2)
  exact_mod_cast hb

#print axioms joined_charge
#print axioms edge_cost
#print axioms box_count

/-- Cost of the union on the full interval. Both legs must occur
simultaneously at an original shifted point. -/
theorem joined_cost (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (e k s κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (R : ℕ), 12 ≤ R → R ≤ resolution e x →
    ∀ (U : Finset ι) (f g arm : ι → ℕ → ℝ), (U.card:ℝ) ≤ Real.log x^s →
    (∀ t ∈ U, bounded x k (f t) ∧ bounded x k (g t) ∧ FullArm T x (arm t)) →
    (∀ t ∈ U, ∀ n m, n*m ∈ interval i x → conv (g t) (arm t) n ≠ 0 → f t m ≠ 0 →
      (x:ℝ)^(height T-0.000001) ≤ n ∧ (n:ℝ) ≤ (x:ℝ)^(1-height T+0.000001)) →
    ∀ (col : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) col a →
    (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
      (joined i R x U (fun t => conv (g t) (arm t)) f) q a|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨C,hC,h⟩ := one_key hDK hl i e k (κ+s+(e+4)*2)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 168,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 12)]
    with x h hx hL
  intro R hR hU U f g arm hs hb hsize col a ha
  change 12 ≤ Real.log x at hL
  have hlog : 0 < Real.log x := by linarith
  let F (t : ι) := conv (g t) (arm t)
  let D := C*x/(Real.log x)^(39+(κ+s+(e+4)*2))
  have hD : 0 ≤ D := by unfold D; positivity
  have ht (t : ι) (ht : t ∈ U) :
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (openedBox i R x (F t) (f t)) q a|) ≤ Real.log x ^ ((e+4)*2)*D := by
    refine (PreSmooth.linear_cost (selected i R x (F t) (f t)) _ _
      (PreUX.box R x (F t) (f t)) a).trans ?_
    refine le_trans (b:=∑ _ ∈ selected i R x (F t) (f t), D) ?_ ?_
    · refine sum_le_sum fun u hu => ?_
      obtain ⟨n,hn,m,hm,hnm,hg,hf⟩ := (mem_filter.mp hu).2
      obtain ⟨h1,h2⟩ := window_bounds hnm hx
      obtain ⟨h3,h4⟩ := hsize t ht n m hnm hg hf
      obtain ⟨h5,h6,h7⟩ := hb t ht
      exact h col a ha R _ _ n m _ _ _ hR hU hn hm h1 h2 h3 h4 h5 h6 h7
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (box_count _ _ i e hU hL) hD
  refine (PreSmooth.linear_cost U _ _ (fun t => openedBox i R x (F t) (f t)) a).trans
    ((sum_le_sum ht).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_
  simp only [D,pow_add]
  field_simp

/-- Edge charges are applied to `joined` twice in total, once at
each end. The only pointwise hypothesis is on the unsplit family. -/
theorem all_keys (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (e k s r b κ : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, PreX.ProgressionMoment x r b K →
    ∀ (R : ℕ), 12 ≤ R → R ≤ resolution e x →
    (Real.log x)^(PreX.degree r b (39+κ)+2) ≤ R →
    ∀ (U : Finset ι) (f g arm : ι → ℕ → ℝ), (U.card:ℝ) ≤ Real.log x^s →
    (∀ t ∈ U, bounded x k (f t) ∧ bounded x k (g t) ∧ FullArm T x (arm t)) →
    (∀ t ∈ U, ∀ n m, n*m ∈ interval i x → conv (g t) (arm t) n ≠ 0 → f t m ≠ 0 →
      (x:ℝ)^(height T-0.000001) ≤ n ∧ (n:ℝ) ≤ (x:ℝ)^(1-height T+0.000001)) →
    (∀ z ∈ Icc 1 (3*x), (∑ t ∈ U, conv (absolute (conv (g t) (arm t))) (absolute (f t)) z)
      ≤ PreX.divisorWeight r (Real.log x) z) →
    ∀ (col : Colour x (Mass.W H x) i) (a : ℕ), Projects (root x) col a →
    (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (interval i x)
      (fun z => ∑ t ∈ U, conv (conv (g t) (arm t)) (f t) z) q a|)
      ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨C,hC,h⟩ := joined_cost (ι:=ι) hDK hl i e k s κ
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [h,edge_cost (ι:=ι) hl i r b (39+κ) K hK,eventually_ge_atTop 168]
    with x h hw hx
  intro hP R hR hU hL U f g arm hs hb hsize hmass col a ha
  have hfull := h R hR hU U f g arm hs hb hsize col a ha
  have he := hw hP R hL U (fun t => conv (g t) (arm t)) f hmass
  have ht := add_le_add (add_le_add hfull (he false col a ha)) (he true col a ha)
  refine le_trans ?_ (ht.trans_eq (by ring))
  simp only [←sum_add_distrib,←mul_add]
  exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (joined_charge i U (fun t => conv (g t) (arm t)) f hx hR q a)
    (by unfold PreX.weight; positivity)

#print axioms joined_cost
#print axioms all_keys
end PrimeGap37.PreRough
end

