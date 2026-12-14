import Target168GateAuditReceipt
section


/-! target168_gateaudit_price.md §3. Exact lower envelope of the
actual wide profile, retaining all nonnegative two-prime terms. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

open GateAuditSel (q q_pos q_lower)
variable {k : ℕ}

def vbar (z : cube n) : ℝ := 1 - ∑ i, max (1-z i / 0.208) 0
def shape (z : cube n) (D : SetN n) :=
  (-1:ℝ)^D.card * max (1-total z D/0.208) 0
def singles (n : ℕ) : Finset (SetN n) :=
  insert ∅ (univ.map (⟨fun i => {i},Finset.singleton_injective⟩ : Fin n ↪ SetN n))

theorem wide_shape (z : cube n) :
    profile .wide z = ∑ D ∈ (univ : SetN n).powerset, shape z D := rfl

theorem singles_sub (n : ℕ) : singles n ⊆ (univ : SetN n).powerset :=
  fun _ _ => mem_powerset.mpr (subset_univ _)

theorem nonsingle {D : SetN n} (h : D ∉ singles n) : 2 ≤ D.card := by
  have hE : D ≠ ∅ := fun he => h (he.symm ▸ mem_insert_self _ _)
  have h₁ : D.card ≠ 1 := by
    intro hd
    obtain ⟨i,rfl⟩ := card_eq_one.mp hd
    exact h (mem_insert_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
  have h₀ := card_pos.mpr (nonempty_iff_ne_empty.mpr hE)
  omega

theorem singles_shape (z : cube n) : (∑ D ∈ singles n, shape z D) = vbar z := by
  rw [singles,sum_insert (by simp),sum_map]
  simp [shape,total,vbar,sub_eq_add_neg]

theorem pair_shape {z : cube n} (hs : support k z) {D : SetN n}
    (hD : 2 ≤ D.card) (hK : 2*lam k ≥ 0.208) : shape z D = 0 := by
  have hl : 0 ≤ lam k := by linarith
  have h := hK.trans ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast hD : (2:ℝ) ≤ D.card) hl).trans (lower_mass hs D))
  have hm : 1-total z D/0.208 ≤ 0 := sub_nonpos.mpr (by rw [le_div_iff₀ (by norm_num : (0:ℝ)<0.208),one_mul]; exact h)
  rw [shape,max_eq_right hm,mul_zero]

theorem high_shape {z : cube n} (hk : k < 18) (hs : support k z)
    {D : SetN n} (hD : 3 ≤ D.card) : shape z D = 0 := by
  have hh := RoughLabel.index_valid hk
  unfold RoughSchedule.valid at hh
  have hK : 0.208 < 3*lam k := (RoughSchedule.filters hh).2.1
  have hl := (margins hk).low.1.le
  have h := hK.le.trans ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast hD : (3:ℝ) ≤ D.card) hl).trans (lower_mass hs D))
  have hm : 1-total z D/0.208 ≤ 0 := sub_nonpos.mpr (by rw [le_div_iff₀ (by norm_num : (0:ℝ)<0.208),one_mul]; exact h)
  rw [shape,max_eq_right hm,mul_zero]

theorem envelope {z : cube n} (hk : k < 18) (hs : support k z) :
    vbar z ≤ profile .wide z := by
  rw [←singles_shape,wide_shape]
  refine sum_le_sum_of_subset_of_nonneg (singles_sub n) (fun D _ h => ?_)
  have hd := nonsingle h
  by_cases hl : D.card = 2
  · rw [shape,hl]
    norm_num

  rw [high_shape hk hs (by omega)]

theorem envelope_equal {z : cube n} (hs : support k z) (hK : 2*lam k ≥ 0.208) :
    profile .wide z = vbar z := by
  rw [←singles_shape,wide_shape]
  exact (sum_subset (singles_sub n) (fun _ _ h => pair_shape hs (nonsingle h) hK)).symm

theorem charge_exact (k : ℕ) (z : cube n) :
    charge (.inner k k) z = (markA k z)^2 / q (profile .wide z) := by
  rw [charge,kernels,analyticPair]
  simp only [sq,div_eq_mul_inv,one_mul]

theorem charge_upper (hk : k < 18) (z : cube n) {v : ℝ} (hv : 0 ≤ v)
    (hb : v ≤ vbar z) : charge (.inner k k) z ≤ (markA k z)^2 / q v := by
  rw [charge_exact]
  by_cases hs : support k z
  · have h := hb.trans (envelope hk hs)
    refine div_le_div_of_nonneg_left (sq_nonneg _) (q_pos v) ?_
    unfold q
    gcongr
  simp [markA,hs]

theorem charge_fallback (k : ℕ) (z : cube n) :
    charge (.inner k k) z ≤ (markA k z)^2 / 0.004 := by
  rw [charge_exact]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (q_lower _)

#print axioms wide_shape
#print axioms singles_sub
#print axioms nonsingle
#print axioms singles_shape
#print axioms pair_shape
#print axioms high_shape
#print axioms envelope
#print axioms envelope_equal
#print axioms charge_exact
#print axioms charge_upper
#print axioms charge_fallback
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §3. Exact reciprocal vertex
interpolation for the auxiliary quadratic. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

open GateAuditSel (q q_pos)

def logQ (x : ℝ) : ℝ := Real.log (q x)

theorem deriv_logQ (t : ℝ) : HasDerivAt logQ (1.992*t/q t) t := by
  have h : HasDerivAt q (1.992*t) t := by
    have h' := (((hasDerivAt_id' t).pow 2).const_mul (0.996:ℝ)).add_const (0.004:ℝ)
    convert h' using 1
    · rfl
    · norm_num
      ring
  exact h.log (q_pos _).ne'

theorem logQ_concave {c : ℝ} (hc : 0 < c) (h₂ : 0.004 ≤ 0.996*c^2) :
    ConcaveOn ℝ (Set.Ici c) logQ := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici c)
    (fun t _ => (deriv_logQ t).continuousAt.continuousWithinAt)
    (fun t _ => (deriv_logQ t).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  have hx' : c ≤ x := interior_subset hx
  have hy' : c ≤ y := interior_subset hy
  have hp : 0 ≤ 0.996*x*y-0.004 := by
    nlinarith [mul_le_mul hx' hy' hc.le (hc.le.trans hx')]
  rw [(deriv_logQ x).deriv,(deriv_logQ y).deriv,div_le_div_iff₀ (q_pos y) (q_pos x)]
  unfold q
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hp]

variable {r : ℕ} {w : cube r}

theorem log_combine (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {a : cube r} (ha : ∀ i, 0 < a i) :
    (∑ i, w i * Real.log (a i)) ≤ Real.log (∑ i, w i * a i) := by
  simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (p:=a) (fun i _ => h0 i) h1 (fun i _ => ha i)

theorem q_combine (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {v : cube r} {c : ℝ} (hc : 0 < c) (h₂ : 0.004 ≤ 0.996*c^2) (hv : ∀ i, c ≤ v i) :
    (∑ i, w i * Real.log (q (v i))) ≤ Real.log (q (∑ i, w i * v i)) := by
  simpa only [smul_eq_mul,logQ] using (logQ_concave hc h₂).le_map_sum
    (p:=v) (fun i _ => h0 i) h1 (fun i _ => hv i)

theorem log_recip (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {Y : cube r} {y : ℝ} (hY : ∀ i, 0 < Y i) (hy : 0 < y)
    (h : (∑ i, w i * Real.log (Y i)) ≤ Real.log y) :
    y⁻¹ ≤ ∑ i, w i * (Y i)⁻¹ := by
  have ht := convexOn_exp.map_sum_le (p:=fun i => Real.log ((Y i)⁻¹))
    (fun i _ => h0 i) h1 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,Real.exp_log (inv_pos.mpr (hY _))] at ht
  refine le_trans ?_ ht
  simp_rw [Real.log_inv,mul_neg,sum_neg_distrib]
  rw [←Real.exp_log (inv_pos.mpr hy),Real.log_inv]
  exact Real.exp_le_exp.mpr (neg_le_neg h)

def average (w : cube r) (z : Fin r → cube n) : cube n := fun j => ∑ i, w i*z i j

theorem average_pos (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {z : Fin r → cube n} (hz : ∀ i j, 0 < z i j) (j : Fin n) : 0 < average w z j := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    have hh := sum_nonpos (s:=univ) (fun i _ => h i)
    linarith
  exact sum_pos' (fun i _ => mul_nonneg (h0 i) (hz i j).le)
    ⟨i,mem_univ _,mul_pos hi (hz i j)⟩

theorem log_prod_combine (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {z : Fin r → cube n} (hz : ∀ i j, 0 < z i j) :
    (∑ i, w i * Real.log (∏ j, z i j)) ≤ Real.log (∏ j, average w z j) := by
  have hp (i : Fin r) := Real.log_prod (s:=univ) (f:=z i) (fun j _ => (hz i j).ne')
  rw [Real.log_prod (fun j _ => (average_pos h0 h1 hz j).ne')]
  simp_rw [hp,mul_sum]
  rw [sum_comm]
  exact sum_le_sum (fun j _ => log_combine h0 h1 (a:=fun i => z i j) (fun i => hz i j))

theorem reciprocal_interpolant (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {z : Fin r → cube n} (hz : ∀ i j, 0 < z i j)
    {Q : cube r} {B : ℝ} (hQ : ∀ i, 0 < Q i) (hB : 0 < B)
    (h : (∑ i, w i * Real.log (Q i)) ≤ Real.log B) :
    ((∏ j, average w z j) * B)⁻¹ ≤ ∑ i, w i * ((∏ j, z i j) * Q i)⁻¹ := by
  have hp (i : Fin r) : 0 < ∏ j, z i j := Finset.prod_pos (fun j _ => hz i j)
  have ha : 0 < ∏ j, average w z j := Finset.prod_pos (fun j _ => average_pos h0 h1 hz j)
  refine log_recip h0 h1 (Y:=fun i => (∏ j, z i j)*Q i)
    (fun i => mul_pos (hp i) (hQ i)) (mul_pos ha hB) ?_
  rw [Real.log_mul ha.ne' hB.ne']
  simp_rw [Real.log_mul (hp _).ne' (hQ _).ne',mul_add,sum_add_distrib]
  exact add_le_add (log_prod_combine h0 h1 hz) h

#print axioms deriv_logQ
#print axioms logQ_concave
#print axioms log_combine
#print axioms q_combine
#print axioms log_recip
#print axioms average_pos
#print axioms log_prod_combine
#print axioms reciprocal_interpolant
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §3. The true product denominator
with the low and high vertex rules. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

open GateAuditSel (q q_pos)
variable {r k : ℕ} {w : cube r}

theorem average_hinge (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (z : Fin r → cube n) (j : Fin n) :
    max (1-average w z j/0.208) 0 ≤ ∑ i, w i * max (1-z i j/0.208) 0 := by
  apply max_le
  · have h := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (le_max_left (1-z i j/0.208) 0) (h0 i))
    simp_rw [mul_sub,mul_one,←mul_div_assoc,sum_sub_distrib,h1,←sum_div] at h
    exact h
  exact sum_nonneg fun i _ => mul_nonneg (h0 i) (le_max_right _ _)

theorem average_vbar (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {z : Fin r → cube n} {v : cube r} (hv : ∀ i, v i ≤ vbar (z i)) :
    (∑ i, w i * v i) ≤ vbar (average w z) := by
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i) (h0 i))).trans ?_
  simp_rw [vbar,mul_sub,mul_one,sum_sub_distrib,h1,mul_sum]
  rw [sum_comm]
  exact sub_le_sub_left (sum_le_sum (fun j _ => average_hinge h0 h1 z j)) _

theorem average_lower (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {v : cube r} {c : ℝ} (hv : ∀ i, c ≤ v i) : c ≤ ∑ i, w i * v i := by
  have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (hv i) (h0 i))
  rwa [←sum_mul,h1,one_mul] at h

theorem vertex_formula {z : cube n} {B W : ℝ}
    (hp : 0 < ∏ j, z j) (hc : charge (.inner k k) z ≤ (markA k z)^2 / B)
    (hW : ((∏ j, z j)*B)⁻¹ ≤ W) :
    charge (.inner k k) z / (∏ j, z j) ≤ (markA k z)^2 * W := by
  calc
    _ ≤ (markA k z)^2 / B / (∏ j, z j) := div_le_div_of_nonneg_right hc hp.le
    _ = (markA k z)^2 * ((∏ j, z j)*B)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (sq_nonneg _)

theorem true_vertex (hk : k < 18) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {z : Fin r → cube n} (hz : ∀ i j, 0 < z i j) {v : cube r}
    {c : ℝ} (hc : 0 < c) (h₂ : 0.004 ≤ 0.996*c^2)
    (hv : ∀ i, c ≤ v i) (hb : ∀ i, v i ≤ vbar (z i)) :
    charge (.inner k k) (average w z) / (∏ j, average w z j) ≤
      (markA k (average w z))^2 * ∑ i, w i * ((∏ j, z i j) * q (v i))⁻¹ :=
  vertex_formula (Finset.prod_pos (fun j _ => average_pos h0 h1 hz j))
    (charge_upper hk _ (hc.le.trans (average_lower h0 h1 hv)) (average_vbar h0 h1 hb))
    (reciprocal_interpolant h0 h1 hz (Q:=fun i => q (v i))
      (fun _ => q_pos _) (q_pos _) (q_combine h0 h1 hc h₂ hv))

theorem basic_vertex (k : ℕ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {z : Fin r → cube n} (hz : ∀ i j, 0 < z i j) :
    charge (.inner k k) (average w z) / (∏ j, average w z j) ≤
      (markA k (average w z))^2 * ∑ i, w i * ((∏ j, z i j) * 0.004)⁻¹ :=
  vertex_formula (Finset.prod_pos (fun j _ => average_pos h0 h1 hz j))
    (charge_fallback k _) (reciprocal_interpolant h0 h1 hz (Q:=fun _ => 0.004)
      (fun _ => by norm_num) (by norm_num) (by rw [←sum_mul,h1,one_mul]))

#print axioms average_hinge
#print axioms average_vbar
#print axioms average_lower
#print axioms vertex_formula
#print axioms true_vertex
#print axioms basic_vertex
end
end PrimeGap37.GateAuditSpectrum

end
