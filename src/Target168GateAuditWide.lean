import Target168GateAuditIntegers
section


/-! target168_gateaudit_price.md §13. Actual high singleton cuts.
The final three rows have all three cut-dependent coefficients zero. -/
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

abbrev Flag (n : ℕ) := Fin n → Bool
def reads (T : ℝ) (z : cube n) (J : Flag n) := ∀ i, z i < T ↔ J i = true
def readsCut (k : ℕ) (z : cube n) (K : Flag n) := k ≤ 14 → reads (edge k) z K
def line1 (k : ℕ) (b : Bool) (x : ℝ) :=
  coeff k 0 + 5*coeff k 1*(x-0.3) +
    if b then coeff k 3 else 5*coeff k 2*(x-edge k)
def flagged (K : Flag n) (U : SetN n) : Bool :=
  decide (U.card = 1 ∧ ∃ i ∈ U, K i = true)

variable {k : ℕ} {z : cube n} {K : Flag n}

set_option maxHeartbeats 1400000 in
theorem high_thin (hl : 6 ≤ k) (hk : k ≤ 14) : edge k ≤ 2 * lam k := by
  interval_cases k <;> norm_num [edge,lam,a,u,RoughSchedule.read,RoughSchedule.grid]

set_option maxHeartbeats 1000000 in
theorem high_tail (hk : k < 18) (hh : 14 < k) :
    coeff k 2 = 0 ∧ coeff k 3 = 0 ∧ coeff k 4 = 0 := by
  interval_cases k <;> norm_num [coeff,RoughLabel.high]

theorem line1_exact (hl : 6 ≤ k) (hk : k < 18) (hb : readsCut k z K) (i : Fin n) :
    RoughLabel.single k (z i) = line1 k (K i) (z i) := by
  rw [RoughLabel.single,ite_eq_right (by omega : ¬k ≤ 5),line1]
  by_cases ha : k ≤ 14
  · by_cases hp : z i < edge k
    · rw [max_eq_right (sub_nonpos.mpr hp.le),ite_eq_left hp,ite_eq_left ((hb ha i).mp hp)]
      ring
    rw [max_eq_left (sub_nonneg.mpr (not_lt.mp hp)),ite_eq_right hp,
      ite_eq_right (mt (hb ha i).mpr hp),add_zero]
  obtain ⟨he,hf,_⟩ := high_tail hk (by omega)
  simp [he,hf]

theorem cut_singleton (hl : 6 ≤ k) (hk : k ≤ 14)
    (hs : support k z) (hb : readsCut k z K) {U : SetN n} (hu : U.Nonempty) :
    total z U < edge k ↔ flagged K U = true := by
  simp only [flagged,decide_eq_true_eq]
  have hx : 1 ≤ U.card := card_pos.mpr hu
  by_cases hr : U.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hr
    simp [total,hb hk i]
  have hp := (margins (by omega : k < 18)).low.1
  have hc : (2:ℝ) ≤ U.card := by exact_mod_cast (show 2 ≤ U.card by omega)
  have hm : edge k ≤ total z U := (high_thin hl hk).trans
    ((mul_le_mul_of_nonneg_right hc hp.le).trans (lower_mass hs U))
  simp [hr,not_lt.mpr hm]

theorem line1_average (k : ℕ) (b : Bool) (z : vertices n)
    (y : cube n) (j : Fin (n+1)) :
    line1 k b (average (finish y) z j) =
      ∑ i, finish y i * line1 k b (z i j) := by
  let c : ℝ := 5*coeff k 1 + (if b then 0 else 5*coeff k 2)
  have he (x : ℝ) : line1 k b x = line1 k b 0 + c*x := by
    unfold c line1
    split <;> ring
  rw [he (average (finish y) z j),average]
  have hr (i : Fin (n+1)) : finish y i * line1 k b (z i j) =
      finish y i * line1 k b 0 + c * (finish y i * z i j) := by
    rw [he (z i j)]
    ring
  simp only [hr,sum_add_distrib,←sum_mul,←mul_sum,finish_sum,one_mul]

#print axioms high_thin
#print axioms high_tail
#print axioms line1_exact
#print axioms cut_singleton
#print axioms line1_average
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §13. Exact integer R count and the
single-counted U numerator, still on the original high rows. -/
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

def rawHigh (k r : ℕ) : ℤ := (RoughLabel.high[k-6]!)[r]!
def flagU (M : Mask n) (J : Flag n) (D : SetN n) : Bool :=
  decide (2 ≤ D.card ∧ D.card ≤ 5 ∧ ∃ i ∈ D, J i = true ∧ M (D.erase i) = true)
def unitU (k : ℕ) (M : Mask n) (J : Flag n) (D : SetN n) : ℤ :=
  if M D then 0 else if flagU M J D then rawHigh k (D.card+3) else 0
def unitR (k : ℕ) (M : Mask n) (K : Flag n) (U V W : SetN n) : ℤ :=
  if k ≤ 14 then
    if U.Nonempty ∧ V.Nonempty ∧ W.Nonempty ∧ M U = true ∧ M V = true ∧ M W = true ∧
        (flagged K U = true ∨ flagged K V = true ∨ flagged K W = true)
    then 1 else 0
  else 0
def highU (k : ℕ) (M : Mask n) (J : Flag n) :=
  ∑ D ∈ (univ : SetN n).powerset, unitU k M J D
def highR (k : ℕ) (M : Mask n) (K : Flag n) :=
  ∑ U ∈ (univ : SetN n).powerset, ∑ V ∈ (univ \ U).powerset,
    unitR k M K U V ((univ \ U) \ V)
def incUnit (M : Mask n) (D : SetN n) (i : Fin n) : ℤ :=
  if i ∈ D then -inversionUnit M D else 0
def highInc (M : Mask n) (i : Fin n) :=
  ∑ D ∈ (univ : SetN n).powerset, incUnit M D i

variable {k : ℕ} {z : cube n} {M : Mask n} {J K : Flag n}

theorem tag_flag (h : fits k z M) (hj : reads (zeta k) z J) (D : SetN n) :
    (2 ≤ D.card ∧ D.card ≤ 5 ∧ removable k z D) ↔ flagU M J D = true := by
  unfold fits at h
  unfold reads at hj
  simp only [flagU,decide_eq_true_eq,removable,h,hj]

theorem colour_flag (hl : 6 ≤ k) (hk : k ≤ 14)
    (hs : support k z) (h : fits k z M) (hb : readsCut k z K) (U V W : SetN n) :
    admissible k z U V W ↔ U.Nonempty ∧ V.Nonempty ∧ W.Nonempty ∧
      M U = true ∧ M V = true ∧ M W = true ∧
      (flagged K U = true ∨ flagged K V = true ∨ flagged K W = true) := by
  by_cases hu : U.Nonempty
  · by_cases hv : V.Nonempty
    · by_cases hw : W.Nonempty
      · unfold fits at h
        simp only [admissible,h,min_lt_iff,cut_singleton hl hk hs hb hu,
          cut_singleton hl hk hs hb hv,cut_singleton hl hk hs hb hw,
          show ¬k ≤ 5 by omega,false_or]
      simp [admissible,hw]
    simp [admissible,hv]
  simp [admissible,hu]

theorem colour_digit (hl : 6 ≤ k) (hk : k < 18)
    (hs : support k z) (h : fits k z M) (hb : readsCut k z K) (U V W : SetN n) :
    colour k z U V W = (unitR k M K U V W:ℝ) * (coeff k 4/6) := by
  rw [colour,ite_eq_right (by omega : ¬k ≤ 5),unitR]
  by_cases ha : k ≤ 14
  · rw [ite_eq_left ha,propext (colour_flag hl ha hs h hb U V W)]
    split <;> simp
  simp [ha,(high_tail hk (by omega)).2.2]

theorem colour_count (hl : 6 ≤ k) (hk : k < 18)
    (hs : support k z) (h : fits k z M) (hb : readsCut k z K) :
    three k z univ = (highR k M K:ℝ) * (coeff k 4/6) := by
  simp only [three,highR,colour_digit hl hk hs h hb,Int.cast_sum,sum_mul]

theorem colour_skipped (hk : 14 < k) (M : Mask n) (K : Flag n) : highR k M K = 0 := by
  simp [highR,unitR,not_le.mpr hk]

#print axioms tag_flag
#print axioms colour_flag
#print axioms colour_digit
#print axioms colour_count
#print axioms colour_skipped
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §13. Recover each original high
coefficient from C, U, R and the singleton incidence vector. -/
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

variable {k : ℕ} {z : cube n} {M : Mask n} {J K : Flag n}

theorem inc_total (k : ℕ) (M : Mask n) (z : cube n) (D : SetN n) :
    (∑ i, (incUnit M D i:ℝ) * RoughLabel.single k (z i)) =
    -(inversionUnit M D:ℝ) * ∑ i ∈ D, RoughLabel.single k (z i) := by
  simp only [incUnit,Int.cast_ite,Int.cast_zero,Int.cast_neg,ite_mul,zero_mul]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

theorem high_point (hl : 6 ≤ k) (h : fits k z M) (hj : reads (zeta k) z J) (D : SetN n) :
    (if small k z D then inversion k z D else mark k z D) =
      (inversionUnit M D:ℝ) + (unitU k M J D:ℝ)/1000 +
        ∑ i, (incUnit M D i:ℝ) * RoughLabel.single k (z i) := by
  rw [inc_total]
  by_cases hd : M D = true
  · rw [ite_eq_left ((h D).mpr hd),inversionUnit,ite_eq_left hd,unitU,ite_eq_left hd,inversion]
    push_cast
    ring
  rw [ite_eq_right (mt (h D).mp hd),inversionUnit,ite_eq_right hd,unitU,
    ite_eq_right hd,mark,ite_eq_right (by omega : ¬k ≤ 5)]
  by_cases he : flagU M J D = true
  · rw [ite_eq_left he,ite_eq_left ((tag_flag h hj D).mpr he)]
    simp [coeff,rawHigh]
  rw [ite_eq_right he,ite_eq_right (mt (tag_flag h hj D).mp he)]
  simp

def basePrice (k : ℕ) (M : Mask n) (J K : Flag n) :=
  (lowC M:ℝ) + (highU k M J:ℝ)/1000 + (highR k M K:ℝ)*(coeff k 4/6)
def highLine (k : ℕ) (M : Mask n) (J K : Flag n) (z : cube n) :=
  basePrice k M J K + ∑ i, (highInc M i:ℝ) * line1 k (K i) (z i)

theorem high_full (hl : 6 ≤ k) (hk : k < 18) (hs : support k z) (h : fits k z M)
    (hj : reads (zeta k) z J) (hb : readsCut k z K) :
    full k z univ = highLine k M J K z := by
  rw [full,colour_count hl hk hs h hb]
  simp only [high_point hl h hj,line1_exact hl hk hb,sum_add_distrib,←sum_div]
  rw [sum_comm (s:=(univ : SetN n).powerset) (t:=univ)]
  unfold highLine basePrice lowC highU highInc
  simp only [Int.cast_sum,sum_mul]
  ring

theorem high_line_track (k : ℕ) (M : Mask (n+1)) (J K : Flag (n+1))
    (z : vertices n) (y : cube n) :
    highLine k M J K (average (finish y) z) =
    height (fun i => highLine k M J K (z i)) y := by
  have hx : (∑ i, finish y i * basePrice k M J K) = basePrice k M J K := by
    rw [←sum_mul,finish_sum,one_mul]
  simp only [highLine,height,line1_average,mul_add,sum_add_distrib,hx,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  ring

theorem high_tracks (hl : 6 ≤ k) (hk : k < 18) {y : vertices n} (hy : normalized y)
    {D : Set (cube n)} (M : Mask (n+1)) (J K : Flag (n+1))
    (hg : ∀ x ∈ D, densityKK k x ≠ 0 →
      fits k (finish x) M ∧ reads (zeta k) (finish x) J ∧ readsCut k (finish x) K) :
    tracks k D y (fun i => highLine k M J K (y i)) := by
  intro x _ hx hn
  obtain ⟨h,hj,hb⟩ := hg _ hx hn
  rw [markA,ite_eq_left (kk_actual hn),high_full hl hk (kk_actual hn).2.2 h hj hb,
    finish_chart hy,high_line_track]

theorem pair_tracks (hl : 6 ≤ k) (hk : k < 18) {y : vertices 1} (hy : normalized y)
    {D : Set (cube 1)} (K : Flag 2)
    (hg : ∀ x ∈ D, densityKK k x ≠ 0 → x ∈ ascending 1 ∧ readsCut k (finish x) K) :
    tracks k D y (fun i => line1 k (K 0) (y i 0)) := by
  intro x _ hx hn
  obtain ⟨ho,hb⟩ := hg _ hx hn
  rw [(sorted_pair hn ho).2.2,line1_exact hl hk hb,finish_chart hy,line1_average]
  rfl

#print axioms inc_total
#print axioms high_point
#print axioms high_full
#print axioms high_line_track
#print axioms high_tracks
#print axioms pair_tracks
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §§10–11. The actual high reciprocal:
a common positive lower height or a common fallback for the whole leaf. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

variable {P d : ℤ} {Z : intRows (n+1)}

def strongCut (d : ℤ) (Z : intRows n) :=
  ∀ i, 0 < vNumer d (Z i) ∧ scaleBase d ^ 2 ≤ 249 * vNumer d (Z i) ^ 2

instance strongCutDec (d : ℤ) (Z : intRows n) : Decidable (strongCut d Z) := by
  unfold strongCut
  infer_instance

def flatPrice (P d : ℤ) (z : digs n) : ℤ :=
  (P * (250*d^n)) / (∏ j, z j) + 1
def adaptivePrice (P d : ℤ) (Z : intRows n) : digs n :=
  if strongCut d Z then fun i => roundedVertex P d (Z i)
  else fun i => flatPrice P d (Z i)

theorem strong_valid {z : digs n} (hd : 0 < d) (h : 0 < vNumer d z)
    (hc : scaleBase d ^ 2 ≤ 249 * vNumer d z ^ 2) :
    0 < vbar (scaleVec d z) ∧ 0.004 ≤ 0.996 * vbar (scaleVec d z)^2 := by
  have hp : 0 < (scaleBase d:ℝ) := by unfold scaleBase; positivity
  rw [vNumer_eq hd]
  refine ⟨div_pos (by exact_mod_cast h) hp,?_⟩
  have he : (scaleBase d:ℝ)^2 ≤ 249*(vNumer d z:ℝ)^2 := by exact_mod_cast hc
  field_simp
  linarith

theorem strong_legal (hd : 0 < d) (h : strongCut d Z) :
    legalChord (scaleRows d Z) (chord (scaleRows d Z) (fun i => vbar (scaleVec d (Z i)))) := by
  let v : cube (n+1) := fun i => vbar (scaleVec d (Z i))
  obtain ⟨i,_,hi⟩ := exists_min_image univ v univ_nonempty
  obtain ⟨hp,hq⟩ := strong_valid hd (h i).1 (h i).2
  exact Or.inr ⟨v,v i,hp,hq,fun j => hi j (mem_univ _),fun _ => le_rfl,rfl⟩

theorem flat_valid (hp : 0 < P) (_hd : 0 < d) {z : digs n} (hz : ∀ j, 0 < z j) :
    ((∏ j, scaleVec d z j) * 0.004)⁻¹ ≤ (flatPrice P d z:ℝ)/P := by
  have he : ((∏ j, scaleVec d z j) * 0.004)⁻¹ =
      ((250*d^n:ℤ):ℝ) / ((∏ j, z j:ℤ):ℝ) := by
    simp only [scaleVec,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
      Int.cast_mul,Int.cast_ofNat,Int.cast_prod,Int.cast_pow]
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    ring
  rw [he,le_div_iff₀ (by exact_mod_cast hp : 0 < (P:ℝ))]
  have h := rounded_ratio (p:=P * (250*d^n)) (Finset.prod_pos (s:=univ) (fun j _ => hz j))
  rw [Int.cast_mul,mul_div_assoc,mul_comm] at h
  exact h

theorem adaptive_leaf (hp : 0 < P) (hd : 0 < d) (hz : ∀ i j, 0 < Z i j) (h : cube (n+1)) :
    Chopped (scaleRows d Z) h (cubicCost h (scaleVec P (adaptivePrice P d Z))) := by
  have he : ∀ i j, 0 < scaleRows d Z i j :=
    fun i j => div_pos (by exact_mod_cast hz i j) (by exact_mod_cast hd)
  rw [adaptivePrice]
  split
  · rename_i hs
    exact cost_chord h he (strong_legal hd hs) (fun i => rounded_cost hp hd (hz i))
  exact cost_chord h he (Or.inl rfl) (fun i => flat_valid hp hd (hz i))

theorem wide_integer_leaf (hp : 0 < P) (hd : 0 < d) (hz : ∀ i j, 0 < Z i j)
    (A : digs (n+1)) (e : ℤ) :
    Chopped (scaleRows d Z) (scaleVec e A)
      ((cubicNumer A (adaptivePrice P d Z):ℝ) / cubicDenom (n+1) P e) := by
  rw [←cubic_int]
  exact adaptive_leaf hp hd hz _

#print axioms strong_valid
#print axioms strong_legal
#print axioms flat_valid
#print axioms adaptive_leaf
#print axioms wide_integer_leaf
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §11. Actual mixed reciprocal
evaluation, using the same ordered binary splits as high_6. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)

def wideNumer (P : ℤ) {m : ℕ} :
    {depth : ℕ} → MidPlan m depth → ℤ → intRows m → digs m → Option ℤ
  | _, .leaf, d, Z, A =>
      if ∀ i j, 0 < Z i j then some (cubicNumer A (adaptivePrice P d Z)) else none
  | _, .node i j l r, d, Z, A =>
      if i = j then none else mergeCost
        (wideNumer P l (2*d) (splitRows Z i j) (splitInt A i j))
        (wideNumer P r (2*d) (splitRows Z j i) (splitInt A j i))

theorem run_wide {depth : ℕ} {P d e c : ℤ} {A : digs (n+1)} {Z : intRows (n+1)}
    (hp : 0 < P) (hd : 0 < d) {t : MidPlan (n+1) depth}
    (hc : wideNumer P t d Z A = some c) :
    Chopped (scaleRows d Z) (scaleVec e A) ((c:ℝ)/treeDenom (n+1) depth P e) := by
  induction t generalizing d Z A c e with
  | leaf =>
    rw [wideNumer] at hc
    split at hc
    · rename_i h
      obtain rfl := Option.some.inj hc
      rw [tree_den_zero]
      exact wide_integer_leaf hp hd h A e
    contradiction
  | @node q i j l r ihl ihr =>
    rw [wideNumer] at hc
    split at hc
    · contradiction
    rename_i h
    obtain ⟨u,v,hl,hr,rfl⟩ := mergeSome hc
    have hl' := ihl (e:=2*e) (by positivity) hl
    have hr' := ihr (e:=2*e) (by positivity) hr
    rw [scale_split,rows_split] at hl' hr'
    exact Chopped.split h hl' hr' (tree_mean _ _ _ _ _ _).le

theorem price_wide {depth k : ℕ} {P d e c : ℤ} {A : digs (n+1)} {Z : intRows (n+1)}
    {D : Set (cube n)} (hk : k < 18) (hf : FiniteKK k n) (hD : MeasurableSet D)
    (hp : 0 < P) (hd : 0 < d) {t : MidPlan (n+1) depth}
    (hc : wideNumer P t d Z A = some c)
    (hn : normalized (scaleRows d Z)) (hh : tracks k D (scaleRows d Z) (scaleVec e A)) :
    sheet k (shell (scaleRows d Z) ∩ D) ≤
      jac (scaleRows d Z) * (normVol n * ((c:ℝ)/treeDenom (n+1) depth P e)) :=
  price_tree hk hf hD (run_wide hp hd hc) hn hh

#print axioms run_wide
#print axioms price_wide
end
end PrimeGap37.GateAuditSpectrum

end
