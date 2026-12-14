import Target168GateAuditSel
import Target168GateAuditShort
section



/-! target168_gateaudit_sel.md §5. The two inner Gram kernels and the
prime atom from the exact joint test. A,B denote the evaluated arithmetic
labels on the same detected integer. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditSel
open PrimeGap37.Helmert
open Box (Owner)
open RoughHilbert (sel rough joint pair liftValue)
open GateAuditOrdinary (cut radius aux)
open Mass (W)
noncomputable section
variable {x w n m : ℕ} {A B ε : ℝ}

def V (x w m : ℕ) := joint w (cut x .wide) (cut x .small) 0.004 m
def U (x w m : ℕ) (A : ℝ) := liftValue w (cut x .wide) (cut x .small) 0.004 m A
def terminal (x w m : ℕ) : ℝ × ℝ :=
  (GateAuditCRT.direction.1 * sel w (cut x .terminal) m,
   GateAuditCRT.direction.2 * sel w (cut x .terminal) m)
def raw (x w m : ℕ) : ℝ × ℝ := (sel w (cut x .wide) m,sel w (cut x .terminal) m)
def model (x m : ℕ) : ℝ × ℝ := (profile .wide x m,profile .terminal x m)
def q (z : ℝ) := 0.996 * z^2 + 0.004
def kernels (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 / q z.1, z.2 * (0.996*z.1 + 0.004) / q z.1)

theorem q_lower (z : ℝ) : 0.004 ≤ q z := le_add_of_nonneg_left (by positivity)
theorem q_pos (z : ℝ) : 0 < q z := lt_of_lt_of_le (by norm_num) (q_lower z)

theorem direction_eq : RoughHilbert.direction 0.004 = GateAuditCRT.direction := by
  unfold RoughHilbert.direction GateAuditCRT.direction
  rw [show (1:ℝ)-0.004 = 0.996 by norm_num]

theorem joint_eq (x w m : ℕ) : V x w m =
    (GateAuditCRT.direction.1 * sel w (cut x .wide) m,
     GateAuditCRT.direction.2 * sel w (cut x .small) m) := by
  rw [V,joint,direction_eq]

theorem atom (hx : 1 < x) (w : ℕ) (hm : Nat.Prime m) (hm' : x ≤ m) :
    V x w m = GateAuditCRT.direction ∧ U x w m 1 = GateAuditCRT.direction ∧
      terminal x w m = GateAuditCRT.direction := by
  have hs (a : GateAuditOrdinary.Arm) : sel w (cut x a) m = 1 :=
    RoughHilbert.rough_unit (GateAuditOrdinary.cut_bounds hx a).1 hm.ne_zero
      (RoughHilbert.prime_rough hm ((GateAuditOrdinary.cut_bounds hx a).2.trans_le hm'))
  have hv : V x w m = GateAuditCRT.direction := by rw [joint_eq,hs,hs,mul_one,mul_one]
  have hd : pair GateAuditCRT.direction GateAuditCRT.direction = 1 := GateAuditCRT.direction_one
  refine ⟨hv,?_,?_⟩
  · unfold U liftValue
    rw [←V]
    simp only [hv,hd,one_mul,div_one]
  rw [terminal,hs,mul_one,mul_one]

theorem norm_eq (hx : 1 < x) (w : ℕ) (hm : many x m) :
    pair (V x w m) (V x w m) = q (raw x w m).1 := by
  rw [V,RoughHilbert.joint_norm (by norm_num) (by norm_num)
    (GateAuditOrdinary.cut_bounds hx .small).1 hm.1.ne' hm.2.2]
  rw [q,raw,show (1:ℝ)-0.004 = 0.996 by norm_num]

theorem back (hx : 1 < x) (w : ℕ) (hm : many x m) (A : ℝ) :
    pair (U x w m A) (V x w m) = A :=
  RoughHilbert.restore (by norm_num) (by norm_num) (GateAuditOrdinary.cut_bounds hx .small).1
    hm.1.ne' (fun _ => hm.2.2)

theorem two (hx : 1 < x) (w : ℕ) (hm : many x m) (A B : ℝ) :
    pair (U x w m A) (U x w m B) = A*B * (kernels (raw x w m)).1 := by
  have h := norm_eq hx w hm
  have hp := (q_pos (raw x w m).1).ne'
  unfold U liftValue
  rw [←V]
  simp only [h,kernels]
  change A*(V x w m).1 / q (raw x w m).1 * (B*(V x w m).1 / q (raw x w m).1) +
      A*(V x w m).2 / q (raw x w m).1 * (B*(V x w m).2 / q (raw x w m).1) =
      A*B*(1/q (raw x w m).1)
  field_simp
  unfold pair at h
  linear_combination A*B*h

theorem mix (hx : 1 < x) (w : ℕ) (hm : many x m) (A : ℝ) :
    pair (U x w m A) (terminal x w m) = A * (kernels (raw x w m)).2 := by
  have h := norm_eq hx w hm
  have hr : sel w (cut x .small) m = 1 :=
    RoughHilbert.rough_unit (GateAuditOrdinary.cut_bounds hx .small).1 hm.1.ne' hm.2.2
  have h1 : GateAuditCRT.direction.1^2 = 0.996 := Real.sq_sqrt (by norm_num)
  have h2 : GateAuditCRT.direction.2^2 = 0.004 := Real.sq_sqrt (by norm_num)
  unfold U liftValue
  rw [←V]
  simp only [h]
  rw [joint_eq,hr,terminal,kernels]
  let z := (raw x w m).1
  let f := (raw x w m).2
  let a := GateAuditCRT.direction.1
  let b := GateAuditCRT.direction.2
  change A*(a*z)/q z * (a*f) + A*(b*1)/q z * (b*f) = A * (f*(0.996*z+0.004)/q z)
  calc
    _ = A * (f*(a^2*z+b^2)/q z) := by ring
    _ = _ := by rw [show a^2=0.996 from h1,show b^2=0.004 from h2]

theorem kernels_cont : Continuous kernels := by
  unfold kernels
  have he : Continuous q := by unfold q; fun_prop
  exact (continuous_const.div (he.comp continuous_fst) (fun _ => (q_pos _).ne')).prodMk
    ((continuous_snd.mul ((continuous_const.mul continuous_fst).add continuous_const)).div
      (he.comp continuous_fst) (fun _ => (q_pos _).ne'))

theorem joint_uniform (K : Finset ℕ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ m, many x m →
      dist (kernels (raw x (W K x) m)) (kernels (model x m)) < ε := by
  let S := Metric.closedBall (0 : ℝ × ℝ) 2049
  have hc : IsCompact S := isCompact_closedBall _ _
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous kernels_cont.continuousOn) ε he
  have hu := lt_min hd (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_gt_atTop 1,card_eventually,sel_uniform K .wide hu,
    sel_uniform K .terminal hu] with x hx hc' hw hf
  intro m hm
  have hδ : dist (raw x (W K x) m) (model x m) < min δ 1 := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨hw m hm,hf m hm⟩
  have h₁ : dist (model x m) 0 ≤ 2048 := by
    rw [Prod.dist_eq,max_le_iff]
    simpa only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,model] using
      And.intro (profile_bound x m .wide hx (hc' m hm))
        (profile_bound x m .terminal hx (hc' m hm))
  refine h _ ?_ _ (Metric.mem_closedBall.mpr (h₁.trans (by norm_num))) (lt_min_iff.mp hδ).1
  apply Metric.mem_closedBall.mpr
  exact (dist_triangle _ (model x m) _).trans
    ((add_le_add (lt_min_iff.mp hδ).2.le h₁).trans (by norm_num))

theorem mixed_uniform (K : Finset ℕ) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ m, many x m → ∀ A B : ℝ,
      |pair (U x (W K x) m A) (U x (W K x) m B) - A*B * (kernels (model x m)).1| ≤
        |A*B| * ε ∧
      |pair (U x (W K x) m A) (terminal x (W K x) m) - A * (kernels (model x m)).2| ≤
        |A| * ε := by
  filter_upwards [eventually_gt_atTop 1,joint_uniform K he] with x hx hj
  intro m hm A B
  have h := hj m hm
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at h
  rw [two hx _ hm,mix hx _ hm,←mul_sub,←mul_sub,abs_mul,abs_mul A (_ - _)]
  exact ⟨mul_le_mul_of_nonneg_left h.1.le (abs_nonneg _),
    mul_le_mul_of_nonneg_left h.2.le (abs_nonneg _)⟩

#print axioms q_lower
#print axioms q_pos
#print axioms direction_eq
#print axioms joint_eq
#print axioms atom
#print axioms norm_eq
#print axioms back
#print axioms two
#print axioms mix
#print axioms kernels_cont
#print axioms joint_uniform
#print axioms mixed_uniform
end
end PrimeGap37.GateAuditSel

end
section


/-! target168_gateaudit_sel.md §5. Absolute integrated transfer for the
true masked rows, uniformly for either coordinate of the joint test. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditSel
open PrimeGap37.Helmert
open Box (Owner)
open Mass (W)
open Harmonic (Pscale shift)
open GateAuditCRT (masked legValue Slot)
open GateAuditWindow (short gram gram_limit)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut)
open RoughHilbert (rough)
noncomputable section
variable {x w n m : ℕ} {ε : ℝ}

def smallSlot (j : ℕ) : Slot := ⟨j,true,.small⟩
def row (t : Trial) (i : Owner) (j x w n : ℕ) := masked t i (smallSlot j) x w n
def region (i : Owner) (x w b : ℕ) :=
  (short x w b).filter fun n => rough (cut x .small) (n+shift i)

def discrepancy (t : Trial) (i : Owner) (j k x w b : ℕ) :=
  (∑ n ∈ region i x w b, |row t i j x w n * row t i k x w n| *
    dist (kernels (raw x w (n+shift i))) (kernels (model x (n+shift i)))) / Pscale x w

theorem small_ok (j : ℕ) : GateAuditCRT.allowed (smallSlot j).leg := by
  simp [GateAuditCRT.allowed,GateAuditCRT.Slot.leg,smallSlot]

theorem region_many (hx : 168 ≤ x) (i : Owner) (b : ℕ) (hn : n ∈ region i x w b) :
    many x (n+shift i) := by
  obtain ⟨hh,hr⟩ := mem_filter.mp hn
  have hm := mem_Ico.mp (mem_filter.mp (GateAuditWindow.short_sub x w b (by omega) hh)).1
  exact shifted_many hx i hm.1 hm.2 hr

theorem row_eq (t : Trial) (i : Owner) (j w : ℕ) (hx : 1 < x) (hm : many x (n+shift i)) :
    row t i j x w n = legValue t i (smallSlot j) x w n := by
  have hr : RoughHilbert.sel w (cut x .small) (n+shift i) = 1 :=
    RoughHilbert.rough_unit (GateAuditOrdinary.cut_bounds hx .small).1 hm.1.ne' hm.2.2
  rw [row,legValue,←same_sel,show (smallSlot j).a = .small from rfl,hr,mul_one]

theorem discrepancy_bound (t : Trial) (i : Owner) (j k b : ℕ) (hx : 168 ≤ x) (hw : 0 < w)
    (he : 0 < ε) (h : ∀ m, many x m → dist (kernels (raw x w m)) (kernels (model x m)) < ε) :
    |discrepancy t i j k x w b| ≤
      (gram t i (smallSlot j) (smallSlot j) x w b +
       gram t i (smallSlot k) (smallSlot k) x w b) * ε := by
  have hx' : 1 < x := by omega
  have hp := Harmonic.Pscale_pos hx' hw
  rw [discrepancy,abs_of_nonneg (by positivity),gram,gram,←add_div,div_mul_eq_mul_div,
    ←sum_add_distrib,sum_mul]
  refine div_le_div_of_nonneg_right ?_ hp.le
  refine le_trans (sum_le_sum (s:=region i x w b) (f:=fun n =>
      |row t i j x w n * row t i k x w n| *
        dist (kernels (raw x w (n+shift i))) (kernels (model x (n+shift i))))
    (g:=fun n => (legValue t i (smallSlot j) x w n * legValue t i (smallSlot j) x w n +
      legValue t i (smallSlot k) x w n * legValue t i (smallSlot k) x w n) * ε) ?_) ?_
  · intro n hn
    have hm := region_many hx i b hn
    rw [row_eq t i j w hx' hm,row_eq t i k w hx' hm]
    refine mul_le_mul ?_ (h _ hm).le dist_nonneg ?_
    · have hab (a b : ℝ) : |a*b| ≤ a*a+b*b := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]
      exact hab _ _
    · rw [←sq,←sq]
      positivity
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro n _ _
    rw [←sq,←sq]
    positivity

theorem discrepancy_limit (s : Spec m) (i : Owner) (j k : ℕ) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => discrepancy s.t i j k x (W K x) (b x)) atTop (𝓝 0) := by
  have hg (a : ℕ) := gram_limit s i (smallSlot a) (smallSlot a) (small_ok _) (small_ok _) K b
  let T := GateAuditCRT.target s i (smallSlot j) (smallSlot j) +
    GateAuditCRT.target s i (smallSlot k) (smallSlot k)
  let L := |T| + 1
  have hL : 0 < L := by unfold L; positivity
  have ht : T < L := (le_abs_self T).trans_lt (lt_add_one _)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd := div_pos he hL
  filter_upwards [eventually_ge_atTop 168,joint_uniform K hd,
    ((hg j).add (hg k)).eventually (gt_mem_nhds ht)] with x hx hu hc
  rw [Real.dist_eq,sub_zero]
  refine (discrepancy_bound s.t i j k (b x) hx (Mass.W_positive K x) hd hu).trans_lt ?_
  exact (mul_lt_mul_of_pos_right hc hd).trans_eq (mul_div_cancel₀ ε hL.ne')

#print axioms small_ok
#print axioms region_many
#print axioms row_eq
#print axioms discrepancy_bound
#print axioms discrepancy_limit
end
end PrimeGap37.GateAuditSel

end
