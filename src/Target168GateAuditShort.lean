import Target168GateAuditCauchy
import Target168GateAuditPrice
section


/-! target168_gateaudit_sel.md §4. Fixed endpoint loss from the original
half-open interval to the actual short window shared by all 37 owners. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditWindow
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (Roots wheel BR Bx Pscale Dscale)
open Mass (W fullMass)
open GateAuditOrdinary (Trial)
open GateAuditCRT (Leg coeff allowed actual normOne Entry Slot)
noncomputable section
variable {x w b n m : ℕ} {i : Owner}

def short (x w b : ℕ) : Finset ℕ :=
  (Icc x (2*x-168)).filter fun n => n ≡ b [MOD w]

theorem short_sub (x w b : ℕ) (hx : 1 < x) : short x w b ⊆ wheel x w b := by
  intro n hn
  obtain ⟨h,hb⟩ := mem_filter.mp hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1,by omega⟩,hb⟩

theorem lost_card (x w b : ℕ) : (wheel x w b \ short x w b).card ≤ 167 := by
  have hs : wheel x w b \ short x w b ⊆ Ioo (2*x-168) (2*x) := by
    intro n hn
    obtain ⟨hm,hn'⟩ := mem_sdiff.mp hn
    obtain ⟨h,hb⟩ := mem_filter.mp hm
    obtain ⟨hl,hr⟩ := mem_Ico.mp h
    exact mem_Ioo.mpr ⟨lt_of_not_ge fun ht => hn' (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hl,ht⟩,hb⟩),hr⟩
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Ioo]
  omega

theorem contrast_bound (p n : ℕ) (i : Owner) (hp : Nat.Prime p) :
    |Harmonic.contrast p n i| ≤ 1 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hd : (0:ℝ) < p-1 := by linarith
  rw [Harmonic.contrast,abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul,abs_le]
  split_ifs <;> constructor <;> linarith

theorem point_bound (n : ℕ) (r : Roots x) : |Harmonic.full n r| ≤ 1 := by
  rw [Harmonic.full,abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
  rw [Harmonic.localProduct,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _)
    (fun p h => contrast_bound p n j (Nat.prime_of_mem_primeFactors h))

theorem eval_bound (t : Trial) (i : Owner) {l : Leg} (hl : allowed l)
    (hx : 1 < x) (w n : ℕ) :
    |GateAuditCRT.eval t i l x w n| ≤ normOne t i l x w := by
  rw [GateAuditCRT.expansion t i hl hx,normOne]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [GateAuditCRT.pointwise,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (point_bound n _)

def actualShort (t : Trial) (i : Owner) (l l' : Leg) (x w b : ℕ) : ℝ :=
  ∑ n ∈ short x w b, GateAuditCRT.eval t i l x w n * GateAuditCRT.eval t i l' x w n

theorem interval (t : Trial) (i : Owner) {l l' : Leg} (hl : allowed l) (hl' : allowed l')
    (hx : 1 < x) (w b : ℕ) :
    |actual t i l l' x w b - actualShort t i l l' x w b| ≤
      167 * (normOne t i l x w * normOne t i l' x w) := by
  have h1 : 0 ≤ normOne t i l x w := sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ normOne t i l' x w := sum_nonneg fun _ _ => abs_nonneg _
  rw [actual,actualShort,←sum_sdiff_eq_sub (short_sub _ _ _ hx)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ wheel x w b \ short x w b, normOne t i l x w * normOne t i l' x w := by
      refine sum_le_sum fun n _ => ?_
      rw [abs_mul]
      exact mul_le_mul (eval_bound t i hl hx w n) (eval_bound t i hl' hx w n) (abs_nonneg _) h1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast lost_card x w b) (mul_nonneg h1 h2)

theorem fullMass_one (hx : 1 < x) (w : ℕ) : 1 ≤ fullMass x w := by
  have h : 1 ∈ Mass.Q x w := (Mass.Q_small hx hx).mpr ⟨squarefree_one,Nat.coprime_one_left _⟩
  rw [Period.mass_eq]
  simpa using (single_le_sum (f:=fun n : ℕ => (n.totient:ℝ)⁻¹)
    (fun _ _ => by positivity) h)

theorem normalized_le (t : Trial) (i : Owner) {l l' : Leg} (hl : allowed l)
    (hl' : allowed l') (b : ℕ) (hx : 1 < x) (hw : 0 < w)
    (hw' : (w:ℝ) ≤ Real.log x) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ r : Roots x, |coeff t i w r l| ≤ C)
    (hf' : ∀ r : Roots x, |coeff t i w r l'| ≤ C) :
    |actual t i l l' x w b - actualShort t i l l' x w b| / Pscale x w ≤
      167 * Interval.envelope x w C := by
  have hn : 0 ≤ normOne t i l' x w := sum_nonneg fun _ _ => abs_nonneg _
  have hm : 0 ≤ normOne t i l x w := sum_nonneg fun _ _ => abs_nonneg _
  have h₀ := mul_le_mul (GateAuditCRT.normOne_bound t i l hx hw hc hf)
    (GateAuditCRT.normOne_bound t i l' hx hw hc hf') hn
    (hm.trans (GateAuditCRT.normOne_bound t i l hx hw hc hf))
  rw [←sq] at h₀
  have h₁ := (interval t i hl hl' hx w b).trans
    (mul_le_mul_of_nonneg_left (h₀.trans (le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ (n:=8) (fullMass_one hx w)))) (by norm_num))
  refine (div_le_div_of_nonneg_right h₁ (Harmonic.Pscale_pos hx hw).le).trans ?_
  rw [mul_div_assoc,Interval.normalized hx hw,Interval.envelope]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
    (by positivity)
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  rw [show (Real.log x)^46 = Real.log x * (Real.log x)^45 by exact pow_succ' _ 45]
  exact mul_le_mul hw' (pow_le_pow_left₀ (Harmonic.Bx_pos hx hw).le (Interval.B_log hx hw) _)
    (pow_nonneg (Harmonic.Bx_pos hx hw).le _) hlog.le

theorem difference (t : Trial) (i : Owner) {l l' : Leg} (hl : allowed l)
    (hl' : allowed l') (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ =>
      actual t i l l' x (W K x) (b x) / Pscale x (W K x) -
      actualShort t i l l' x (W K x) (b x) / Pscale x (W K x)) atTop (𝓝 0) := by
  obtain ⟨C,hc,hf⟩ := GateAuditCRT.both_bound t i l l' K
  have ht := (Interval.envelope_zero K C).const_mul 167
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 1,Interval.W_log K,hf] with x hx hw hg
  have hw' := Mass.W_positive K x
  rw [Function.comp_apply,←sub_div,abs_div,abs_of_pos (Harmonic.Pscale_pos hx hw')]
  exact normalized_le t i hl hl' (b x) hx hw' hw hc hg.1 hg.2

#print axioms short_sub
#print axioms lost_card
#print axioms contrast_bound
#print axioms point_bound
#print axioms eval_bound
#print axioms interval
#print axioms fullMass_one
#print axioms normalized_le
#print axioms difference
end
end PrimeGap37.GateAuditWindow

end
section


/-! target168_gateaudit_sel.md §4. Transfer each true ordinary Gram
entry, including the signed terminal versus outer terms, to the short window. -/
open Filter Finset
open scoped Classical Topology
namespace PrimeGap37.GateAuditWindow
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (Pscale Dscale)
open Mass (W)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial sieve)
open GateAuditCRT (Leg Slot allowed legValue vector Frame dot inside cost)
noncomputable section
variable {x w m : ℕ}

def shortDen (t : Trial) (x w b : ℕ) :=
  (∑ n ∈ short x w b, sieve t x w n ^ 2) / Dscale x w

theorem den_limit (s : Spec m) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => shortDen s.t x (W K x) (b x)) atTop
      (𝓝 ((Bridge.rho^37)⁻¹ * GateAuditLimit.physicalI s)) := by
  have h := (GateAuditCRT.trueDen_limit s K b).sub
    ((difference s.t 0 (l:=.original) (l':=.original) trivial trivial K b).const_mul Bridge.rho)
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hw := Mass.W_positive K x
  have hr := Mass.rho_positive
  have he (r : ℝ) : Bridge.rho * (r / Pscale x (W K x)) = r / Dscale x (W K x) := by
    rw [Harmonic.relative_scale hx hw,div_mul_eq_div_div_swap,mul_div_cancel₀ _ hr.ne']
  rw [GateAuditCRT.den_eq,mul_sub,he,he,sub_sub_cancel]
  simp only [shortDen,actualShort,GateAuditCRT.eval,GateAuditCRT.coeff,sieve,pow_two]

def gram (t : Trial) (i : Owner) (u v : Slot) (x w b : ℕ) :=
  (∑ n ∈ short x w b, legValue t i u x w n * legValue t i v x w n) / Pscale x w

theorem gram_limit (s : Spec m) (i : Owner) (u v : Slot)
    (hu : allowed u.leg) (hv : allowed v.leg) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => gram s.t i u v x (W K x) (b x)) atTop
      (𝓝 (GateAuditCRT.target s i u v)) := by
  have h := (GateAuditCRT.trueGram_limit s i u v hu hv K b).sub (difference s.t i hu hv K b)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  simp only [GateAuditCRT.trueGram,GateAuditCRT.actual,actualShort,gram,
    GateAuditCRT.eval_leg s.t i _ hx (Mass.W_positive _ _),sub_sub_cancel]

def frameGram (t : Trial) (i : Owner) (f g : Frame) (j k : ℕ) (c d : Bool) (x w b : ℕ) :=
  (∑ n ∈ short x w b, dot (vector t i f j c x w n) (vector t i g k d x w n)) / Pscale x w

theorem frame_eq (t : Trial) (i : Owner) (f g : Frame) (j k : ℕ) (c d : Bool) (x w b : ℕ) :
    frameGram t i f g j k c d x w b =
      0.996 * gram t i ⟨j,c,GateAuditCRT.firstArm f⟩ ⟨k,d,GateAuditCRT.firstArm g⟩ x w b +
      0.004 * gram t i ⟨j,c,GateAuditCRT.secondArm f⟩ ⟨k,d,GateAuditCRT.secondArm g⟩ x w b := by
  rw [frameGram,gram,gram,←mul_div_assoc,←mul_div_assoc,←add_div,
    mul_sum,mul_sum,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  have h (a b u : ℝ) (hu : 0 ≤ u) :
      Real.sqrt u * a * (Real.sqrt u * b) = u * (a*b) := by
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt hu]
  simp only [vector,dot,GateAuditCRT.direction,h _ _ 0.996 (by norm_num),
    h _ _ 0.004 (by norm_num)]

theorem frame_limit (s : Spec m) (i : Owner) (f g : Frame) (j k : ℕ) (c d : Bool)
    (hf : inside f j) (hg : inside g k) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => frameGram s.t i f g j k c d x (W K x) (b x)) atTop
      (𝓝 (GateAuditCRT.constant f g *
        (if j = k then GateAuditCRT.retainedJ s i j (c || d) else 0))) := by
  have h := ((gram_limit s i _ _ (GateAuditCRT.valid_frame hf c).1
      (GateAuditCRT.valid_frame hg d).1 K b).const_mul 0.996).add
    ((gram_limit s i _ _ (GateAuditCRT.valid_frame hf c).2
      (GateAuditCRT.valid_frame hg d).2 K b).const_mul 0.004)
  simp only [frame_eq,GateAuditCRT.constant,GateAuditCRT.retainedJ]
  simp only [GateAuditCRT.target] at h
  convert h using 2
  ring

theorem mixed_limit (s : Spec m) (i : Owner) (j k : ℕ) (c d : Bool)
    (hj : j ≤ 26248) (hk : 26248 < k) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => frameGram s.t i .last .outer j k c d x (W K x) (b x)) atTop
      (𝓝 0) := by
  simpa only [ite_eq_right (hj.trans_lt hk).ne,mul_zero] using
    frame_limit s i .last .outer j k c d hj trivial K b

theorem outer_limit (s : Spec m) (i : Owner) (j k : ℕ) (c d : Bool)
    (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => frameGram s.t i .outer .outer j k c d x (W K x) (b x)) atTop
      (𝓝 (cost * (if j = k then GateAuditCRT.retainedJ s i j (c || d) else 0))) := by
  simpa only [GateAuditCRT.constant,max_self,GateAuditCRT.firstArm,GateAuditCRT.secondArm,
    GateAuditOrdinary.radius,cost] using frame_limit s i .outer .outer j k c d trivial trivial K b

theorem last_limit (s : Spec m) (i : Owner) (j k : ℕ) (c d : Bool)
    (hj : j ≤ 26248) (hk : k ≤ 26248) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => frameGram s.t i .last .last j k c d x (W K x) (b x)) atTop
      (𝓝 ((1 / 0.237) * (if j = k then GateAuditCRT.retainedJ s i j (c || d) else 0))) := by
  rw [show (1:ℝ)/0.237 = GateAuditCRT.constant .last .last by
    norm_num [GateAuditCRT.constant,GateAuditCRT.firstArm,GateAuditCRT.secondArm,
      GateAuditOrdinary.radius]]
  exact frame_limit s i .last .last j k c d hj hk K b

#print axioms den_limit
#print axioms gram_limit
#print axioms frame_eq
#print axioms frame_limit
#print axioms mixed_limit
#print axioms outer_limit
#print axioms last_limit
end
end PrimeGap37.GateAuditWindow

end
section



/-! target168_rough_tail.md §3 and target168_gateaudit_sel.md §4. Match
RoughCompare.risk in the actual shortened window, using the frozen table. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditWindow
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (Ret BR Pscale retained)
open Mass (W)
open GateAuditOrdinary (cell eraseValue aux erasedSieve)
open GateAuditCRT (layers vector accepted failure direction dot masked)
open RoughWitness (trial)
open RoughCompare (passed failed passes auxSq risk)
noncomputable section
variable {x w m : ℕ} {i : Owner}

theorem agree (r : Ret i x) : passes r ↔ GateAuditRestore.lowerOK r := Iff.rfl

theorem passed_root (w : ℕ) (r : Ret i x) :
    (∑ j ∈ layers, GateAuditCRT.base trial i ⟨j,true,.wide⟩ x w r) =
      if passes r then eraseValue trial w i r else 0 := by
  rw [agree]
  by_cases hp : GateAuditRestore.lowerOK r
  · have h := GateAuditCRT.base_sum trial i w r
    simpa only [GateAuditCRT.base,GateAuditRestore.select,hp,imp_true_iff,and_true,
      ite_true] using h
  simp [GateAuditCRT.base,GateAuditRestore.select,hp]

theorem passed_decomp (i : Owner) (x w n : ℕ) :
    (∑ j ∈ layers, masked trial i ⟨j,true,.wide⟩ x w n) = passed x w (i,n) := by
  simp only [masked,passed]
  rw [←mul_sum,sum_comm]
  simp_rw [←sum_mul,passed_root]
  simp only [ite_mul,zero_mul]

theorem vector_sum (i : Owner) (x w n : ℕ) (c : Bool) :
    (∑ j ∈ layers, vector trial i .outer j c x w n) =
      (direction.1 * ((∑ j ∈ layers, masked trial i ⟨j,c,.wide⟩ x w n) * aux x w n i .wide),
       direction.2 * ((∑ j ∈ layers, masked trial i ⟨j,c,.wide⟩ x w n) * aux x w n i .small)) := by
  apply Prod.ext <;> simp only [Prod.fst_sum,Prod.snd_sum,vector,GateAuditCRT.legValue,
    GateAuditCRT.firstArm,GateAuditCRT.secondArm,mul_sum,sum_mul,masked,GateAuditCRT.base]

theorem failed_vector (i : Owner) (x w n : ℕ) :
    failure trial i x w n =
      (direction.1 * (failed x w (i,n) * aux x w n i .wide),
       direction.2 * (failed x w (i,n) * aux x w n i .small)) := by
  have h := GateAuditCRT.categories trial i x w n
  rw [accepted,vector_sum,vector_sum,passed_decomp,GateAuditCRT.erase_complete] at h
  have e : erasedSieve trial x w n i = passed x w (i,n) + failed x w (i,n) :=
    RoughCompare.split_all x w (i,n)
  rw [e] at h
  apply add_left_cancel (a:=(direction.1 * (passed x w (i,n) * aux x w n i .wide),
       direction.2 * (passed x w (i,n) * aux x w n i .small)))
  rw [h]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,add_mul,mul_add]

theorem failed_square (i : Owner) (x w n : ℕ) :
    auxSq x w (i,n) * failed x w (i,n)^2 =
      dot (failure trial i x w n) (failure trial i x w n) := by
  rw [failed_vector]
  simp only [dot,direction,auxSq,←sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.996),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.004)]
  ring

theorem risk_le (hx : 1 < x) (hw : 0 < w) (b : ℕ) :
    risk x w b / Pscale x w ≤ GateAuditCRT.failureTotal trial x w b := by
  rw [risk,RoughCompare.base,sum_product,sum_div,GateAuditCRT.failureTotal]
  refine sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (Harmonic.Pscale_pos hx hw).le
  simp only [failed_square]
  refine sum_le_sum_of_subset_of_nonneg (short_sub x w b hx) ?_
  intro n _ _
  rw [dot,←sq,←sq]
  positivity

theorem risk_eventually (b : ℕ → ℕ) {C : ℝ}
    (hc : GateAuditCRT.cost * ((Bridge.rho^38)⁻¹ *
      GateAuditFailures.Jfail GateAuditFrozen.fixed) < C) :
    ∀ᶠ x : ℕ in atTop,
      risk x (W GateAuditFrozen.H x) (b x) / Pscale x (W GateAuditFrozen.H x) < C := by
  filter_upwards [eventually_gt_atTop 1,(GateAuditCauchy.real_failure b).eventually
    (gt_mem_nhds hc)] with x hx ht
  exact (risk_le hx (Mass.W_positive _ _) _).trans_lt ht

theorem test_decomp (i : Owner) (x w n : ℕ) :
    RoughCompare.test x w (i,n) =
      ∑ j ∈ range 26249, RoughPrice.inner (10*j) *
        masked trial i ⟨j,true,.wide⟩ x w n := by
  simp only [RoughCompare.test,masked]
  simp_rw [mul_left_comm (RoughPrice.inner _) ((BR x w)⁻¹^36)]
  rw [←mul_sum]
  refine congrArg ((BR x w)⁻¹^36 * ·) ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [agree]
  by_cases hp : GateAuditRestore.lowerOK r
  · by_cases hj : cell r ≤ 26248
    · rw [sum_eq_single_of_mem _ (show cell r ∈ range 26249 from
        mem_range.mpr (Nat.lt_succ_of_le hj))]
      · simp [GateAuditCRT.base,GateAuditRestore.select,hp,hj,mul_assoc]
      intro j _ hn
      simp [GateAuditCRT.base,GateAuditRestore.select,Ne.symm hn]
    rw [ite_eq_right (fun h => hj h.2)]
    symm
    refine sum_eq_zero fun j hj' => ?_
    have hn : cell r ≠ j := fun h => hj (h.le.trans (Nat.lt_succ_iff.mp (mem_range.mp hj')))
    simp [GateAuditCRT.base,GateAuditRestore.select,hn]
  simp [GateAuditCRT.base,GateAuditRestore.select,hp]

#print axioms agree
#print axioms passed_root
#print axioms passed_decomp
#print axioms vector_sum
#print axioms failed_vector
#print axioms failed_square
#print axioms risk_le
#print axioms risk_eventually
#print axioms test_decomp
end
end PrimeGap37.GateAuditWindow

end
