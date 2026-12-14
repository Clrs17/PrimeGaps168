import Target168PreSMarkSettlement
import Target168PreSRoughWindows
import Target168PreRowsDirect
import Target168PreHitSW
import Target168PreHitTriple
import Target168PreHitGeometry

/-! The first three terms of the tricolour stopping identity. The
unchanged full anchor is on the n side of the product for both orders.
Reuse PreDirect.scales for integer lengths only. Its unused mesh index
is supplied by a real centre covering 2*x. No sample enters either
coefficient or the SW test. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreRough
open PeriodFront.Outer
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
open PreThree (parts)
open PreDirect (bounded)
set_option maxHeartbeats 1400000
variable {j l x R b c n m k e t : ℕ} {T : Test} {f g arm : ℕ → ℝ}

def FullArm (T : Test) (x : ℕ) (arm : ℕ → ℝ) : Prop :=
  (∃ A z, arm = fun u => if u ∈ strongSlab A x z then finePhi x (1-2*height T) u else 0) ∨
  ∃ A z J, arm = PreHit.remain (strongSlab A x z) x (height T) (1-2*height T) J ∧
    ∀ u ∈ strongSlab A x z, ∀ d ∈ parts x (height T) (1-2*height T) J u,
      (x:ℝ)^(0.05:ℝ) ≤ ((u/d:ℕ):ℝ)

theorem FullArm.bound (h : FullArm T x arm) (n : ℕ) (hn : 0 < n) : |arm n| ≤ tau n := by
  rcases h with ⟨A,z,rfl⟩|⟨A,z,J,rfl,_⟩
  · change |if n ∈ strongSlab A x z then finePhi x (1-2*height T) n else 0| ≤ tau n
    split
    · exact (PreHit.phi_le ..).trans (PreX.tau_one hn)
    exact (abs_zero.le.trans (Nat.cast_nonneg _))
  unfold PreHit.remain
  split
  · exact PreHit.free_le hn _ _ _ _
  exact (abs_zero.le.trans (Nat.cast_nonneg _))

theorem arm_bound (hL : 1 ≤ Real.log x) (h : FullArm T x arm)
    (hg : bounded x k g) : bounded x (k+2) (conv g arm) := by
  intro n hn
  have ht : 0 ≤ tau n := Nat.cast_nonneg _
  have h0 := zero_le_one.trans hL
  refine (bound_by_card n.divisors (fun d => g d * arm (n/d))
    (M:=tau n^k*(Real.log x)^k*tau n) ?_).trans ?_
  swap
  · change tau n*(tau n^k*(Real.log x)^k*tau n) ≤ _
    exact (show tau n*(tau n^k*(Real.log x)^k*tau n) = tau n^(k+2)*(Real.log x)^k by
      rw [pow_add]; ring).le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hL (by omega)) (by positivity))
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have hu := Nat.div_dvd_of_dvd hd'
  rw [abs_mul]
  exact mul_le_mul ((hg d (Nat.pos_of_mem_divisors hd)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (tau_mono hn hd') _) (by positivity)))
    ((h.bound _ (Nat.pos_of_dvd_of_pos hu hn)).trans (tau_mono hn hu))
    (abs_nonneg _) (by positivity)

abbrev Node := PreDirect.Cell × (ℕ → ℝ)
def Active (T : Test) (e k : ℕ) (o : Bool) (x : ℕ) (w : Node) : Prop :=
  PreDirect.Live T e k o x w.1 ∧ FullArm T x w.2

def anchorSide (x : ℕ) (w : Node) := side (conv w.1.f w.2) w.1.R x w.1.b
def otherSide (x : ℕ) (w : Node) := side w.1.g w.1.R x w.1.c
def big (x : ℕ) (w : Node) := PreDirect.big x w.1
def small (x : ℕ) (w : Node) := PreDirect.small x w.1
def front (o : Bool) := if o then big else small
def back (o : Bool) := if o then small else big
def lhs (o : Bool) := if o then anchorSide else otherSide
def rhs (o : Bool) := if o then otherSide else anchorSide
def value (x : ℕ) (w : Node) :=
  box w.1.R x (conv w.1.f w.2) w.1.g (w.1.b,w.1.c)

variable {w : Node} {o : Bool}
theorem as_conv (h : Active T e k o x w) (d : ℕ) :
    finiteConvolution (lhs o x w) (rhs o x w) d =
      if d ∈ Icc 1 (3*x) then (value x w d:ℂ) else 0 := by
  have hc := PreDirect.window h.1.lo h.1.first h.1.second h.1.upper (conv w.1.f w.2) w.1.g d
  cases o
  · rw [convolve_comm]; exact hc
  exact hc

theorem arm_uniform (hl : Legal T j l) (e k : ℕ) (o : Bool) :
    Uniform (Active T e k o) (back o) (front o) otherSide anchorSide (1/2) 4 1 (k+2) 1 := by
  have hd : ∀ᶠ x : ℕ in atTop, ∀ w, Active T e k o x w →
    valid x (back o x w) (front o x w) (1/2) 4 1 (k+2)
      (otherSide x w) (anchorSide x w) := by
    filter_upwards [eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)] with x hx hlog
    intro w hw
    obtain ⟨h1,h2,h3,h4,_,hy,hy',hz,hz'⟩ := PreDirect.scales hl hx hw.1
    have hr := show 4 ≤ w.1.R from (show 4 ≤ 12 by decide).trans hw.1.lo
    have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx.le
    have hsmall := Real.rpow_le_rpow_of_exponent_le hx1
      (show (0.3:ℝ) ≤ height T-0.000001 by linarith [(height_range hl).1])
    have hm := hsmall.trans h3
    have hn := hsmall.trans h4
    have ha : back o x w * front o x w = PreDirect.big x w.1 * PreDirect.small x w.1 := by
      cases o
      · rfl
      exact mul_comm _ _
    have hy0 : front o x w = PreDirect.firstScale o x w.1 := by cases o <;> rfl
    have hz0 : back o x w = PreDirect.secondScale o x w.1 := by cases o <;> rfl
    refine ⟨h1.trans ha.ge,ha.le.trans h2,?_,?_,?_,?_⟩
    · cases o
      · exact hm
      exact hn
    · cases o
      · exact hn
      exact hm
    · rw [hz0]
      exact PreDirect.support hr hw.1.second hz hz'
        (PreDirect.bounded.raise hlog (PreDirect.bounded.raise hlog hw.1.g_bound))
    rw [hy0]
    exact PreDirect.support hr hw.1.first hy hy' (arm_bound hlog hw.2 hw.1.f_bound)
  refine ⟨by norm_num,by norm_num,by norm_num,hd,?_⟩
  intro B hB
  obtain ⟨K,hK,hf⟩ := rough_sw k (k+2) 1 B hB
  refine ⟨max K 1,lt_max_of_lt_left hK,?_⟩
  filter_upwards [hf,PreHit.remain_sw k B,hd,eventually_gt_atTop 1] with x hsw hf hd hx
  intro w hw
  obtain ⟨_,_,_,hN,_,hs⟩ := hd w hw
  obtain ⟨_,_,_,_,_,hy,hy',_,_⟩ := PreDirect.scales hl hx hw.1
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx2 := Real.log_pos hx1
  have hN0 := (Real.rpow_nonneg (Nat.cast_nonneg x) _).trans hN
  have hy0 : front o x w = PreDirect.firstScale o x w.1 := by cases o <;> rfl
  rw [←hy0] at hy hy'
  have hl' := (Real.rpow_le_rpow_of_exponent_le hx1.le
    (by norm_num : (1:ℝ)/8 ≤ 0.3)).trans hN
  have hu : front o x w ≤ (x:ℝ)^2 := by
    have hz : (w.1.n:ℝ) ≤ 2*x := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hw.1.first).1).2
    have h2 : (2:ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x from hx)
    rw [sq]
    exact hy.trans (hz.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)))
  have hsl {m : ℕ} (hm : m ∈ slab w.1.R x w.1.b) :=
    slab_ub ((show 4 ≤ 12 by decide).trans hw.1.lo) hw.1.first hy' hm
  have hh : shortSW x (front o x w) B K 1 (anchorSide x w) ∨
      shortSW x (front o x w) B 1 1 (anchorSide x w) := by
    unfold anchorSide at hs ⊢
    rcases hw.2 with ⟨A,z,he⟩|⟨A,z,J,he,hz⟩
    · left
      rw [he] at hs ⊢
      exact hsw _ hl' hu A z _ _ _ _ (by linarith [(height_range hl).2]) hw.1.f_bound hs
        (fun _ h => hsl h)
    right
    rw [he]
    exact hf _ _ _ _ _ _ _ _ hN0 (PreHit.strong_connected ..)
      (fun _ h => hsl h) hz hw.1.f_bound
  intro q r a hq hr ha
  rcases hh with h|h
  · exact (h q r a hq hr ha).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left K 1) (by positivity)) hN0) (by positivity))
  exact (h q r a hq hr ha).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right K 1) (by positivity)) hN0) (by positivity))

#print axioms FullArm.bound
#print axioms arm_bound
#print axioms as_conv
#print axioms arm_uniform

theorem oriented (hl : Legal T j l) (e k : ℕ) (o : Bool) :
    EitherSide (Active T e k o) big small (lhs o) (rhs o) (1/2) 4 1 (k+2) 1 ∧
    EitherEighth (Active T e k o) big small (lhs o) (rhs o) (1/2) 4 1 (k+2) 1 := by
  have h := arm_uniform hl e k o
  cases o
  · exact ⟨Or.inl h,Or.inl (PreTag.weaken h)⟩
  exact ⟨Or.inr h,Or.inr (PreTag.weaken h)⟩

theorem b1_size (hl : Legal T j l) (e k : ℕ) (o : Bool) :
    BOneSize (Active T e k o) small (ExtT.b1Sigma0 (RoughSchedule.read (actualRow T).2.1)) := by
  filter_upwards [PreDirect.b1_size hl e k o] with x hx
  exact fun w hw => hx w.1 hw.1

theorem upper_center (hx : 1 < x) (hr : 12 ≤ R) :
    ∃ t : ℕ, (x:ℝ)^(0.05:ℝ) ≤ PreThree.center R t := by
  have hR : 1 ≤ R := by omega
  have h := (PreThree.partition (by omega : 1 ≤ x) hR).2.2 (2*x)
    (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have hc := (PreThree.present hR ht).2
  push_cast at hc
  have ht' := PreThree.theta_range hR
  have hp : 0 ≤ PreThree.center R t :=
    pow_nonneg (zero_lt_one.trans ht'.1).le _
  have h1 : (1:ℝ) ≤ x := by exact_mod_cast hx.le
  refine ⟨t,(Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.05:ℝ) ≤ 1)).trans ?_⟩
  rw [Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_right ht'.2 hp]

theorem one_orientation (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (e k κ : ℕ) (o : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ w, Active T e k o x w →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (value x w) q r|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨u,v⟩ := oriented hl e k o
  obtain ⟨D,hD,h⟩ := PreS.high_separated hDK u κ
  obtain ⟨B,hB,hb⟩ := through_b1 hl v (b1_size hl e k o) κ
  refine ⟨B+D,by positivity,?_⟩
  filter_upwards [h,hb,eventually_gt_atTop 1] with x hd hlow hx
  intro col r ha w hw
  obtain ⟨_,_,_,hn,hN,_⟩ := PreDirect.scales hl hx hw.1
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hp := (Real.rpow_pos_of_pos hx0 _).trans_le hn
  have hγ := (Real.le_logb_iff_rpow_le hx1 hp).mpr hn
  have hγ' := (Real.logb_le_iff_le_rpow hx1 hp).mpr hN
  have hc := as_conv hw
  have h1 := hlow i col r ha w hw _ _ hc
  have h2 := hd T i j l hl col r ha w hw (Real.logb x (PreDirect.small x w.1))
    (Real.rpow_logb hx0 hx1.ne' hp).symm
    (by rw [←height_row]; linarith only [hγ]) (by linarith only [hγ']) _ _ hc
  rw [add_mul,add_div]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  unfold PreU.b1Moduli PreX.aboveB1
  simp only [←not_le]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem one_key (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (e k κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ (R b c n m : ℕ) (f g arm : ℕ → ℝ),
      12 ≤ R → R ≤ resolution e x → n ∈ slab R x b → m ∈ slab R x c →
      x ≤ n*m → n*m ≤ 2*x → (x:ℝ)^(height T-0.000001) ≤ n →
      (n:ℝ) ≤ (x:ℝ)^(1-height T+0.000001) →
      (∀ d, 0 < d → |f d| ≤ tau d^k*(Real.log x)^k) →
      (∀ d, 0 < d → |g d| ≤ tau d^k*(Real.log x)^k) → FullArm T x arm →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (PreUX.box R x (conv g arm) f (b,c)) q r|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨D,hD,hf⟩ := one_orientation hDK hl i e k κ false
  obtain ⟨C,_,hg⟩ := one_orientation hDK hl i e k κ true
  refine ⟨max D C,lt_max_of_lt_left hD,?_⟩
  filter_upwards [hf,hg,eventually_gt_atTop 1] with x hd hc hx
  intro col r ha R b c n m f g arm hR hU hn hm hnm hmn hlo hhi hf hg ht
  have hlog := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)
  obtain ⟨t,hcenter⟩ := upper_center hx hR
  let w : Node := (⟨R,b,c,n,m,t,g,f⟩,arm)
  rcases le_or_gt m n with h|h
  · exact (hc col r ha w ⟨⟨hR,hU,hn,hm,hnm,hmn,hlo,hhi,hcenter,hg,hf,h⟩,ht⟩).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right D C) (Nat.cast_nonneg _)) (by positivity))
  exact (hd col r ha w ⟨⟨hR,hU,hn,hm,hnm,hmn,hlo,hhi,hcenter,hg,hf,h⟩,ht⟩).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left D C) (Nat.cast_nonneg _)) (by positivity))

#print axioms oriented
#print axioms b1_size
#print axioms upper_center
#print axioms one_orientation
#print axioms one_key

end PrimeGap37.PreRough
end

