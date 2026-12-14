import Target168PreSMid
import Target168PreUXMiddleMass

/-! Uniform distribution for each live middle word, both directions,
on the same full window required by the edge subtraction. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreMid
open PeriodFront.Outer
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open GateAuditCenter (Test)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
variable {j l x R : ℕ} {i : Owner} {T : Test}

theorem live_box {s : MiddleKey} (hs : s ∈ liveKeys T i x R) :
    (s.1.2,s.2.2) ∈ boxes i R x (normRun x R s.1.1.2) := by
  obtain ⟨m,d,⟨h1,_,h3,h4,h5,_⟩,_⟩ := live_witness hs
  obtain ⟨hy,hf⟩ := slot_mem h4
  obtain ⟨hz,_⟩ := slot_mem h5
  have hh := mem_product.mp (mem_filter.mp hs).1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hh.1).2,(mem_product.mp hh.2).2⟩,
    d,hy,m/d,hz,?_,hf⟩
  rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp h3).1]

theorem witness (hl : Legal T j l) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ R, 12 ≤ R → ∀ s ∈ liveKeys T i x R,
      ∃ w, live T i x w ∧ ∀ n, finiteConvolution (lhs x w) (rhs x w) n =
        if n ∈ Icc 1 (3*x) then (cellValue x R s n:ℂ) else 0 := by
  filter_upwards [live_ranges hl i,eventually_ge_atTop 168] with x hw hx
  intro R hR s hs
  obtain ⟨y,z,hy,hz,hm,hy',hz',h1,h2⟩ := hw R s hs
  have hf := box_window (G:=normRun x R s.2.1.2) hR hx (live_box hs)
  rcases le_or_gt z y with h|h
  · exact ⟨⟨R,s,y,z⟩,⟨by exact (show 4 ≤ R by omega),hy,hz,hm,hz',h,h2⟩,hf⟩
  refine ⟨⟨R,(s.2,s.1),z,y⟩,⟨by exact (show 4 ≤ R by omega),hz,hy,?_,hy',h.le,h1⟩,?_⟩
  · exact (show z*y ∈ interval i x by rwa [Nat.mul_comm])
  intro n
  rw [convolve_comm]
  exact hf n

theorem one_key (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ R, 12 ≤ R → ∀ s ∈ liveKeys T i x R,
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (cellValue x R s) q r|) ≤ C*x/(Real.log x)^(39+κ) := by
  have u := uniform hl i
  obtain ⟨D,hD,h⟩ := PreS.high_separated hDK (Or.inl u) κ
  obtain ⟨B,hB,hb⟩ := through_b1 hl (Or.inl (PreTag.weaken u)) (b1_size hl i) κ
  refine ⟨B+D,by positivity,?_⟩
  filter_upwards [h,hb,witness hl i,eventually_ge_atTop 168] with x hd hlow hr hx
  intro col r ha R hR s hs
  obtain ⟨w,hw,hc⟩ := hr R hR s hs
  obtain ⟨_,_,_,hn,hN,_⟩ := cell_size hl hx hw
  have hx1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx0 := zero_lt_one.trans hx1
  unfold PreUX.target at hn
  have hp := (Real.rpow_pos_of_pos hx0 _).trans_le hn
  have hγ := (Real.le_logb_iff_rpow_le hx1 hp).mpr hn
  have hγ' := (Real.logb_le_iff_le_rpow hx1 hp).mpr hN
  have h1 := hlow i col r ha w hw _ _ hc
  have h2 := hd T i j l hl col r ha w hw (Real.logb x (small x w))
    (Real.rpow_logb hx0 hx1.ne' hp).symm
    (by rw [←height_row]; linarith only [hγ]) (by linarith only [hγ']) _ _ hc
  rw [add_mul,add_div]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  unfold PreU.b1Moduli PreX.aboveB1
  simp only [←not_le]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

#print axioms live_box
#print axioms witness
#print axioms one_key
def accuracy (e : ℕ) := (e+4)*24

theorem key_count (T : Test) (i : Owner) (e : ℕ)
    (hR : R ≤ resolution e x) (hL : 12 ≤ Real.log x) :
    ((liveKeys T i x R).card:ℝ) ≤ 144 * Real.log x ^ accuracy e := by
  have hc : PreUX.cap R x ≤ PreUX.cap (resolution e x) x := by
    unfold PreUX.cap
    refine Nat.add_le_add (by omega) (Nat.floor_mono ?_)
    have h1 : 1 ≤ (x:ℝ) := by
      by_contra! hx
      linarith [Real.log_nonpos (Nat.cast_nonneg x) hx.le]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) (Real.log_nonneg (by linarith))
  have hc' := (Nat.cast_le (α:=ℝ)).mpr hc |>.trans (resolution_size e hL).2
  have h : ((liveKeys T i x R).card:ℝ) ≤ (12*(PreUX.cap R x:ℝ)^12)^2 := by
    exact_mod_cast live_count T i x R
  refine h.trans ?_
  rw [accuracy,pow_mul,show (12*(PreUX.cap R x:ℝ)^12)^2 = 144*(PreUX.cap R x:ℝ)^24 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc' _) (by norm_num)

def cost (T : Test) (i : Owner) (j l x R r : ℕ) :=
  ∑ s ∈ liveKeys T i x R, |midCoeff T i x R s| * ∑ q ∈ PreX.moduli i j l x,
    PreX.weight q * |discrepancy (Icc 1 (3*x)) (cellValue x R s) q r|

theorem key_sum (hDK : ExtR5.DeligneKatzRankFour 19) (hl : Legal T j l)
    (i : Owner) (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ R, 12 ≤ R → R ≤ resolution e x → cost T i j l x R r ≤ C*x/(Real.log x)^39 := by
  obtain ⟨D,hD,h⟩ := one_key hDK hl i (accuracy e)
  let B := 1 + |2*middleCap T|
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨144*B*D,by positivity,?_⟩
  filter_upwards [h,midCoeff_bound hl i,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 12)]
    with x hd hc hL
  intro col r ha R hR hR'
  change 12 ≤ Real.log x at hL
  have hlog : 0 < Real.log x := by linarith
  have hu (s : MiddleKey) : |midCoeff T i x R s| ≤ B :=
    (hc R s).trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  refine (sum_le_sum (fun s hs => (mul_le_mul_of_nonneg_left
    (hd col r ha R hR s hs) (abs_nonneg (midCoeff T i x R s))).trans
    (mul_le_mul_of_nonneg_right (hu s) (by positivity)))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (key_count T i e hR' hL) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

theorem cost_bound (T : Test) (i : Owner) (j l x R r : ℕ) :
    (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
      (midGroup T i x R) q r|) ≤ cost T i j l x R r := by
  unfold cost
  simp_rw [mul_sum]
  rw [sum_comm (s:=liveKeys T i x R)]
  refine sum_le_sum fun q _ => ?_
  have he : discrepancy (Icc 1 (3*x)) (midGroup T i x R) q r =
      ∑ s ∈ liveKeys T i x R, midCoeff T i x R s *
        discrepancy (Icc 1 (3*x)) (cellValue x R s) q r := by
    simp only [PreX.discrepancy_eq,midGroup,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun n _ => by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
    (show 0 ≤ PreX.weight q by unfold PreX.weight; positivity)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [abs_mul]; ring

theorem all_middle (hDK : ExtR5.DeligneKatzRankFour 19) (hl : Legal T j l)
    (i : Owner) (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ R, 12 ≤ R → R ≤ resolution e x →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (midGroup T i x R) q r|) ≤ C*x/(Real.log x)^39 := by
  obtain ⟨C,hC,h⟩ := key_sum hDK hl i e
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hx
  exact fun col r ha R hR hu => (cost_bound ..).trans (hx col r ha R hR hu)

#print axioms key_count
#print axioms key_sum
#print axioms cost_bound
#print axioms all_middle
end PrimeGap37.PreMid
end
