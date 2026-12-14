import Target168PreRowsDirectUniform
/-! Same full modulus collection as PreMid.one_key. The SW sample is
fixed before taking either orientation and before splitting at B1. -/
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

theorem one_orientation (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (e k κ : ℕ) (o : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ w, Live T e k o x w →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (value x w) q r|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨u,v⟩ := oriented hl e k o
  obtain ⟨D,hD,h⟩ := PreS.high_separated hDK u κ
  obtain ⟨B,hB,hb⟩ := through_b1 hl v (b1_size hl e k o) κ
  refine ⟨B+D,by positivity,?_⟩
  filter_upwards [h,hb,eventually_gt_atTop 1] with x hd hlow hx
  intro col r ha w hw
  obtain ⟨_,_,_,hn,hN,_⟩ := scales hl hx hw
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hp := (Real.rpow_pos_of_pos hx0 _).trans_le hn
  have hγ := (Real.le_logb_iff_rpow_le hx1 hp).mpr hn
  have hγ' := (Real.logb_le_iff_le_rpow hx1 hp).mpr hN
  have hc := as_conv hw
  have h1 := hlow i col r ha w hw _ _ hc
  have h2 := hd T i j l hl col r ha w hw (Real.logb x (small x w))
    (Real.rpow_logb hx0 hx1.ne' hp).symm
    (by rw [←height_row]; linarith only [hγ]) (by linarith only [hγ']) _ _ hc
  rw [add_mul,add_div]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  unfold PreU.b1Moduli PreX.aboveB1
  simp only [←not_le]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem one_axis (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (e k κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ (R b c n m t : ℕ) (f g : ℕ → ℝ),
      12 ≤ R → R ≤ resolution e x → n ∈ slab R x b → m ∈ slab R x c →
      x ≤ n*m → n*m ≤ 2*x → (x:ℝ)^(height T-0.000001) ≤ n →
      (n:ℝ) ≤ (x:ℝ)^(1-height T+0.000001) → (x:ℝ)^(0.05:ℝ) ≤ center R t →
      (∀ d, 0 < d → |f d| ≤ tau d^k*(Real.log x)^k) →
      (∀ d, 0 < d → |g d| ≤ tau d^k*(Real.log x)^k) →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (PreUX.box R x f (conv g (sample R t)) (b,c)) q r|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨D,hD,hf⟩ := one_orientation hDK hl i e k κ false
  obtain ⟨C,_,hg⟩ := one_orientation hDK hl i e k κ true
  refine ⟨max D C,lt_max_of_lt_left hD,?_⟩
  filter_upwards [hf,hg,eventually_gt_atTop 1] with x hd hc hx
  intro col r ha R b c n m t f g hR hU hn hm hnm hmn hlo hhi ht hf hg
  have hlog := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)
  let w : Cell := ⟨R,b,c,n,m,t,f,g⟩
  rcases le_or_gt m n with h|h
  · exact (hc col r ha w ⟨hR,hU,hn,hm,hnm,hmn,hlo,hhi,ht,hf,hg,h⟩).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right D C) (Nat.cast_nonneg _)) (by positivity))
  exact (hd col r ha w ⟨hR,hU,hn,hm,hnm,hmn,hlo,hhi,ht,hf,hg,h⟩).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left D C) (Nat.cast_nonneg _)) (by positivity))

theorem one_key (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal T j l) (i : Owner) (e k κ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ (R b c n m u v t : ℕ) (f g : ℕ → ℝ),
      12 ≤ R → R ≤ resolution e x → n ∈ slab R x b → m ∈ slab R x c →
      x ≤ n*m → n*m ≤ 2*x → (x:ℝ)^(height T-0.000001) ≤ n →
      (n:ℝ) ≤ (x:ℝ)^(1-height T+0.000001) → (x:ℝ)^(0.05:ℝ) ≤ center R t →
      (∀ d, 0 < d → |f d| ≤ tau d^k*(Real.log x)^k) →
      (∀ d, 0 < d → |g d| ≤ tau d^k*(Real.log x)^k) →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (PreUX.box R x (conv (conv (sample R u) (sample R v)) f)
          (conv g (sample R t)) (b,c)) q r|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨C,hC,h⟩ := one_axis hDK hl i e (k+2) κ
  refine ⟨C,hC,?_⟩
  filter_upwards [h,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1)] with x hp hlog
  intro col r ha R b c n m u v t f g hR hU hn hm hnm hmn hlo hhi ht hf hg
  have hr : 1 ≤ R := by omega
  rw [conv_comm _ f,←conv_assoc]
  exact hp col r ha R b c n m t _ g hR hU hn hm hnm hmn hlo hhi ht
    (bounded.axis hlog hr (bounded.axis hlog hr (k:=k) hf u) v)
    (bounded.raise hlog (bounded.raise hlog (k:=k) hg))

#print axioms one_orientation
#print axioms one_axis
#print axioms one_key
end PrimeGap37.PreDirect
end
