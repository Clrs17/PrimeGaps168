import Target168PreUXTriNoFill
import Target168PreThreeKept
import Target168PreRowsPair
/-! Every smooth cube meets one of the two established estimates.
If the direct pair upper condition fails for all three pairs, the
three-smooth input sees precisely the original short labels. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreThree
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreTV PreX PreDiv
open ExtT Helmert GateAuditFrozen RoughChoice PreU
open RoughSchedule (read)
open PrePoisson UnifiedError
open ExtV PreMoving PreSecond PreRegular PreShared
open RoughInner (wt)
open PreDirect (goodPair)
set_option maxHeartbeats 1500000
variable {x A R j k : ℕ} {i : Owner} {T : Test} {s : TriKey} {b : Coords}

theorem kept_cases (hl : ExtY.Legal T j k) (ha : height T ≤ 0.43662) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ A R : ℕ, 44 ≤ A → 1 ≤ R →
    ∀ s ∈ activeTriples T i x A, ∀ b : Coords, (kept T i x A R s b).Nonempty →
      longPairs T x R b ∨ (goodPair T x R b.1 b.2.1 ∨ goodPair T x R b.1 b.2.2 ∨
        goodPair T x R b.2.1 b.2.2) := by
  filter_upwards [kept_no_fill hl ha i,eventually_ge_atTop 1] with x hf hx
  intro A R hA hR s hs b hb
  obtain ⟨hu,hv,hw⟩ := hf A R hA hR s hs b hb
  have ht : (x:ℝ)^(height T-0.00000002) ≤ (x:ℝ)^height T :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith)
  have he : 2*PreUX.epsilon = 0.00000002 := by norm_num [PreUX.epsilon]
  by_cases h : longPairs T x R b
  · exact Or.inl h
  right
  unfold longPairs at h
  simp only [he,not_and_or,not_lt] at h
  rcases h with h|h|h
  · exact Or.inl ⟨ht.trans hu,h⟩
  · exact Or.inr (Or.inl ⟨ht.trans hv,h⟩)
  exact Or.inr (Or.inr ⟨ht.trans hw,h⟩)

def shortInput (T : Test) (x : ℕ) (D : Finset ShortTag) :=
  ∀ m : ℝ, 0 ≤ m → m ≤ read (actualRow T).2.2.1+micro →
    SYPrimitive x 2 2 ((x:ℝ)^m) (litLoss x) (shortLabels D).card ∧
    ∀ d : ℕ, 0 < d → d ≤ x →
      SY828 (Icc 1 ⌊2*(x:ℝ)^m⌋₊) ((x:ℝ)^m) d (litLoss x)

theorem smooth_single (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : ExtY.Legal T j k) (i : Owner) (hr : (actualRow T).1 ≤ 534000) (e κ : ℕ)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ),
    ExtY.Projects (root x) ω a →
    ∀ A R : ℕ, 44 ≤ A → 32 ≤ R → (R:ℝ) ≤ (Real.log x)^e →
    ∀ s ∈ activeTriples T i x A, ∀ b : Coords,
      ((kept T i x A R s b).Nonempty → longPairs T x R b →
        shortInput T x (kept T i x A R s b)) →
      (∀ t : Triple, P t ≤ x^3 → PreSecond.CRT t a) →
      (∑ q ∈ moduli i j k x, weight q * |discrepancy (Icc 1 (3*x))
        (signedCube R b.1 b.2.1 b.2.2 (kept T i x A R s b) (triCoeff T i x A s)) q a|) ≤
        C*x/(Real.log x)^(39+κ) := by
  obtain ⟨B,hB,hd⟩ := PreDirect.any_pair hDK hl i e κ
  obtain ⟨D,hD,ht⟩ := kept_payment hl i hr e κ hK hw hf hρ
  have ha := height_cap hl hr
  refine ⟨B+D,by positivity,?_⟩
  filter_upwards [hd,ht,kept_cases hl ha i,kept_centers hl ha i,triCoeff_bound hl i,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (max 1 (triCap T))),eventually_ge_atTop 168]
    with x h1 h2 h3 h4 h5 h6 hx
  intro ω a hω A R hA hR he s hs b hsy hcrt
  have hL : max 1 (triCap T) ≤ Real.log x := h6
  have hp := zero_lt_one.trans_le ((max_le_iff.mp hL).1)
  rw [add_mul,add_div]
  by_cases hn : (kept T i x A R s b).Nonempty
  · rcases h3 A R hA (by omega) s hs b hn with h|h
    · exact le_add_of_nonneg_of_le (by positivity)
        (h2 ω a hω A R hA hR he s hs b hn h (hsy hn h) hcrt)
    obtain ⟨hu,hv,hw'⟩ := h4 A R hA (by omega) s hs b hn
    exact le_add_of_le_of_nonneg
      (h1 ω a hω R _ _ _ _ _ hR he ((h5 A s).trans (max_le_iff.mp hL).2)
        (fun _ hy => (kept_data hx hy).1) (fun _ hy => (kept_data hx hy).2)
        hu.1 hv.1 hw'.1 h) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp hn]
  simp [discrepancy_eq,signedCube]
  positivity

#print axioms kept_cases
#print axioms smooth_single
end PrimeGap37.PreUX

namespace PrimeGap37.PreUX
open PreThree
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreTV PreX PreDiv
open ExtT Helmert GateAuditFrozen RoughChoice PreU
open RoughSchedule (read)
open PrePoisson UnifiedError
open ExtV PreMoving PreSecond PreRegular PreShared
set_option maxHeartbeats 1500000
variable {x A R j k : ℕ} {i : Owner} {T : Test} {s : TriKey} {b : Coords}

theorem collect_discrepancies {ι : Type*} (J : Finset ι) (S : Finset ℕ)
    (f : ι → ℕ → ℝ) (i : Owner) (j k x a : ℕ) {B : ℝ}
    (h : ∀ t ∈ J, (∑ q ∈ moduli i j k x, weight q * |discrepancy S (f t) q a|) ≤ B) :
    (∑ q ∈ moduli i j k x, weight q * |discrepancy S (fun m => ∑ t ∈ J, f t m) q a|) ≤
      (J.card:ℝ)*B := by
  refine le_trans (b:=∑ t ∈ J, ∑ q ∈ moduli i j k x, weight q * |discrepancy S (f t) q a|) ?_
    ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))
  rw [sum_comm (s:=J)]
  refine sum_le_sum fun q _ => ?_
  have he : discrepancy S (fun m => ∑ t ∈ J, f t m) q a =
      ∑ t ∈ J, discrepancy S (f t) q a := by
    simp only [PreX.discrepancy_eq,mul_sum]
    exact sum_comm
  rw [he,←mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by unfold PreX.weight; positivity)

theorem mesh_cap (hx : 1 ≤ x) (hl : 6 ≤ Real.log x)
    (hR : 1 ≤ R) {e : ℕ} (he : (R:ℝ) ≤ (Real.log x)^e) :
    ((smoothKeys x R).card:ℝ) ≤ (Real.log x)^((e+2)*3) := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hL : Real.log (2*(x:ℝ)) ≤ 2*Real.log x := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 : 1 ≤ Real.log x := by linarith
  have h2 : 1 ≤ Real.log x ^ e := one_le_pow₀ h1
  rw [smooth_count,Nat.cast_pow,pow_mul]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((partition hx hR).1.trans ?_) _
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 2))
    he (Nat.cast_nonneg _) (by have := zero_lt_one.trans_le h1; positivity)
  rw [pow_add]
  have h4 : 4*Real.log x+2 ≤ Real.log x^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h4 (zero_le_one.trans h2)]

theorem unhit_cubes_paid (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : ExtY.Legal T j k) (i : Owner) (hr : (actualRow T).1 ≤ 534000) (e κ : ℕ)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ),
    ExtY.Projects (root x) ω a →
    ∀ A R : ℕ, 44 ≤ A → 32 ≤ R → (R:ℝ) ≤ (Real.log x)^e →
    ∀ s ∈ activeTriples T i x A,
      (∀ b ∈ smoothKeys x R, (kept T i x A R s b).Nonempty → longPairs T x R b →
        shortInput T x (kept T i x A R s b)) →
      (∀ t : Triple, P t ≤ x^3 → PreSecond.CRT t a) →
      (∑ q ∈ moduli i j k x, weight q * |discrepancy (Icc 1 (3*x))
        (unhitCubes T i x A R s) q a|) ≤ C*x/(Real.log x)^(39+κ) := by
  let D := (e+2)*3
  obtain ⟨C,hC,h⟩ := smooth_single hDK hl i hr e (κ+D) hK hw hf hρ
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 6)]
    with x hp hx hl'
  intro ω a hω A R hA hR he s hs hsy hcrt
  have hL : 6 ≤ Real.log x := hl'
  have h1 : 0 < Real.log x := by linarith
  let f (b : Coords) := signedCube R b.1 b.2.1 b.2.2
    (kept T i x A R s b) (triCoeff T i x A s)
  refine (collect_discrepancies (smoothKeys x R) (Icc 1 (3*x)) f i j k x a
    (fun b hb => hp ω a hω A R hA hR he s hs b (hsy b hb) hcrt)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mesh_cap hx hL (by omega) he) (by positivity)).trans_eq ?_
  rw [←Nat.add_assoc,pow_add _ (39+κ)]
  unfold D
  field_simp

#print axioms collect_discrepancies
#print axioms mesh_cap
#print axioms unhit_cubes_paid
end PrimeGap37.PreUX
