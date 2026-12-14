import Target168ExtFFibre

/-! target168_rough_colouring.md §2, display (1).  The complete finite
bound on the original `GateAuditCenter.analytic`:

  |analytic(T,trial,i,j,k,x,W,b0)| ≤ C^2 · (M/R)^74 · R^36 · φ(W) · log x / x
      · E_ω ∑_{S ∈ S_jk} 108^{|S|} · |D_T(ω,S)|,

with `M = fullMass x W`, `R = BR x W`, `E_ω` the average over all
colourings and `S_jk` the family of supports produced by compatible hit
tables with nonzero coefficient product and nonzero amplitude.  The
normalisation is the original `GateAuditCenter.normalization`, the
coefficient bound is the original `coeff_bound` and the pair sum is
enlarged by the original `key_injective` through `fibre_bound`.  No
distribution estimate is assumed here. -/

open Finset
open scoped Classical

namespace PrimeGap37.ExtF

open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Others BR Pscale)
open Local (Index)
open Mass (fullMass)
open GateAuditOrdinary (Trial mother)
open GateAuditSel (smallSlot)
open GateAuditCenter (Hits support modulus Word Key amp weight Item key coeff analytic
  discrepancy label window Test ratio ratio_pos coeff_bound normalization compatible)

noncomputable section

/-- The family of supports produced by compatible hit tables with nonzero
coefficient product and nonzero amplitude on the actual retained pair. -/
def supportFamily (x w : ℕ) (i : Owner) (t : Trial) (j k : ℕ) : Finset (Finset (Index x w)) :=
  ((univ : Finset (Hits x w)).filter (fun e =>
    ∃ u v : Item i x w, coeff t (smallSlot j) u * coeff t (smallSlot k) v ≠ 0 ∧
      amp (key u) (key v) e ≠ 0 ∧ compatible (key u) (key v) e)).image support

theorem mem_supportFamily {x w : ℕ} {i : Owner} {t : Trial} {j k : ℕ}
    {u v : Item i x w} {e : Hits x w}
    (hc : coeff t (smallSlot j) u * coeff t (smallSlot k) v ≠ 0)
    (ha : amp (key u) (key v) e ≠ 0)
    (hcomp : compatible (key u) (key v) e) :
    support e ∈ supportFamily x w i t j k := by
  refine mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ e, ⟨u, v, hc, ha, hcomp⟩⟩, rfl⟩

/-- A sum over a type is a sum over the supports of its elements. -/
theorem sum_eq_sum_supports {x w : ℕ} {ι : Type*} [Fintype ι]
    (supp : ι → Finset (Index x w)) (T : Finset (Finset (Index x w))) (f : ι → ℝ)
    (h : ∀ e, f e ≠ 0 → supp e ∈ T) :
    (∑ e, f e) = ∑ S ∈ T, ∑ e, if supp e = S then f e else 0 := by
  have h1 : (∑ e, f e) = ∑ e, if supp e ∈ T then f e else 0 := by
    refine sum_congr rfl fun e _ => ?_
    by_cases he : supp e ∈ T
    · rw [ite_eq_left he]
    · rw [ite_eq_right he]
      by_contra hne
      exact he (h e hne)
  rw [h1, sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : supp e ∈ T
  · rw [ite_eq_left he]
    have hsum : (∑ S ∈ T, if supp e = S then f e else 0) = f e := by
      rw [sum_eq_single (supp e)]
      · exact ite_eq_left rfl
      · intro S _ hne
        exact ite_eq_right hne.symm
      · intro h'
        exact absurd he h'
    exact hsum.symm
  · rw [ite_eq_right he]
    exact (sum_eq_zero fun S hS => ite_eq_right (fun h => he (by rw [h]; exact hS))).symm

/-- Reordering of a four-fold sum. -/
theorem sum_swap4 {α β γ δ : Type*} (sa : Finset α) (sb : Finset β) (sc : Finset γ)
    (sd : Finset δ) (f : α → β → γ → δ → ℝ) :
    (∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, ∑ d ∈ sd, f a b c d) =
      ∑ c ∈ sc, ∑ d ∈ sd, ∑ a ∈ sa, ∑ b ∈ sb, f a b c d := by
  have h1 : (∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc, ∑ d ∈ sd, f a b c d) =
      ∑ a ∈ sa, ∑ c ∈ sc, ∑ b ∈ sb, ∑ d ∈ sd, f a b c d :=
    sum_congr rfl fun a _ => sum_comm
  have h2 : (∑ a ∈ sa, ∑ c ∈ sc, ∑ b ∈ sb, ∑ d ∈ sd, f a b c d) =
      ∑ c ∈ sc, ∑ a ∈ sa, ∑ b ∈ sb, ∑ d ∈ sd, f a b c d := sum_comm
  have h3 : (∑ c ∈ sc, ∑ a ∈ sa, ∑ b ∈ sb, ∑ d ∈ sd, f a b c d) =
      ∑ c ∈ sc, ∑ a ∈ sa, ∑ d ∈ sd, ∑ b ∈ sb, f a b c d :=
    sum_congr rfl fun c _ => sum_congr rfl fun a _ => sum_comm
  have h4 : (∑ c ∈ sc, ∑ a ∈ sa, ∑ d ∈ sd, ∑ b ∈ sb, f a b c d) =
      ∑ c ∈ sc, ∑ d ∈ sd, ∑ a ∈ sa, ∑ b ∈ sb, f a b c d :=
    sum_congr rfl fun c _ => sum_comm
  exact h1.trans (h2.trans (h3.trans h4))

/-- The constant of display (1): `R⁻¹^36 · ((C · M/R)^2 · M^72) = C^2 · (M/R)^74 · R^36`. -/
theorem const_identity {M R C x φ l K : ℝ} (hR : R ≠ 0) :
    R⁻¹ ^ 36 * (φ * (l / x)) * K⁻¹ * ((C * (M / R)) ^ 2 * M ^ 72) =
      C ^ 2 * (M / R) ^ 74 * R ^ 36 * φ * l / x * K⁻¹ := by
  have hcore : R⁻¹ ^ 36 * ((C * (M / R)) ^ 2 * M ^ 72) = C ^ 2 * (M / R) ^ 74 * R ^ 36 := by
    field_simp
  calc R⁻¹ ^ 36 * (φ * (l / x)) * K⁻¹ * ((C * (M / R)) ^ 2 * M ^ 72)
      = (R⁻¹ ^ 36 * ((C * (M / R)) ^ 2 * M ^ 72)) * (φ * (l / x) * K⁻¹) := by ring
    _ = C ^ 2 * (M / R) ^ 74 * R ^ 36 * (φ * (l / x) * K⁻¹) := by rw [hcore]
    _ = C ^ 2 * (M / R) ^ 74 * R ^ 36 * φ * l / x * K⁻¹ := by ring

/-- The colouring term of one pair and one hit table. -/
private def fibreTerm (q : Test) (i : Owner) (x w r : ℕ) (hw : 0 < w)
    (u v : Item i x w) (ω : Colour x w i) (e : Hits x w) : ℝ :=
  (36 : ℝ) ^ ((support e).card) *
    (if assigned ω (key u) (key v) e then |amp (key u) (key v) e| *
      |classDiscrepancy q i x w r ω hw (support e)| else 0)

/-- Display (1) of target168_rough_colouring.md §2. -/
theorem analytic_bound (q : Test) (t : Trial) (i : Owner) (j k x w r : ℕ)
    (hx : 1 < x) (hw : 0 < w) (hp : ∀ p : Index x w, 168 < p.val)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ rt : Harmonic.Roots x, |mother t w rt| ≤ C) :
    |analytic q t i j k x w r| ≤
      C ^ 2 * (fullMass x w / BR x w) ^ 74 * (BR x w) ^ 36 * (w.totient : ℝ) * Real.log x / x *
        ((36 : ℝ) ^ (Fintype.card (Index x w)))⁻¹ *
        ∑ ω : Colour x w i, ∑ S ∈ supportFamily x w i t j k,
          (108 : ℝ) ^ S.card * |classDiscrepancy q i x w r ω hw S| := by
  let P := Fintype.card (Index x w)
  let cj : Item i x w → ℝ := fun u => coeff t (smallSlot j) u
  let ck : Item i x w → ℝ := fun v => coeff t (smallSlot k) v
  let N := ∑ u : Item i x w, ∑ v : Item i x w, cj u * ck v *
    ∑ e, amp (key u) (key v) e * discrepancy q i r (key u) (key v) e
  have hB : 0 < BR x w := Harmonic.BR_pos hx hw
  have hφ : 0 < (w.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hw
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hratio : 0 ≤ C * ratio x w := mul_nonneg hc (ratio_pos hx hw).le
  have hcj : ∀ u : Item i x w, |cj u| ≤ C * ratio x w :=
    fun u => coeff_bound t (smallSlot j) u hx hw hc hf
  have hck : ∀ v : Item i x w, |ck v| ≤ C * ratio x w :=
    fun v => coeff_bound t (smallSlot k) v hx hw hc hf
  have hN : |N| ≤ ∑ u : Item i x w, ∑ v : Item i x w, |cj u| * |ck v| *
      ∑ e : Hits x w, |amp (key u) (key v) e| * |discrepancy q i r (key u) (key v) e| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun e _ => abs_mul _ _))
  have havg : ∀ u v : Item i x w, ∀ e : Hits x w,
      amp (key u) (key v) e * discrepancy q i r (key u) (key v) e =
        ((36 : ℝ) ^ P)⁻¹ * ∑ ω : Colour x w i, (36 : ℝ) ^ ((support e).card) *
          (if assigned ω (key u) (key v) e then amp (key u) (key v) e *
            classDiscrepancy q i x w r ω hw (support e) else 0) := by
    intro u v e
    have h := colouring_average q r hx hw hp (key u) (key v) e
    calc amp (key u) (key v) e * discrepancy q i r (key u) (key v) e
        = ((36 : ℝ) ^ P)⁻¹ * ((36 : ℝ) ^ P *
            (amp (key u) (key v) e * discrepancy q i r (key u) (key v) e)) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ = ((36 : ℝ) ^ P)⁻¹ * ∑ ω : Colour x w i, (36 : ℝ) ^ ((support e).card) *
            (if assigned ω (key u) (key v) e then amp (key u) (key v) e *
              classDiscrepancy q i x w r ω hw (support e) else 0) := by rw [h]
  have hBv : ∀ u v : Item i x w,
      (∑ e : Hits x w, |amp (key u) (key v) e| * |discrepancy q i r (key u) (key v) e|) ≤
        ((36 : ℝ) ^ P)⁻¹ * ∑ ω : Colour x w i, ∑ e : Hits x w,
          fibreTerm q i x w r hw u v ω e := by
    intro u v
    have h1 : (∑ e : Hits x w, |amp (key u) (key v) e| * |discrepancy q i r (key u) (key v) e|) =
        ∑ e, |amp (key u) (key v) e * discrepancy q i r (key u) (key v) e| :=
      sum_congr rfl fun e _ => (abs_mul _ _).symm
    rw [h1]
    have h2 : ∀ e : Hits x w,
        |amp (key u) (key v) e * discrepancy q i r (key u) (key v) e| ≤
          ((36 : ℝ) ^ P)⁻¹ * ∑ ω : Colour x w i, fibreTerm q i x w r hw u v ω e := by
      intro e
      rw [havg u v e, abs_mul, abs_of_pos (by positivity : 0 < ((36 : ℝ) ^ P)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
      unfold fibreTerm
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 36 ^ ((support e).card))]
      by_cases hω : assigned ω (key u) (key v) e
      · rw [ite_eq_left hω, ite_eq_left hω, abs_mul]
      · rw [ite_eq_right hω, ite_eq_right hω, abs_zero, mul_zero]
    calc (∑ e, |amp (key u) (key v) e * discrepancy q i r (key u) (key v) e|)
        ≤ ∑ e, ((36 : ℝ) ^ P)⁻¹ * ∑ ω : Colour x w i, fibreTerm q i x w r hw u v ω e :=
          sum_le_sum fun e _ => h2 e
      _ = ((36 : ℝ) ^ P)⁻¹ * ∑ e, ∑ ω : Colour x w i, fibreTerm q i x w r hw u v ω e := by
          rw [← mul_sum]
      _ = ((36 : ℝ) ^ P)⁻¹ * ∑ ω : Colour x w i, ∑ e, fibreTerm q i x w r hw u v ω e := by
          rw [sum_comm]
  have hC : ∀ u v : Item i x w, ∀ ω : Colour x w i,
      |cj u| * |ck v| * (∑ e, fibreTerm q i x w r hw u v ω e) =
        ∑ S ∈ supportFamily x w i t j k, |cj u| * |ck v| *
          ∑ e, if support e = S then fibreTerm q i x w r hw u v ω e else 0 := by
    intro u v ω
    by_cases hcz : cj u * ck v = 0
    · have h0 : |cj u| * |ck v| = 0 := by rw [← abs_mul, hcz, abs_zero]
      simp [h0]
    · have hsup : ∀ e, fibreTerm q i x w r hw u v ω e ≠ 0 →
          support e ∈ supportFamily x w i t j k := by
        intro e hne
        have hω : assigned ω (key u) (key v) e := by
          by_contra h
          apply hne
          simp [fibreTerm, h]
        have hamp : amp (key u) (key v) e ≠ 0 := by
          intro h
          apply hne
          simp [fibreTerm, hω, h]
        have hcomp : compatible (key u) (key v) e := by
          intro p h1 h2
          obtain ⟨ha, hb⟩ := hω p
          rw [ha h1, hb h2]
        exact mem_supportFamily hcz hamp hcomp
      rw [sum_eq_sum_supports support (supportFamily x w i t j k) _ hsup, mul_sum]
  have hE : ∀ ω : Colour x w i, ∀ S ∈ supportFamily x w i t j k,
      (∑ u : Item i x w, ∑ v : Item i x w, |cj u| * |ck v| *
        ∑ e : Hits x w, if support e = S then fibreTerm q i x w r hw u v ω e else 0) ≤
      |classDiscrepancy q i x w r ω hw S| *
        ((C * ratio x w) ^ 2 * ((108 : ℝ) ^ S.card * (fullMass x w) ^ 72)) := by
    intro ω S _
    have hF : ∀ u v : Item i x w,
        (∑ e : Hits x w, if support e = S then fibreTerm q i x w r hw u v ω e else 0) =
          |classDiscrepancy q i x w r ω hw S| *
            ∑ e : Hits x w, if support e = S then (36 : ℝ) ^ S.card *
              (if assigned ω (key u) (key v) e then |amp (key u) (key v) e| else 0) else 0 := by
      intro u v
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : support e = S
      · rw [ite_eq_left he, ite_eq_left he]
        unfold fibreTerm
        rw [he]
        by_cases hω : assigned ω (key u) (key v) e
        · rw [ite_eq_left hω, ite_eq_left hω]
          ring
        · rw [ite_eq_right hω, ite_eq_right hω]
          ring
      · rw [ite_eq_right he, ite_eq_right he, mul_zero]
    have hfib : (∑ u : Item i x w, ∑ v : Item i x w, ∑ e : Hits x w,
          if support e = S then (36 : ℝ) ^ S.card *
            (if assigned ω (key u) (key v) e then |amp (key u) (key v) e| else 0) else 0) ≤
        (108 : ℝ) ^ S.card * (fullMass x w) ^ 72 := by
      have h := fibre_bound ω S (fun p => by have h' := hp p; exact_mod_cast (by omega : 1 < p.val))
      refine le_trans (le_of_eq ?_) h
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun e _ => ?_
      by_cases he : support e = S
      · rw [ite_eq_left he, ite_eq_left he]
        by_cases hω : assigned ω (key u) (key v) e
        · rw [ite_eq_left hω, ite_eq_left hω]
          ring
        · rw [ite_eq_right hω, ite_eq_right hω]
          ring
      · rw [ite_eq_right he, ite_eq_right he]
    calc (∑ u : Item i x w, ∑ v : Item i x w, |cj u| * |ck v| *
          ∑ e : Hits x w, if support e = S then fibreTerm q i x w r hw u v ω e else 0)
        = ∑ u : Item i x w, ∑ v : Item i x w, |cj u| * |ck v| *
            (|classDiscrepancy q i x w r ω hw S| *
              ∑ e : Hits x w, if support e = S then (36 : ℝ) ^ S.card *
                (if assigned ω (key u) (key v) e then |amp (key u) (key v) e| else 0) else 0) := by
          refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hF u v]
      _ = |classDiscrepancy q i x w r ω hw S| * ∑ u : Item i x w, ∑ v : Item i x w,
            |cj u| * |ck v| * ∑ e : Hits x w, if support e = S then (36 : ℝ) ^ S.card *
              (if assigned ω (key u) (key v) e then |amp (key u) (key v) e| else 0) else 0 := by
          simp only [Finset.mul_sum]
          refine sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
            sum_congr rfl fun e _ => by ring
      _ ≤ |classDiscrepancy q i x w r ω hw S| * ∑ u : Item i x w, ∑ v : Item i x w,
            (C * ratio x w) * (C * ratio x w) * ∑ e : Hits x w,
            if support e = S then (36 : ℝ) ^ S.card *
              (if assigned ω (key u) (key v) e then |amp (key u) (key v) e| else 0) else 0 := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hcj u) (hck v) (abs_nonneg _) hratio) (by positivity)
      _ = |classDiscrepancy q i x w r ω hw S| * ((C * ratio x w) ^ 2 *
            ∑ u : Item i x w, ∑ v : Item i x w, ∑ e : Hits x w,
            if support e = S then (36 : ℝ) ^ S.card *
              (if assigned ω (key u) (key v) e then |amp (key u) (key v) e| else 0) else 0) := by
          simp only [Finset.mul_sum]
          refine sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
            sum_congr rfl fun e _ => by ring
      _ ≤ |classDiscrepancy q i x w r ω hw S| * ((C * ratio x w) ^ 2 *
            ((108 : ℝ) ^ S.card * (fullMass x w) ^ 72)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfib (by positivity)) (abs_nonneg _)
  have hD : |N| ≤ ((36 : ℝ) ^ P)⁻¹ * ∑ ω : Colour x w i, ∑ S ∈ supportFamily x w i t j k,
      |classDiscrepancy q i x w r ω hw S| *
        ((C * ratio x w) ^ 2 * ((108 : ℝ) ^ S.card * (fullMass x w) ^ 72)) := by
    calc |N|
        ≤ ∑ u : Item i x w, ∑ v : Item i x w, |cj u| * |ck v| *
            ∑ e : Hits x w, |amp (key u) (key v) e| * |discrepancy q i r (key u) (key v) e| := hN
      _ ≤ ∑ u : Item i x w, ∑ v : Item i x w, |cj u| * |ck v| *
            (((36 : ℝ) ^ P)⁻¹ * ∑ ω : Colour x w i, ∑ e : Hits x w,
              fibreTerm q i x w r hw u v ω e) := by
          refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
          exact mul_le_mul_of_nonneg_left (hBv u v) (by positivity)
      _ = ((36 : ℝ) ^ P)⁻¹ * ∑ u : Item i x w, ∑ v : Item i x w, ∑ ω : Colour x w i,
            |cj u| * |ck v| * ∑ e : Hits x w, fibreTerm q i x w r hw u v ω e := by
          simp only [Finset.mul_sum]
          refine sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
            sum_congr rfl fun ω _ => sum_congr rfl fun e _ => by ring
      _ = ((36 : ℝ) ^ P)⁻¹ * ∑ u : Item i x w, ∑ v : Item i x w, ∑ ω : Colour x w i,
            ∑ S ∈ supportFamily x w i t j k, |cj u| * |ck v| *
              ∑ e : Hits x w, if support e = S then fibreTerm q i x w r hw u v ω e else 0 := by
          refine congrArg _ (sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
            sum_congr rfl fun ω _ => hC u v ω)
      _ = ((36 : ℝ) ^ P)⁻¹ * ∑ ω : Colour x w i, ∑ S ∈ supportFamily x w i t j k,
            ∑ u : Item i x w, ∑ v : Item i x w, |cj u| * |ck v| *
              ∑ e : Hits x w, if support e = S then fibreTerm q i x w r hw u v ω e else 0 := by
          refine congrArg _ ?_
          exact sum_swap4 univ univ univ (supportFamily x w i t j k)
            (fun u v ω S => |cj u| * |ck v| *
              ∑ e : Hits x w, if support e = S then fibreTerm q i x w r hw u v ω e else 0)
      _ ≤ ((36 : ℝ) ^ P)⁻¹ * ∑ ω : Colour x w i, ∑ S ∈ supportFamily x w i t j k,
            |classDiscrepancy q i x w r ω hw S| *
              ((C * ratio x w) ^ 2 * ((108 : ℝ) ^ S.card * (fullMass x w) ^ 72)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine sum_le_sum fun ω _ => sum_le_sum fun S hS => hE ω S hS
  have hP : analytic q t i j k x w r =
      (BR x w)⁻¹ ^ 36 * ((w.totient : ℝ) * (Real.log x / x)) * N := by
    have hnorm := normalization hx hw
    have hφ0 : (w.totient : ℝ) ≠ 0 := hφ.ne'
    have hPs : (BR x w)⁻¹ ^ 36 * (Pscale x w)⁻¹ = Real.log x / x * (w.totient : ℝ) := by
      have h1 : (BR x w)⁻¹ ^ 36 * ((w.totient : ℝ))⁻¹ * (Pscale x w)⁻¹ = Real.log x / x := by
        rwa [← div_eq_mul_inv, ← div_eq_mul_inv]
      calc (BR x w)⁻¹ ^ 36 * (Pscale x w)⁻¹
          = (BR x w)⁻¹ ^ 36 * (Pscale x w)⁻¹ * (((w.totient : ℝ))⁻¹ * (w.totient : ℝ)) := by
              rw [inv_mul_cancel₀ hφ0, mul_one]
        _ = ((BR x w)⁻¹ ^ 36 * ((w.totient : ℝ))⁻¹ * (Pscale x w)⁻¹) * (w.totient : ℝ) := by ring
        _ = Real.log x / x * (w.totient : ℝ) := by rw [h1]
    rw [analytic, div_eq_mul_inv]
    calc (BR x w)⁻¹ ^ 72 * N * (Pscale x w)⁻¹
        = (BR x w)⁻¹ ^ 36 * N * ((BR x w)⁻¹ ^ 36 * (Pscale x w)⁻¹) := by ring
      _ = (BR x w)⁻¹ ^ 36 * N * (Real.log x / x * (w.totient : ℝ)) := by rw [hPs]
      _ = (BR x w)⁻¹ ^ 36 * ((w.totient : ℝ) * (Real.log x / x)) * N := by ring
  have hpre : 0 ≤ (BR x w)⁻¹ ^ 36 * ((w.totient : ℝ) * (Real.log x / x)) :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hB.le) 36)
      (mul_nonneg hφ.le (div_nonneg hl.le hx0.le))
  have hconst : (∑ ω : Colour x w i, ∑ S ∈ supportFamily x w i t j k,
      |classDiscrepancy q i x w r ω hw S| *
        ((C * ratio x w) ^ 2 * ((108 : ℝ) ^ S.card * (fullMass x w) ^ 72))) =
      (C * ratio x w) ^ 2 * (fullMass x w) ^ 72 *
        ∑ ω : Colour x w i, ∑ S ∈ supportFamily x w i t j k,
          (108 : ℝ) ^ S.card * |classDiscrepancy q i x w r ω hw S| := by
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun ω _ => sum_congr rfl fun S _ => by ring
  calc |analytic q t i j k x w r|
      = (BR x w)⁻¹ ^ 36 * ((w.totient : ℝ) * (Real.log x / x)) * |N| := by
          rw [hP, abs_mul, abs_of_nonneg hpre]
    _ ≤ (BR x w)⁻¹ ^ 36 * ((w.totient : ℝ) * (Real.log x / x)) *
          (((36 : ℝ) ^ P)⁻¹ * ∑ ω : Colour x w i, ∑ S ∈ supportFamily x w i t j k,
            |classDiscrepancy q i x w r ω hw S| *
              ((C * ratio x w) ^ 2 * ((108 : ℝ) ^ S.card * (fullMass x w) ^ 72))) :=
        mul_le_mul_of_nonneg_left hD hpre
    _ = ((BR x w)⁻¹ ^ 36 * ((w.totient : ℝ) * (Real.log x / x)) * ((36 : ℝ) ^ P)⁻¹ *
          ((C * ratio x w) ^ 2 * (fullMass x w) ^ 72)) *
          ∑ ω : Colour x w i, ∑ S ∈ supportFamily x w i t j k,
            (108 : ℝ) ^ S.card * |classDiscrepancy q i x w r ω hw S| := by
        rw [hconst]
        ring
    _ = C ^ 2 * (fullMass x w / BR x w) ^ 74 * (BR x w) ^ 36 * (w.totient : ℝ) * Real.log x / x *
          ((36 : ℝ) ^ P)⁻¹ *
          ∑ ω : Colour x w i, ∑ S ∈ supportFamily x w i t j k,
            (108 : ℝ) ^ S.card * |classDiscrepancy q i x w r ω hw S| := by
        have h := const_identity (M := fullMass x w) (R := BR x w) (C := C) (x := x)
          (φ := (w.totient : ℝ)) (l := Real.log x) (K := (36 : ℝ) ^ P) hB.ne'
        have h' : (BR x w)⁻¹ ^ 36 * ((w.totient : ℝ) * (Real.log x / x)) * ((36 : ℝ) ^ P)⁻¹ *
            ((C * ratio x w) ^ 2 * (fullMass x w) ^ 72) =
            C ^ 2 * (fullMass x w / BR x w) ^ 74 * (BR x w) ^ 36 * (w.totient : ℝ) *
              Real.log x / x * ((36 : ℝ) ^ P)⁻¹ := by
          rw [ratio]
          exact h
        rw [h']

#print axioms supportFamily
#print axioms mem_supportFamily
#print axioms sum_eq_sum_supports
#print axioms sum_swap4
#print axioms const_identity
#print axioms analytic_bound

end
end PrimeGap37.ExtF
