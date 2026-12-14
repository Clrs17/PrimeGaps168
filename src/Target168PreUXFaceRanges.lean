import Target168PreUXFaceGuard
import Target168PreLargeGate

/-! Actual finite list of lower and upper thresholds. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughLabel (a lam edge zeta)
variable {x R m k : ℕ} {y : ℝ}

def lowFaces := faces.filter fun t => t ≤ 0.449
def upperFaces := faces.filter fun t => 0.55 ≤ t
def byFace (x R m : ℕ) (u : Finset ℝ) :=
  ∃ t ∈ u, ∃ d : ℕ, d ∣ m ∧ |(d:ℝ)-(x:ℝ)^t| ≤ 44/(R:ℝ)*(x:ℝ)^t

def faceSet (x : ℕ) (δ : ℝ) (t : ℝ) : Finset ℕ :=
  (Icc 1 (3*x)).filter fun d : ℕ => |(d:ℝ)-(x:ℝ)^t| ≤ δ*(x:ℝ)^t

theorem face_row_range (hk : k < 18) :
    0.4 ≤ a k ∧ a k ≤ 0.449 ∧
    0.089 ≤ lam k ∧ lam k ≤ 0.2 ∧
    0.089 ≤ edge k ∧ edge k ≤ 0.4 ∧
    0.089 ≤ zeta k ∧ zeta k ≤ 0.4 := by
  have hu : 0 ≤ RoughLabel.u k ∧ RoughLabel.u k ≤ 0.14 := by
    interval_cases k <;> norm_num [RoughLabel.u,RoughSchedule.read,RoughSchedule.grid]
  obtain ⟨_,_,ha,ha',_,_,_,h1,h2,_⟩ := RoughLabel.index_valid hk
  change 0.4 ≤ a k at ha
  change a k ≤ 0.44858 at ha'
  change lam k < zeta k at h1
  change zeta k < 2*lam k at h2
  have hr := RoughLabel.lambda_large hk
  have hl : lam k ≤ 0.2 := by unfold lam; linarith
  unfold edge
  exact ⟨ha,by linarith,hr.le,hl,by linarith,by linarith,by linarith,by linarith⟩

theorem face_ranges (h : y ∈ faces) :
    (0.089 ≤ y ∧ y ≤ 0.449) ∨ (0.55 ≤ y ∧ y ≤ 1) := by
  rw [faces,mem_union,mem_biUnion] at h
  rcases h with hh|⟨k,hk,hh⟩
  · simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl|rfl <;> norm_num
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh'⟩ := face_row_range (mem_range.mp hk)
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl
  · left; constructor <;> linarith
  · left; constructor <;> linarith
  · left; constructor <;> linarith
  · left; constructor <;> linarith
  right; constructor <;> linarith

theorem byFace_split (h : onGate x R m) : byFace x R m lowFaces ∨ byFace x R m upperFaces := by
  obtain ⟨t,ht,h'⟩ := h
  rcases face_ranges ht with hh|hh
  · exact Or.inl ⟨t,mem_filter.mpr ⟨ht,hh.2⟩,h'⟩
  exact Or.inr ⟨t,mem_filter.mpr ⟨ht,hh.1⟩,h'⟩

theorem face_id {C : Finset ℝ} {δ : ℝ} (hd : 44/(R:ℝ) ≤ δ)
    (hm : m ∈ Icc 1 (3*x)) (h : byFace x R m C) :
    PreX.exceptional (C.biUnion (faceSet x δ)) m = 1 := by
  obtain ⟨t,ht,d,h1,h2⟩ := h
  obtain ⟨hm,hu⟩ := mem_Icc.mp hm
  have hh : d ∈ faceSet x δ t := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h1 hm,(Nat.le_of_dvd hm h1).trans hu⟩,
      h2.trans (mul_le_mul_of_nonneg_right hd (by positivity))⟩
  exact ite_eq_left ⟨d,mem_biUnion.mpr ⟨t,ht,hh⟩,h1⟩

theorem face_event (D : ℕ) :
    ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log x ∧ (faces.card:ℝ) ≤ Real.log x ∧
    44 / Real.log x^(D+2) ≤ 1/2 ∧
    (∀ t ∈ lowFaces, 0 < (x:ℝ)^t ∧ 1 ≤ (44/Real.log x^(D+2))*(x:ℝ)^t ∧
      ∀ d ∈ faceSet x (44/Real.log x^(D+2)) t, (d:ℝ) ≤ (x:ℝ)^(0.46:ℝ)) ∧
    (∀ t ∈ upperFaces, (x:ℝ)^(0.54:ℝ) ≤ (x:ℝ)^t ∧ (x:ℝ)^t ≤ 3*x) := by
  have hpow := (isLittleO_log_rpow_rpow_atTop ((D+2:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 0.089)).eventuallyLE
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hn.eventually hpow,(Real.tendsto_log_atTop.comp hn).eventually
    (eventually_ge_atTop (max 88 (faces.card:ℝ))),((tendsto_rpow_atTop
      (by norm_num : (0:ℝ) < 0.01)).comp hn).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 1] with x hL hl hx2 hx
  change max 88 (faces.card:ℝ) ≤ Real.log x at hl
  change (2:ℝ) ≤ (x:ℝ)^(0.01:ℝ) at hx2
  obtain ⟨h88,hf⟩ := max_le_iff.mp hl
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hl1 : 1 ≤ Real.log x := by linarith
  have h0 := zero_lt_one.trans_le hl1
  have h4 : 88 ≤ Real.log x^(D+2) := h88.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hl1 (show 1 ≤ D+2 by omega))
  have hδ : 44 / Real.log x^(D+2) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx0 _),
    Real.rpow_natCast] at hL
  refine ⟨hl1,hf,hδ,?_,?_⟩
  · intro t ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    have hb : 0.089 ≤ t := (face_ranges ht).elim And.left (fun h => by linarith [h.1])
    have h1 := ((le_abs_self _).trans hL).trans (Real.rpow_le_rpow_of_exponent_le hx1.le hb)
    refine ⟨by positivity,?_,?_⟩
    · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith [Real.rpow_nonneg (Nat.cast_nonneg x) t]
    intro d hd
    have h := (abs_le.mp (mem_filter.mp hd).2).2
    have hh := mul_le_mul_of_nonneg_right hδ (Real.rpow_nonneg (Nat.cast_nonneg x) t)
    calc
      _ ≤ 2*(x:ℝ)^t := by linarith [Real.rpow_nonneg (Nat.cast_nonneg x) t]
      _ ≤ (x:ℝ)^(0.01:ℝ)*(x:ℝ)^t := mul_le_mul_of_nonneg_right hx2 (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  intro t ht
  obtain ⟨ht,hs⟩ := mem_filter.mp ht
  have hb : t ≤ 1 := (face_ranges ht).elim (fun h => by linarith [h.2]) And.right
  exact ⟨Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith),
    (Real.rpow_le_rpow_of_exponent_le hx1.le hb).trans (by rw [Real.rpow_one]; linarith)⟩

#print axioms face_row_range
#print axioms face_ranges
#print axioms byFace_split
#print axioms face_id
#print axioms face_event
end PrimeGap37.PreUX
