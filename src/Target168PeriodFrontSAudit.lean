import Mathlib

/-! research/dhl38/target168_periodfront_saudit.md §§2–3.
Physical log_x widths after the three genuine choices of
target168_gateaudit.md, including the .09160 reserve. -/

namespace PrimeGap37.PeriodFront.SAudit

def First (dual : Bool) (q γ : ℝ) : ℝ :=
  if dual then max 0 (0.5 - γ - 0.000002) else 1-q-γ-0.000002

def Joint (dual : Bool) (v : ℝ) : ℝ := if dual then 2*v else v

def Excess (dual : Bool) (d e : ℝ) : ℝ :=
  if dual then 2*d+e+0.000009 else d+0.000003

structure Cell (H l a γ d e f : ℝ) (dual : Bool) : Prop where
  Hl : 0.524960 ≤ H
  Hu : H ≤ 0.538650
  ll : 0.515 ≤ l
  lu : l ≤ H
  al : 0.4 ≤ a
  au : a ≤ 0.45482
  slope : 4*H-1.7+0.000160 ≤ a
  gl : a-0.000007 ≤ γ
  gu : γ ≤ 0.5
  which : if dual then 0.46 ≤ γ else γ ≤ 0.46
  dp : 0 ≤ d
  de : d ≤ e
  du : d ≤ (H-l)/3+0.000004
  eu : e ≤ (H-l)/2+0.000004
  fv : f = H-l+0.000003

variable {H l a γ d e f q s v₀ σ h v b : ℝ} {dual : Bool}

theorem small_gate {p B : ℝ} (hH : 0.524960 ≤ H) (hB : B ≤ 0.356)
    (hp : p ≤ 0.09150) :
    3*p+B ≤ H ∨ (p ≤ 0.09150 ∧ B ≤ 0.366 ∧ B ≤ 0.30+p) := by
  by_cases h : p ≤ 0.05632
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨hp,by linarith,by linarith⟩

theorem first_target (hc : Cell H l a γ d e f dual)
    (hql : l ≤ q) (hqu : q ≤ l+0.000004) :
    0 ≤ First dual q γ ∧ First dual q γ ≤ q ∧
      0.4299 ≤ q-First dual q γ ∧ 0 ≤ q-γ-First dual q γ+e+0.000002 ∧
      0.38 ≤ γ-e-0.000002 := by
  rcases hc with ⟨_,_,_,_,_,_,_,_,_,hw,_,_,_,_,_⟩
  cases dual <;> simp only [First,Bool.false_eq_true,ite_false,ite_true] at *
  · repeat' apply And.intro
    all_goals linarith
  · have hpos : 0 ≤ max 0 (0.5-γ-0.000002) := le_max_left _ _
    rcases max_choice (0 : ℝ) (0.5-γ-0.000002) with hm|hm
    · rw [hm]
      repeat' apply And.intro
      all_goals linarith
    · rw [hm]
      repeat' apply And.intro
      all_goals linarith

theorem actual_excess (hc : Cell H l a γ d e f dual)
    (hs : First dual q γ - d ≤ s) (hs' : s ≤ First dual q γ) (hs0 : 0 ≤ s)
    (hv : q-γ-s+0.000002 ≤ v₀) (hv' : v₀ ≤ q-γ-s+e+0.000002)
    (hσ : σ = s+v₀-q+γ) (hh : h = 2*q-1+σ) :
    0.000002 ≤ σ ∧ σ ≤ e+0.000002 ∧
    0.000002 ≤ Joint dual v₀-h ∧ Joint dual v₀-h ≤ Excess dual d e-0.000001 := by
  have h1 : 0.000002 ≤ σ := by linarith
  have h2 : σ ≤ e+0.000002 := by linarith
  refine ⟨h1,h2,?_⟩
  have hd := hc.dp
  have hg := hc.gu
  cases dual <;> simp only [First,Joint,Excess,Bool.false_eq_true,ite_false,ite_true] at *
  · constructor <;> linarith
  · have hm : 0.5-γ-0.000002 ≤ max 0 (0.5-γ-0.000002) := le_max_right _ _
    rcases max_choice (0 : ℝ) (0.5-γ-0.000002) with he | he
    · rw [he] at hs hs' hm
      constructor <;> linarith
    · rw [he] at hs hs'
      constructor <;> linarith

def guardOne (t γ σ h v f : ℝ) : ℝ :=
  10*γ-6*t-3*σ-10*v-7*h-3*(f+0.000003)

def guardTwo (t γ σ h v f : ℝ) : ℝ :=
  10*γ-6*t-6*σ-7*v-4*h-3*(f+0.09160+0.000003)

set_option maxHeartbeats 1700000 in
theorem continuous (hc : Cell H l a γ d e f dual)
    (hqu : q ≤ l+0.000004) (hs : σ ≤ e+0.000003)
    (hh : h ≤ 2*q-1+σ) (hv : v ≤ h+Excess dual d e) :
    0.001142 ≤ guardOne q γ σ h v f ∧
    0.025952 ≤ guardTwo q γ σ h v f ∧
    0.300114 ≤ γ-h-v-0.000002 ∧
    0.303404 ≤ γ-σ-0.09160-0.000002 ∧
    σ < 0.02 ∧ 3*h < q ∧ 2*q-γ+σ < 1 ∧ q+σ < 2*γ ∧ 2*v < γ ∧
    h+v+f+0.000003 < γ := by
  rcases hc with ⟨_,_,_,_,_,_,_,_,_,hw,_,_,_,_,_⟩
  cases dual <;> simp only [guardOne,guardTwo,Excess,Bool.false_eq_true,ite_false,ite_true] at *
  all_goals repeat' apply And.intro
  all_goals linarith

def reserved (γ σ h v : ℝ) : ℝ := min (γ-h-v-0.000002) (γ-σ-0.09160-0.000002)

theorem witness_size (h1 : 0.300114 ≤ γ-h-v-0.000002)
    (h2 : 0.303404 ≤ γ-σ-0.09160-0.000002) :
    0.30 ≤ reserved γ σ h v ∧ 0.091602 ≤ γ-σ-reserved γ σ h v := by
  unfold reserved
  exact ⟨le_min (by linarith) (by linarith),by linarith [min_le_right (γ-h-v-0.000002) (γ-σ-0.09160-0.000002)]⟩

theorem peeled_power (h1 : 0.001142 ≤ guardOne q γ σ h v f)
    (h2 : 0.025952 ≤ guardTwo q γ σ h v f)
    (hl : reserved γ σ h v-f ≤ b) (hu : b ≤ reserved γ σ h v)
    (hg : 0.000001 ≤ v-h) :
    let u := 2*q-γ+σ+v
    let P := u+h+v-γ
    let C := u/2+h+v-γ
    (C < 0 → u/2+2*h-γ ≤ -0.000001) ∧
    (0 ≤ C → C+(b-P)/2 ≤ -0.000001 ∧
             C+(u-3*b)/4 ≤ -0.000001 ∧ C-(u-b)/4 ≤ -0.000001) := by
  dsimp only
  unfold guardOne at h1
  unfold guardTwo at h2
  unfold reserved at hl hu
  have hmax := hu.trans (min_le_left _ _)
  constructor
  · intro hC
    linarith
  · intro hC
    rcases min_choice (γ-h-v-0.000002) (γ-σ-0.09160-0.000002) with he|he
    all_goals rw [he] at hl
    all_goals repeat' apply And.intro
    all_goals linarith

end PrimeGap37.PeriodFront.SAudit

open PrimeGap37.PeriodFront.SAudit
#print axioms small_gate
#print axioms first_target
#print axioms actual_excess
#print axioms continuous
#print axioms witness_size
#print axioms peeled_power

