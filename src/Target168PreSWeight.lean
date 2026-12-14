import Target168PreSSign

/-! Bilinear §6, lines 218–224. Factor for the real coefficient m is
the original pair of colour and z coefficients times the two exact
ratios RQ²/(c P_w). The frequency-side coefficient is the c-face.
Both are bounded without choosing classes independently by modulus. -/
open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Bilinear PeriodFront.Window

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o : Outer.Label} {a : Assigned p S V G dual o} {χ : Palette G}
    {r₀ s₁ s₂ w w' E₁ d : ℕ}

def Scales.relative (p : Scales drift) (t : Entry) :=
  p.R*p.Q^2/((p.c:ℝ)*Outer.period t)

def AtRow.modulus (u : AtRow a χ r₀ s₁ s₂ w w' E₁ d) (z : Member → ℂ) :=
  (coef χ z u.t * conj (coef χ z u.t')) *
    ((p.relative u.t:ℂ)*(p.relative u.t':ℂ))

def faceWeight (c E M d₀ r₀ E₁ b i j w w' : ℕ) [NeZero c] (ℓ : ℤ) (k : Triple) :=
  face c (E*(M*d₀):ℕ) (d₀*(r₀*E₁):ℕ) b i j ℓ (det (detB w w') (detA w w') k)

theorem face_norm (c E M d₀ r₀ E₁ b i j w w' : ℕ) [NeZero c] (ℓ : ℤ) (k : Triple) :
    ‖faceWeight c E M d₀ r₀ E₁ b i j w w' ℓ k‖ ≤ 1 := by
  unfold faceWeight face
  dsimp only
  split
  · rw [ZMod.stdAddChar_apply,Circle.norm_coe]
  · simp

theorem Assigned.relative_le (a : Assigned p S V G dual o) {t : Entry} {y : Outer.Label}
    (ht : t ∈ cells S χ dual V o y) : 0 ≤ p.relative t ∧ p.relative t ≤ 1 := by
  have hr := p.hr
  have hh := (period_scale p.hr p.hq (row_facts ht).1 a.r a.q).1
  rw [(row_facts ht).2.2.1,← a.c] at hh
  have hq := p.hq
  have hp : 0 < (p.c:ℝ)*Outer.period t := lt_of_lt_of_le (by positivity) hh
  exact ⟨by unfold Scales.relative; positivity,(div_le_one hp).mpr hh⟩

theorem Assigned.leg_length (a : Assigned p S V G dual o) (dy : Dyadic p) {t : Entry}
    (ht : t ∈ entries S) :
    0 < first t * second t ∧ ((first t * second t:ℕ):ℝ) ≤ p.x^3 := by
  obtain ⟨hu,hv⟩ := a.held.positive ht
  obtain ⟨ht₁,ht₂,_⟩ := mem_entries.mp ht
  have h₁ : (first t:ℝ) ≤ 2*p.Q := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (a.q _ ht₁).2
  have h₂ : (second t:ℝ) ≤ 2*p.Q := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (a.q _ ht₂).2
  have hx := p.xone
  have hq : p.Q ≤ p.x := by
    rw [dy.hQ]
    have hs := (shifted dy.hinput dy.hbox).2.2.2.2.1
    exact (Real.rpow_le_rpow_of_exponent_le hx (show dy.t'-dy.γ+dy.σ' ≤ 1 from
      by linarith [dy.hinput.gu])).trans_eq (Real.rpow_one p.x)
  have hp := p.hq
  refine ⟨Nat.mul_pos (Nat.div_gcd_pos_of_pos_left _ hu)
    (Nat.div_gcd_pos_of_pos_right _ hv),?_⟩
  rw [Nat.cast_mul]
  calc
    _ ≤ (2*p.x)*(2*p.x) := mul_le_mul (h₁.trans (by gcongr)) (h₂.trans (by gcongr))
      (by positivity) (by positivity)
    _ = 4*p.x^2 := by ring
    _ ≤ p.x*p.x^2 := mul_le_mul_of_nonneg_right (by linarith [p.hx]) (sq_nonneg _)
    _ = _ := by ring

theorem row_coefficient :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Scales drift), Dyadic p →
      ∀ {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool} {o : Outer.Label}
        (_a : Assigned p S V G dual o) (χ : Palette G)
        (z : Member → ℂ), (∀ t ∈ S, ‖z t‖ = 1) →
        ∀ t ∈ entries S, ‖coef χ z t‖ ≤ K*p.x^drift := by
  have he := drift_pos
  obtain ⟨K,hK,h⟩ := PrimeGap186.exists_primeFactors_power_bound
    (by norm_num : (1:ℝ) ≤ 2) (by positivity : 0 < drift/3)
  refine ⟨K,hK,?_⟩
  intro p dy S V G dual o a χ z hz t ht
  obtain ⟨hu,hv⟩ := a.held.positive ht
  obtain ⟨hpos,hle⟩ := a.leg_length dy ht
  have hx := zero_lt_one.trans_le p.xone
  have hpow : ((first t*second t:ℕ):ℝ)^(drift/3) ≤ p.x^drift := by
    refine (Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ drift/3)).trans_eq ?_
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  rw [coef,norm_mul,legWeight,norm_mul,norm_star,hz _ (mem_entries.mp ht).1,
    hz _ (mem_entries.mp ht).2.1,one_mul,mul_one]
  exact (colour_bound χ hu hv).trans ((h _ hpos.ne').trans (mul_le_mul_of_nonneg_left hpow hK.le))

theorem modulus_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Scales drift), Dyadic p →
      ∀ {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool} {o : Outer.Label}
        {a : Assigned p S V G dual o} {χ : Palette G} {r₀ s₁ s₂ w w' E₁ d : ℕ}
        (u : AtRow a χ r₀ s₁ s₂ w w' E₁ d) (z : Member → ℂ), (∀ t ∈ S, ‖z t‖ = 1) →
        ‖u.modulus z‖ ≤ (K*p.x^drift)^2 := by
  obtain ⟨K,hK,h⟩ := row_coefficient
  refine ⟨K,hK,?_⟩
  intro p dy S V G dual o a χ r₀ s₁ s₂ w w' E₁ d u z hz
  have hx := p.xone
  obtain ⟨hl,hu⟩ := a.relative_le u.left
  obtain ⟨hl',hu'⟩ := a.relative_le u.right
  rw [AtRow.modulus,norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg hl',sq]
  exact (mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_left hl' hu).trans hu')).trans
    (mul_le_mul (h p dy a χ z hz _ (row_facts u.left).1)
      (h p dy a χ z hz _ (row_facts u.right).1) (by positivity) (by positivity))

#print axioms face_norm
#print axioms Assigned.relative_le
#print axioms Assigned.leg_length
#print axioms row_coefficient
#print axioms modulus_bound
end PrimeGap37.PreS
end
