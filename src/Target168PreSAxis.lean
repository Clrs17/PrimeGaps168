import Target168PreSFold

/-! Bilinear §5, point bounds on the actual c-line and the common
long Fourier factors. The masks for all primes of E are retained in
lineTest; equality on the c-class is used only for a cardinality bound. -/
open Finset
open scoped Classical SchwartzMap FourierTransform ComplexConjugate
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

theorem face_unit (c : ℕ) [NeZero c] (L r b : ZMod c) (i j : ℕ) (ℓ B : ℤ) :
    ‖face c L r b i j ℓ B‖ ≤ 1 := by
  unfold face
  dsimp only
  split
  · rw [ZMod.stdAddChar_apply,Circle.norm_coe]
  · simp

theorem residual_unit (c L d E : ℕ) (A ρ : Points) (B : ℤ) (n : ℕ) :
    ‖Outer.residual c L d E A ρ B n‖ ≤ 1 := by
  rw [Outer.residual,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  have h := Nat.prime_of_mem_primeFactors hp
  rw [polar,dite_eq_left h]
  let : Fact p.Prime := ⟨h⟩
  split
  · simp
  · rw [ZMod.stdAddChar_apply,Circle.norm_coe]

theorem line_card (c b d T : ℕ) (ρ : Points) (F : Finset ℕ) :
    ((Icc 1 T).filter (lineTest c b d ρ F)).card ≤ T/c + 1 := by
  let U := (Icc 1 T).filter (lineTest c b d ρ F)
  have hmem (n : ℕ) (hn : n ∈ U) : n/c ∈ range (T/c+1) :=
    mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
  have hinj : Set.InjOn (fun n : ℕ => n/c) (U:Set ℕ) := by
    intro n hn m hm he
    have hz : n%c = m%c := (ZMod.natCast_eq_natCast_iff n m c).mp
      ((mem_filter.mp hn).2.1.trans (mem_filter.mp hm).2.1.symm)
    calc
      n = n%c+c*(n/c) := (Nat.mod_add_div _ _).symm
      _ = m%c+c*(m/c) := by rw [hz,show n/c=m/c from he]
      _ = m := Nat.mod_add_div _ _
  exact (card_le_card_of_injOn _ hmem hinj).trans_eq (card_range _)

theorem line_bound (c b M d E : ℕ) (A ρ : Points) (B : ℤ) (F : Finset ℕ)
    {N C : ℝ} {φ : ℝ → ℝ} (hφ : ∀ x, |φ x| ≤ 1)
    (hC : 0 ≤ C) (hn : 0 < N) (hc : 0 < c) (hu : (c:ℝ) ≤ 2*N) :
    ‖lineSum c b M d E A ρ B F N C φ‖ ≤ (C+3)*N/c := by
  unfold lineSum
  simp only [mul_ite,mul_zero,←sum_filter]
  refine le_trans (norm_sum_le_of_le _ (fun n _ => show
    ‖(φ (n/N):ℂ)*Outer.residual c (M*d) d E A ρ B n‖ ≤ 1 from ?_)) ?_
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (residual_unit _ _ _ _ _ _ _ _)).trans (hφ _)
  · rw [sum_const,nsmul_eq_mul,mul_one]
    refine (Nat.cast_le.mpr (line_card c b d (top C N) ρ F)).trans ?_
    rw [le_div_iff₀ (by positivity),Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have hh : ((top C N / c:ℕ):ℝ)*c ≤ (top C N:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (top C N) c
    have hm : (top C N:ℝ) ≤ (C+1)*N := Nat.floor_le (by positivity)
    linarith

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G : ℕ} {o : Outer.Label} {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o} {r s₁ s₂ w w' E₁ d : ℕ}

def Scales.coefCap (p : Scales drift) (J : ℝ) :=
  p.restore^2 * (J*p.x^drift)^2 * (Window.cap p.ψ p.χ)^2

theorem Scales.coefCap_nn (p : Scales drift) (J : ℝ) : 0 ≤ p.coefCap J := by
  unfold Scales.coefCap
  positivity

theorem pair_bound :
    ∃ J : ℝ, 0 < J ∧ ∀ (p : Scales drift), Dyadic p →
      ∀ {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool} {o : Outer.Label}
        {a : Assigned p S V G dual o} {χ : Palette G} {r s₁ s₂ w w' E₁ d : ℕ}
        (u : AtRow a χ r s₁ s₂ w w' E₁ d), 0 < E₁ →
        ∀ z : Member → ℂ, (∀ t ∈ S, ‖z t‖ = 1) → ∀ h h' : ℤ,
        ‖pairCoef χ z u.t u.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J := by
  obtain ⟨J,hJ,h⟩ := modulus_bound
  refine ⟨J,hJ,?_⟩
  intro p dy S V G dual o a χ r s₁ s₂ w w' E₁ d u hE z hz f f'
  obtain ⟨hp,hψ,_⟩ := cap_bounds p.ψ p.χ
  have hf (x : ℝ) := (SchwartzMap.norm_le_seminorm ℝ (𝓕 p.ψ) x).trans hψ
  rw [u.long hE z ((f,f'),0),norm_mul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,norm_mul,Complex.norm_conj,Scales.coefCap,sq (Window.cap _ _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h p dy u z hz) (sq_nonneg _))
    (mul_le_mul (hf _) (hf _) (norm_nonneg _) (by linarith)) (by positivity) (by positivity)

#print axioms face_unit
#print axioms residual_unit
#print axioms line_card
#print axioms line_bound
#print axioms Scales.coefCap_nn
#print axioms pair_bound
end PrimeGap37.PreS
end
