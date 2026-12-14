import Target168PeriodFrontLift

/-! target168_periodfront_window.md §9. The second physical leg, with the
actual unit mask, has exactly totient(d) energy. This gives a signed estimate
for arbitrary D, without a separate pointwise rank-two estimate. -/
noncomputable section
open Finset PrimeGap182Audit
namespace PrimeGap37.PeriodFront.Window

theorem completed_energy {d : ℕ} [NeZero d] (B : ZMod d) :
    (∑ t : ZMod d, ‖J B 1 t‖^2) = (d.totient:ℝ) := by
  classical
  have hd : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h : (∑ t : ZMod d, ‖∑ b : ZMod d, R B 1 0 b * ZMod.stdAddChar (b*t)‖^2) =
      (d:ℝ)*∑ b : ZMod d, ‖R B 1 0 b‖^2 := by
    simpa only [one_mul,mul_one,mul_comm] using parseval (1:ZMod d) isUnit_one (R B 1 0)
  have hr (b : ZMod d) : ‖R B 1 0 b‖^2 = if IsUnit b then (1:ℝ) else 0 := by
    by_cases hb : IsUnit b
    · simp [R,hb,ZMod.stdAddChar_apply,Circle.norm_coe]
    · simp [R,hb]
  let e : {b : ZMod d // IsUnit b} ≃ (ZMod d)ˣ :=
    { toFun := fun b => b.property.unit
      invFun := fun b => ⟨b,b.isUnit⟩
      left_inv := fun b => Subtype.ext b.property.unit_spec
      right_inv := fun b => Units.ext b.isUnit.unit_spec }
  have hcard := (Fintype.card_congr e).trans (ZMod.card_units_eq_totient d)
  rw [Fintype.card_subtype] at hcard
  simp only [J,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg d),← sum_div,h,hr,← sum_filter,sum_const,
      hcard,nsmul_eq_mul,mul_one]
  field_simp

theorem second_leg_energy {d : ℕ} [NeZero d] (hd : Squarefree d)
    (θ : ∀ p, ZMod p) (hu : ∀ p ∈ d.primeFactors, IsUnit (θ p)) :
    (∑ t : ZMod d, ‖local_row d θ 1 t‖^2) = (d.totient:ℝ) := by
  obtain ⟨B,hB,h⟩ := lift_units hd θ hu
  refine Eq.trans ?_ (completed_energy B)
  refine sum_congr rfl fun t _ => ?_
  rw [physical_eq hd _ _ _ hB isUnit_one,← lift_row hd θ B h,Nat.cast_one]

/-- m is allowed to depend on the second modulus d and its residue only.
The signed first-leg data have no such dependence. -/
def signed_row (M : ℕ) (η : ∀ p, ZMod p) (d : ℕ) (θ : ∀ p, ZMod p)
    (S : Finset ℤ) (a : ℤ → ℂ) (m : ZMod d → ℂ) :=
  ∑ n ∈ S, m n * local_sum d θ 1 n * (a n * local_sum M η d n)

theorem regroup_row {M d : ℕ} [NeZero M] [NeZero d] (hM : Squarefree M)
    (η θ : ∀ p, ZMod p) (A : ZMod M)
    (hA : ∀ p ∈ M.primeFactors, reduced p A = η p * ((M/p:ℕ):ZMod p)^2)
    (S : Finset ℤ) (a : ℤ → ℂ) (m : ZMod d → ℂ) :
    signed_row M η d θ S a m =
      ∑ t : ZMod d, m t * local_row d θ 1 t * bucket S (fun n => a n * physical A d n) t := by
  simp only [signed_row,bucket,mul_sum,lift_sum hM η A hA]
  rw [sum_comm]
  simp [mul_ite,local_row_int]

theorem signed_row_bound {M d : ℕ} [NeZero M] [NeZero d] (hM : Squarefree M)
    (hd : Squarefree d) (η θ : ∀ p, ZMod p) (A : ZMod M)
    (hA : ∀ p ∈ M.primeFactors, reduced p A = η p * ((M/p:ℕ):ZMod p)^2)
    (hθ : ∀ p ∈ d.primeFactors, IsUnit (θ p))
    (S : Finset ℤ) (a : ℤ → ℂ) (m : ZMod d → ℂ) {B : ℝ} (hm : ∀ t, ‖m t‖≤B) :
    ‖signed_row M η d θ S a m‖^2 ≤ B^2*d*square M A S a d := by
  rw [regroup_row hM η θ A hA S a m]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  let f (t : ZMod d) := m t * local_row d θ 1 t
  let g (t : ZMod d) := bucket S (fun n => a n * physical A d n) t
  have hfg : (∑ t, ‖f t * g t‖)^2 ≤ (∑ t, ‖f t‖^2) * ∑ t, ‖g t‖^2 := by
    simp only [norm_mul]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  refine hfg.trans ?_
  simp only [square,dite_eq_left (NeZero.ne d)]
  apply mul_le_mul_of_nonneg_right _ (show 0≤∑ t, ‖g t‖^2 by positivity)
  calc
    _ ≤ ∑ t : ZMod d, B^2*‖local_row d θ 1 t‖^2 := by
      refine sum_le_sum fun t _ => ?_
      rw [show f t=m t*local_row d θ 1 t from rfl,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm t) _) (sq_nonneg _)
    _ = B^2*(d.totient:ℝ) := by rw [← mul_sum,second_leg_energy hd θ hθ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le d) (sq_nonneg _)

theorem count_rows {D : ℝ} (hd : 0<D) (U : Finset ℕ)
    (hu : ∀ d ∈ U, D≤d ∧ (d:ℝ)≤2*D) : (U.card:ℝ)≤2*D := by
  have hsub : U ⊆ Icc 1 ⌊2*D⌋₊ := by
    intro d h
    have hp := lt_of_lt_of_le hd (hu d h).1
    exact mem_Icc.mpr ⟨Nat.succ_le_of_lt (by exact_mod_cast hp), Nat.le_floor (hu d h).2⟩
  have hb := card_le_card hsub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hb
  exact (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))

theorem outer_bound {M : ℕ} [NeZero M] (hM : Squarefree M)
    (η : ∀ p, ZMod p) (A : ZMod M)
    (hA : ∀ p ∈ M.primeFactors, reduced p A = η p * ((M/p:ℕ):ZMod p)^2)
    (θ : ℕ → ∀ p, ZMod p) (U : Finset ℕ) {D : ℝ} (hd : 0<D)
    (hu : ∀ d ∈ U, Squarefree d ∧ D≤d ∧ (d:ℝ)≤2*D)
    (hθ : ∀ d ∈ U, ∀ p ∈ d.primeFactors, IsUnit (θ d p))
    (S : Finset ℤ) (a : ℤ → ℂ) (m : ∀ d, ZMod d → ℂ) {B : ℝ}
    (hm : ∀ d ∈ U, ∀ t, ‖m d t‖≤B) :
    ‖∑ d ∈ U, signed_row M η d (θ d) S a (m d)‖^2 ≤
      4 * D^2 * B^2 * ∑ d ∈ U, square M A S a d := by
  let f (d : ℕ) := signed_row M η d (θ d) S a (m d)
  have hs (d : ℕ) : 0 ≤ square M A S a d := by unfold square;split <;> positivity
  have hb : (∑ d ∈ U, ‖f d‖^2) ≤ B^2*(2*D)*∑ d ∈ U, square M A S a d := by
    rw [mul_sum]
    refine sum_le_sum fun d h => ?_
    let : NeZero d := ⟨(hu d h).1.ne_zero⟩
    refine (signed_row_bound hM (hu d h).1 η _ A hA (hθ d h) S a (m d) (hm d h)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu d h).2.2
      (sq_nonneg _)) (hs d)
  have hc := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (fun d => ‖f d‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le U f) 2).trans (hc.trans ?_)
  refine (mul_le_mul (count_rows hd U (fun d h => (hu d h).2)) hb (by positivity)
     (by positivity)).trans (le_of_eq ?_)
  ring

theorem unrestricted_cost {η D X L : ℝ} {M : ℕ} [NeZero M] (hη : 0<η)
    (hd : 0<D) (hx : 0<X) (hl : 1≤L) (hq : (M:ℝ)≤2*X*L) :
    incidenceWindowScale η M (2*D) (2*D*L) ≤
      D*L*(4*(M:ℝ)^η*(D+X*Real.sqrt M/D+Real.sqrt M)) := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hp : (0:ℝ)<M := lt_of_lt_of_le zero_lt_one hm
  have hr := Real.one_le_rpow hm hη.le
  have he : D*L*(4*(M:ℝ)^η*(D+X*Real.sqrt M/D+Real.sqrt M)) =
      4*(M:ℝ)^η*(D^2*L+L*X*Real.sqrt M+D*L*Real.sqrt M) := by
    field_simp
  rw [he,incidenceWindowScale,← incidence_rpow_three_half _ _ hp,
    ← incidence_rpow_half _ _ hp]
  have h₁ := mul_le_mul_of_nonneg_right hr (show 0≤D^2*L by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hq (show 0≤(M:ℝ)^η*Real.sqrt M by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hl (show 0≤D*(M:ℝ)^η*Real.sqrt M by positivity)
  have h₄ : 0≤(M:ℝ)^η*L*X*Real.sqrt M := by positivity
  linarith only [h₁,h₂,h₃,h₄]

theorem physical_unrestricted (hK : AllIncidenceRankFourBounds) (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ, 0<K ∧ ∀ M : ℕ, ∀ [NeZero M], Squarefree M →
      ∀ A : ZMod M, IsUnit A → ∀ D X : ℝ, 0<D → 0<X → 2*X<M →
      ∀ U : Finset ℕ, (∀ d ∈ U, d.Coprime M ∧ D≤d ∧ (d:ℝ)≤2*D) →
      ∀ S : Finset ℤ, (∀ n ∈ S, |(n:ℝ)|≤X) →
      ∀ a : ℤ → ℂ,
        (∑ d ∈ U, square M A S a d) ≤
        K * (M:ℝ)^η * (D+X*Real.sqrt M/D+Real.sqrt M) * ∑ n ∈ S, ‖a n‖^2 := by
  obtain ⟨C,hC,h⟩ := original_window hK η hη
  refine ⟨4*C,by positivity,?_⟩
  intro M _ hM A hA D X hd hx hq U hu S hs a
  let L := (⌊(M:ℝ)/X⌋₊:ℝ)
  obtain ⟨hl,hb,_⟩ := angle_count hx (show X≤M by linarith)
  have hpos : 0<L := lt_of_lt_of_le zero_lt_one hl
  refine le_of_mul_le_mul_left ?_ (show 0<D*L by positivity)
  refine (h M hM A hA D X hd hx hq U hu S hs a).trans ?_
  have hw : incidenceWindowScale η M (2*D) (2*D*L) ≤
      D*L*(4*(M:ℝ)^η*(D+X*Real.sqrt M/D+Real.sqrt M)) := unrestricted_cost hη hd hx hl hb
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC.le)
    (show 0 ≤ ∑ n ∈ S, ‖a n‖^2 by positivity)).trans (le_of_eq ?_)
  ring

/-- Uniform in the actual residue characters, signed input, and subset of physical d. -/
theorem signed_window (hK : AllIncidenceRankFourBounds) (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ M : ℕ, ∀ [NeZero M], Squarefree M →
      ∀ η : (∀ p, ZMod p), (∀ p ∈ M.primeFactors, IsUnit (η p)) →
      ∀ D X : ℝ, 0<D → 0<X → 2*X<M →
      ∀ U : Finset ℕ, (∀ d ∈ U, d.Coprime M ∧ Squarefree d ∧ D≤d ∧ (d:ℝ)≤2*D) →
      ∀ θ : (ℕ → ∀ p, ZMod p), (∀ d ∈ U, ∀ p ∈ d.primeFactors, IsUnit (θ d p)) →
      ∀ S : Finset ℤ, (∀ n ∈ S, |(n:ℝ)|≤X) →
      ∀ a : ℤ → ℂ, ∀ B : ℝ, ∀ m : (∀ d, ZMod d → ℂ), (∀ d ∈ U, ∀ t, ‖m d t‖≤B) →
      ‖∑ d ∈ U, signed_row M η d (θ d) S a (m d)‖^2 ≤
        K * D^2 * B^2 * (M:ℝ)^ε * (D+X*Real.sqrt M/D+Real.sqrt M) * ∑ n ∈ S, ‖a n‖^2 := by
  obtain ⟨C,hC,h⟩ := physical_unrestricted hK ε hε
  refine ⟨4*C,by positivity,?_⟩
  intro M _ hM η hη D X hd hx hq U hu θ hθ S hs a B m hm
  obtain ⟨A,hA,ha⟩ := lift_units hM η hη
  have hw := h M hM A hA D X hd hx hq U (fun d hd => ⟨(hu d hd).1,(hu d hd).2.2⟩) S hs a
  refine (outer_bound hM η A ha θ U hd (fun d h => (hu d h).2) hθ S a m hm).trans ?_
  refine (mul_le_mul_of_nonneg_left hw (show 0≤4*D^2*B^2 by positivity)).trans (le_of_eq ?_)
  ring

#print axioms completed_energy
#print axioms second_leg_energy
#print axioms regroup_row
#print axioms signed_row_bound
#print axioms count_rows
#print axioms outer_bound
#print axioms unrestricted_cost
#print axioms physical_unrestricted
#print axioms signed_window
end PrimeGap37.PeriodFront.Window


