import Target168PeriodFrontSigned
import Target168PeriodFrontSAudit

/-! target168_periodfront_window.md §§9–10. Preserve the original residue modulo jd
when extracting the common divisor of the determinant and d. -/
noncomputable section
open Finset PrimeGap182Audit
namespace PrimeGap37.PeriodFront.Window

def down (j : ℕ) (η : ∀ p, ZMod p) (p : ℕ) := η p * (j:ZMod p)⁻¹
def up (j : ℕ) (θ : ∀ p, ZMod p) (p : ℕ) := θ p * (j:ZMod p)

theorem down_unit {j M : ℕ} (hc : j.Coprime M) (η : ∀ p, ZMod p)
    (hu : ∀ p ∈ M.primeFactors, IsUnit (η p)) :
    ∀ p ∈ M.primeFactors, IsUnit (down j η p) := by
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hj := (ZMod.isUnit_iff_coprime j p).mpr (hc.of_dvd_right (Nat.dvd_of_mem_primeFactors hp))
  exact (hu p hp).mul (isUnit_iff_ne_zero.mpr (inv_ne_zero (isUnit_iff_ne_zero.mp hj)))

theorem up_unit {j d : ℕ} (hc : j.Coprime d) (θ : ∀ p, ZMod p)
    (hu : ∀ p ∈ (j*d).primeFactors, IsUnit (θ p)) :
    ∀ p ∈ d.primeFactors, IsUnit (up j θ p) := by
  intro p hp
  have hj := (ZMod.isUnit_iff_coprime j p).mpr (hc.of_dvd_right (Nat.dvd_of_mem_primeFactors hp))
  rw [hc.primeFactors_mul] at hu
  exact (hu p (mem_union.mpr (Or.inr hp))).mul hj

theorem scale_first {M j : ℕ} (hc : j.Coprime M) (η : ∀ p, ZMod p) (d : ℕ) (n : ℤ) :
    local_sum M η (j*d) (j*n) = local_sum M (down j η) d n := by
  refine prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hpr⟩
  have hj := isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime j p).mpr
    (hc.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)))
  simp only [prime_factor,dite_eq_left hpr,down,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  congr 1
  by_cases h : (d:ZMod p)=0
  · simp [h]
  field_simp

def zero_factor (j : ℕ) := ∏ p ∈ j.primeFactors, prime_factor p 1 1 0

theorem scale_second {j d : ℕ} (hc : j.Coprime d) (θ : ∀ p, ZMod p) (n : ℤ) :
    local_sum (j*d) θ 1 (j*n) = zero_factor j * local_sum d (up j θ) 1 n := by
  unfold local_sum
  rw [hc.primeFactors_mul,prod_union hc.disjoint_primeFactors]
  refine congrArg₂ (·*·) ?_ ?_
  · refine prod_congr rfl fun p hp => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨hpr⟩
    have hj := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mem_primeFactors hp)
    simp only [prime_factor,dite_eq_left hpr,Int.cast_mul,Int.cast_natCast,hj,zero_mul,
      mul_zero,Nat.cast_one]
  refine prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hpr⟩
  simp only [prime_factor,dite_eq_left hpr,Int.cast_mul,Int.cast_natCast,up,mul_assoc]

theorem zero_factor_energy {j : ℕ} (hj : Squarefree j) :
    ‖zero_factor j‖^2 = (j:ℝ)⁻¹ := by
  rw [zero_factor,norm_prod,← prod_pow]
  calc
    _ = ∏ p ∈ j.primeFactors, (p:ℝ)⁻¹ := by
      refine prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      let : Fact p.Prime := ⟨hpr⟩
      simp only [prime_factor,dite_eq_left hpr,mul_zero,zero_div,PrimeGap37.SwitchLocal.kl,
        PrimeGap37.SwitchLocal.raw_zero,norm_div,norm_neg,norm_one,Complex.norm_real,
        Real.norm_eq_abs,one_div,inv_pow,sq_abs,Real.sq_sqrt (Nat.cast_nonneg p)]
    _ = _ := by rw [prod_inv_distrib,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hj]

def inflate (j : ℕ) {d : ℕ} (t : ZMod d) : ZMod (j*d) := j * (t.val:ZMod (j*d))

theorem inflate_int {d : ℕ} [NeZero d] (j : ℕ) (n : ℤ) :
    inflate j (n:ZMod d) = ((j*n:ℤ):ZMod (j*d)) := by
  have hd : (d:ℤ)∣ ((n:ZMod d).val:ℤ)-n :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp)
  have h : ((j*d:ℕ):ℤ)∣ (j:ℤ)*(((n:ZMod d).val:ℤ)-n) := by
    rw [Nat.cast_mul];exact mul_dvd_mul_left _ hd
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  rw [mul_sub,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at he
  exact sub_eq_zero.mp he

def pulled_row (M : ℕ) (η : ∀ p, ZMod p) (j d : ℕ) (θ : ∀ p, ZMod p)
    (S : Finset ℤ) (a : ℤ → ℂ) (m : ZMod (j*d) → ℂ) :=
  ∑ n ∈ S, m ((j*n:ℤ):ZMod (j*d)) * local_sum (j*d) θ 1 (j*n) *
    (a n * local_sum M η (j*d) (j*n))

theorem pull {M j d : ℕ} [NeZero d] (hc : j.Coprime M) (hd : j.Coprime d)
    (η θ : ∀ p, ZMod p) (S : Finset ℤ) (a : ℤ → ℂ) (m : ZMod (j*d) → ℂ) :
    pulled_row M η j d θ S a m =
      zero_factor j * signed_row M (down j η) d (up j θ) S a (fun t => m (inflate j t)) := by
  unfold pulled_row signed_row
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  simp only [scale_first hc,scale_second hd,inflate_int]
  ring

theorem peeling_price {j D X K B Q Y A : ℝ}
    (hj : 1≤j) (hd : 0<D) (hx : 0<X) (hk : 0≤K) (hq : 0≤Q)
    (hy : 0≤Y) (ha : Y≤A^2*X/j) :
    j⁻¹*(K*(D/j)^2*B^2*(D/j+(X/j)*Q/(D/j)+Q)*Y) ≤
      K * D^2 * B^2 * (D+X*Q/D+Q) * (A^2*X) / j^4 := by
  have hp : 0<j := lt_of_lt_of_le zero_lt_one hj
  have hw : D/j+(X/j)*Q/(D/j)+Q ≤ D+X*Q/D+Q := by
    rw [show X/j*Q/(D/j)=X*Q/D by field_simp]
    linarith only [div_le_self hd.le hj]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hw (by positivity : 0≤K*(D/j)^2*B^2))
      ha hy (by positivity)) (inv_nonneg.mpr hp.le)).trans (le_of_eq ?_)
  ring


theorem pulled_window (hK : AllIncidenceRankFourBounds) (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ M : ℕ, ∀ [NeZero M], Squarefree M →
      ∀ η : (∀ p, ZMod p), (∀ p ∈ M.primeFactors, IsUnit (η p)) →
      ∀ D X : ℝ, 0<D → 0<X → 2*X<M →
      ∀ j : ℕ, Squarefree j → j.Coprime M →
      ∀ U : Finset ℕ, (∀ d ∈ U, d.Coprime M ∧ Squarefree (j*d) ∧ D≤j*(d:ℝ) ∧ j*(d:ℝ)≤2*D) →
      ∀ θ : (ℕ → ∀ p, ZMod p), (∀ d ∈ U, ∀ p ∈ (j*d).primeFactors, IsUnit (θ (j*d) p)) →
      ∀ S : Finset ℤ, (∀ n ∈ S, |(j:ℝ)*n|≤X) →
      ∀ a : ℤ → ℂ, ∀ A : ℝ, (∑ n ∈ S, ‖a n‖^2) ≤ A^2*X/j →
      ∀ B : ℝ, ∀ m : (∀ d, ZMod d → ℂ), (∀ d ∈ U, ∀ t, ‖m (j*d) t‖≤B) →
      ‖∑ d ∈ U, pulled_row M η j d (θ (j*d)) S a (m (j*d))‖^2 ≤
        K * (M:ℝ)^ε * D^2 * B^2 * (D+X*Real.sqrt M/D+Real.sqrt M) * (A^2*X) / j^4 := by
  obtain ⟨K,hk,h⟩ := signed_window hK ε hε
  refine ⟨K,hk,?_⟩
  intro M _ hM η hη D X hd hx hq j hj hc U hu θ hθ S hs a A ha B m hm
  have h1 : (1:ℝ)≤j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj.ne_zero
  have hp : (0:ℝ)<j := lt_of_lt_of_le zero_lt_one h1
  have hx' : 2*(X/j)<M := by linarith [div_le_self hx.le h1]
  have hu' : ∀ d ∈ U, d.Coprime M ∧ Squarefree d ∧ D/(j:ℝ)≤d ∧ (d:ℝ)≤2*(D/j) := by
    intro d h
    obtain ⟨hm,hd,hl,hb⟩ := hu d h
    refine ⟨hm, hd.of_mul_right, (div_le_iff₀ hp).mpr (by linarith),?_⟩
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hp).mpr (by linarith)
  have hs' : ∀ n ∈ S, |(n:ℝ)|≤X/j := by
    intro n hn
    have ht := hs n hn
    rw [abs_mul,abs_of_pos hp] at ht
    exact (le_div_iff₀ hp).mpr (by linarith)
  let θ' (d : ℕ) := up j (θ (j*d))
  let m' (d : ℕ) (t : ZMod d) := m (j*d) (inflate j t)
  have hw := h M hM (down j η) (down_unit hc η hη) _ _ (div_pos hd hp) (div_pos hx hp)
    hx' U hu' θ' (fun d hd => up_unit (Nat.coprime_of_squarefree_mul (hu d hd).2.1)
      _ (hθ d hd)) S hs' a B m' (fun d hd t => hm d hd _)
  have he : (∑ d ∈ U, pulled_row M η j d (θ (j*d)) S a (m (j*d))) =
      zero_factor j * ∑ d ∈ U, signed_row M (down j η) d (θ' d) S a (m' d) := by
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    let : NeZero d := ⟨(hu' d hd).2.1.ne_zero⟩
    exact pull hc (Nat.coprime_of_squarefree_mul (hu d hd).2.1) _ _ _ _ _
  rw [he,norm_mul,mul_pow,zero_factor_energy hj]
  refine (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hp.le)).trans ?_
  rw [show K*(D/(j:ℝ))^2*B^2*(M:ℝ)^ε = K*(M:ℝ)^ε*(D/j)^2*B^2 by ring]
  exact peeling_price h1 hd hx (by positivity) (by positivity) (by positivity) ha
#print axioms pulled_window


open PrimeGap37.PeriodFront.SAudit
theorem all_three_powers {q γ σ h v f b : ℝ}
    (h1 : 0.001142 ≤ guardOne q γ σ h v f)
    (h2 : 0.025952 ≤ guardTwo q γ σ h v f)
    (hl : reserved γ σ h v-f ≤ b) (hu : b ≤ reserved γ σ h v)
    (hp : 0.06 ≤ (2*q-γ+σ+v)+h+v-γ) :
    let u := 2*q-γ+σ+v
    let P := u+h+v-γ
    let C := u/2+h+v-γ
    C+(b-P)/2 ≤ -0.000001 ∧
    C+(u-3*b)/4 ≤ -0.000285 ∧ C+(u-b)/4-P/2 ≤ -0.0075 := by
  dsimp only
  unfold guardOne at h1
  unfold guardTwo at h2
  unfold reserved at hl hu
  have hmax := hu.trans (min_le_left _ _)
  rcases min_choice (γ-h-v-0.000002) (γ-σ-0.09160-0.000002) with he|he
  all_goals rw [he] at hl
  all_goals repeat' apply And.intro
  all_goals linarith
#print axioms all_three_powers

theorem third_ratio_fourth {a c g e E E₂ : ℝ}
    (ha : 1≤a) (hc : 1≤c) (hg : 1≤g) (he : 1≤e) (hE : e≤E)
    (h₂ : 1≤E₂) (hac : a≤c^2) :
    (1+a*g/c)^4 * e^2 ≤ 16*g*c^6*(a*g)^3 * E^2 * E₂ := by
  have hag : 1≤a*g := one_le_mul_of_one_le_of_one_le ha hg
  have hA : 1+a*g/c ≤ 2*(a*g) := by linarith [div_le_self (by positivity : 0≤a*g) hc]
  have hq : a≤c^6 := hac.trans (pow_le_pow_right₀ hc (by norm_num))
  calc
    _ ≤ (2*(a*g))^4 * E^2 := by gcongr
    _ = 16*g*a*(a*g)^3 * E^2 * 1 := by ring
    _ ≤ _ := by gcongr

#print axioms third_ratio_fourth

#print axioms peeling_price
#print axioms down_unit
#print axioms up_unit
#print axioms scale_first
#print axioms scale_second
#print axioms zero_factor_energy
#print axioms inflate_int
#print axioms pull
end PrimeGap37.PeriodFront.Window



