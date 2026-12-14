import Target168PeriodFrontPeeling

/-! target168_periodfront_bilinear.md §6 (10)–(11).
Keep both overlaps, the full ce classes and the harmonic E₁. -/
noncomputable section
namespace PrimeGap37.PeriodFront.Bilinear

def foldLoss (a c g : ℝ) := 1+a*g/c

def common (a c g e E : ℝ) :=
  e * foldLoss a c g / (c^2*(a*g*E)*Real.sqrt (a*g*E))

def firstFactor (a c g e E E₁ : ℝ) := c*a*g*E/Real.sqrt (E₁*e)
def secondFactor (a c g E₁ E₂ : ℝ) := Real.sqrt E₁/Real.sqrt (Real.sqrt (c^2*a*g*E₂))
def thirdFactor (a c g e E E₂ : ℝ) :=
  c*a*g*E/(Real.sqrt (Real.sqrt (c^2*a*g*E₂))*Real.sqrt e)

variable {a c g e E E₁ E₂ : ℝ}

theorem front_price {R D N W T U : ℝ}
    (hc : 0<c) (ha : 0<a) (hg : 0<g) (he : 0<e) (hE : 0<E)
    (h₁ : 0<E₁) (hr : 0<R) (hd : 0<D) (hn : 0<N) (ht : 0<T)
    (hu : 0<U) :
    let Z := U/(c^2*a*g*E)
    let X := W/(c*a*g*E)*T
    (c*e)*(R/D)*foldLoss a c g*(Real.sqrt Z/T)*(D/E₁)*X/(R*c*N) =
      W*Real.sqrt U/(N*E₁)*common a c g e E := by
  dsimp only
  have hZ : Real.sqrt (U/(c^2*a*g*E)) = Real.sqrt U/(c*Real.sqrt (a*g*E)) := by
    rw [Real.sqrt_div hu.le,show c^2*a*g*E=c^2*(a*g*E) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]
  rw [hZ,common]
  field_simp

theorem freq_ratio {D X U : ℝ}
    (hc : 0<c) (ha : 0<a) (hg : 0<g) (he : 0<e) (hE : 0<E)
    (h₂ : 0<E₂) (hd : 0<D) (hx : 0<X) :
    (U/(D*c^2*a*g*E₂))/(X*e/(c*a*g*E)^2) =
      U/(D*X)*(a*g*E^2/(E₂*e)) := by
  field_simp

theorem ratio_monotone (ha : 1≤a) (hg : 1≤g) (he : 0<e)
    (hE : e≤E) (h₂ : 0<E₂) (h₂' : E₂≤E) :
    1 ≤ a*g*E^2/(E₂*e) := by
  have hag : 1 ≤ a*g := one_le_mul_of_one_le_of_one_le ha hg
  have hnn : 0<E := he.trans_le hE
  refine (one_le_div (by positivity)).mpr ?_
  calc
    _ ≤ E * E := by gcongr
    _ = 1*E^2 := by ring
    _ ≤ _ := by gcongr

theorem common_sq (ha : 1≤a) (hg : 1≤g) (hE : 0<E) :
    common a c g e E ^ 2 = e^2 * (foldLoss a c g)^2/(c^4*(a*g*E)^3) := by
  rw [common,div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

theorem common_four (ha : 1≤a) (hg : 1≤g) (hE : 0<E) :
    common a c g e E ^ 4 = e^4 * (foldLoss a c g)^4/(c^8*(a*g*E)^6) := by
  rw [show (4:ℕ)=2*2 by decide, pow_mul,common_sq ha hg hE]
  ring

theorem fourth_root (x : ℝ) (hx : 0≤x) : Real.sqrt (Real.sqrt x) ^ 4 = x := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt hx]

theorem price_one (ha : 1≤a) (hc : 1≤c) (hg : 1≤g) (he : 1≤e) (hE : e≤E)
    (h₁ : 1≤E₁) (hac : a≤c^2) :
    common a c g e E * firstFactor a c g e E E₁ ≤ 2*Real.sqrt g := by
  have ha0 : 0<a := by linarith
  have hc0 : 0<c := by linarith
  have hg0 : 0<g := by linarith
  have he0 : 0<e := by linarith
  have hE0 : 0<E := by linarith
  have h10 : 0<E₁ := by linarith
  have hag : 1≤a*g := one_le_mul_of_one_le_of_one_le ha hg
  have hA : foldLoss a c g ≤ 2*(a*g) := by
    unfold foldLoss
    linarith only [hag,div_le_self (by positivity : 0≤a*g) hc]
  have hB : foldLoss a c g ^2*e ≤ 4*g*c^2*(a*g)*E*E₁ := calc
    _ ≤ (2*(a*g))^2*E := by unfold foldLoss at *; gcongr
    _ = 4*g*a*(a*g)*E*1 := by ring
    _ ≤ _ := by gcongr
  refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity) ?_
  rw [mul_pow,common_sq ha hg hE0,firstFactor,div_pow,Real.sq_sqrt (by positivity),
    mul_pow (2:ℝ),Real.sq_sqrt hg0.le]
  field_simp
  linarith only [hB]

theorem price_two (ha : 1≤a) (hc : 1≤c) (hg : 1≤g) (he : 1≤e) (hE : e≤E)
    (h₁ : 1≤E₁) (h₁' : E₁≤E) (h₂ : 1≤E₂) :
    common a c g e E * secondFactor a c g E₁ E₂ ≤ 2 := by
  have ha0 : 0<a := by linarith
  have hc0 : 0<c := by linarith
  have hg0 : 0<g := by linarith
  have he0 : 0<e := by linarith
  have hE0 : 0<E := by linarith
  have h10 : 0<E₁ := by linarith
  have h20 : 0<E₂ := by linarith
  have hag : 1≤a*g := one_le_mul_of_one_le_of_one_le ha hg
  have hA : foldLoss a c g ≤ 2*(a*g) := by
    unfold foldLoss
    linarith only [hag,div_le_self (by positivity : 0≤a*g) hc]
  have hB : foldLoss a c g ^4*e^4*E₁^2 ≤ 16*c^10*(a*g)^7*E^6*E₂ := calc
    _ ≤ (2*(a*g))^4*E^4*E^2 := by unfold foldLoss at *; gcongr
    _ = 16*1*(a*g)^4*E^6*1 := by ring
    _ ≤ _ := by gcongr <;> first | exact one_le_pow₀ hc | norm_num
  refine le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by positivity) ?_
  rw [mul_pow,common_four ha hg hE0,secondFactor,div_pow,fourth_root _ (by positivity),
    show Real.sqrt E₁^4=E₁^2 by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt h10.le]]
  field_simp
  linarith only [hB]

theorem price_three (ha : 1≤a) (hc : 1≤c) (hg : 1≤g) (he : 1≤e) (hE : e≤E)
    (h₂ : 1≤E₂) (hac : a≤c^2) :
    common a c g e E * thirdFactor a c g e E E₂ ≤ 2*Real.sqrt (Real.sqrt g) := by
  have ha0 : 0<a := by linarith
  have hc0 : 0<c := by linarith
  have hg0 : 0<g := by linarith
  have he0 : 0<e := by linarith
  have hE0 : 0<E := by linarith
  have h20 : 0<E₂ := by linarith
  have hB := Window.third_ratio_fourth ha hc hg he hE h₂ hac
  refine le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by positivity) ?_
  rw [mul_pow,common_four ha hg hE0,thirdFactor,div_pow,mul_pow
    (Real.sqrt (Real.sqrt (c^2*a*g*E₂))),fourth_root _ (by positivity),
    show Real.sqrt e^4=e^2 by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt he0.le],
    mul_pow (2:ℝ),fourth_root g hg0.le]
  field_simp
  unfold foldLoss
  linarith only [hB]

theorem second_square {R κ J V N z : ℝ} (hv : 0<V) (hc : 0<c) :
    (R*κ*(J^2/V)*N/c)*(z^2*R*κ*(J^2/V)*V^2*c*N) =
      (z*R*κ*J^2*N)^2 := by
  field_simp

theorem restore {M R Q κ N z : ℝ} (hr : 0<R) (hq : 0<Q) (hc : 0<c) :
    M*c/(R*Q^2)*(z*R*κ*(Q/c)^2*N)=z*M*N*κ/c := by
  field_simp

#print axioms front_price
#print axioms freq_ratio
#print axioms ratio_monotone
#print axioms common_sq
#print axioms common_four
#print axioms fourth_root
#print axioms price_one
#print axioms price_two
#print axioms price_three
#print axioms second_square
#print axioms restore
end PrimeGap37.PeriodFront.Bilinear

