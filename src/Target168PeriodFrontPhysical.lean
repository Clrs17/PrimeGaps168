import Target168PeriodFrontSmooth
import Target168PeriodFrontCompletion

/-! target168_periodfront_window.md §14. Original post-Poisson complete sum,
fixed ce class, real nonzero frequency boxes and exact gcd(B,E M d)=E.
The constant is uniform in the coherent local units and the three scales. -/
noncomputable section
open Finset PrimeGap182Audit
open scoped SchwartzMap
namespace PrimeGap37.PeriodFront.Window

def completed (M d c e E : ℕ) [NeZero (c*e)] (n₀ : ZMod (c*e))
    (A ρ : Points) (B k : ℤ) : ℂ :=
  if h : M*d ≠ 0 then
    letI : NeZero (M*d) := ⟨h⟩
    class_dft (M*d) n₀ (polar (M*d) d c E A ρ B) k / (Real.sqrt (M*d:ℕ):ℂ)
  else 0

def line_phase (M d₀ c e : ℕ) [NeZero (c*e)] (n₀ : ZMod (c*e)) (ρ : Points) (k : ℤ) :=
  ZMod.stdAddChar (n₀ * (((M*d₀:ℕ):ZMod (c*e))⁻¹ * (k:ZMod (c*e)))) * fixed_shift M c e ρ k

theorem line_norm (M d₀ c e : ℕ) [NeZero (c*e)] (n₀ : ZMod (c*e)) (ρ : Points) (k : ℤ) :
    ‖line_phase M d₀ c e n₀ ρ k‖=1 := by
  rw [line_phase,norm_mul,shift_norm,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]

theorem completed_eq {M d d₀ c e E : ℕ} [NeZero (c*e)]
    (hL : Squarefree (M*d)) (hE : E.Coprime (M*d)) (hC : (c*e).Coprime (M*d))
    (hd : d ≡ d₀ [MOD c*e]) (n₀ : ZMod (c*e)) (A ρ : Points)
    (hA : ∀ p ∈ (M*d).primeFactors, IsUnit (A p))
    {B : ℤ} (hB : (E:ℤ)∣B) (hb : (M*d).Coprime (B/(E:ℤ)).natAbs) (k : ℤ) :
    completed M d c e E n₀ A ρ B k =
      line_phase M d₀ c e n₀ ρ k *
        (local_sum d (moving_coeff M c e A d) 1 ((B/(E:ℤ))*k) *
         local_sum M (fixed_coeff M c e A) d ((B/(E:ℤ))*k)) := by
  let : NeZero (M*d) := ⟨hL.ne_zero⟩
  have hc := (Nat.coprime_of_squarefree_mul hL).symm
  have hs : ((M*d:ℕ):ZMod (c*e))=((M*d₀:ℕ):ZMod (c*e)) := by
    rw [Nat.cast_mul,Nat.cast_mul,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hd]
  have he (p : ℕ) (hp : p∈(M*d).primeFactors) :
      prime_transform p (polar (M*d) d c E A ρ B) (scaled p (k:ZMod (c*e*(M*d)))) =
      (Real.sqrt p:ℂ) * piece (M*d) d c e A ρ (B/E) k p := by
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact complete_prime (Nat.dvd_of_mem_primeFactors hp) hL hE hC A ρ (hA p hp) hB hb k
  have hp : (0:ℝ)<(M*d:ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hL.ne_zero
  have hn : (Real.sqrt (M*d:ℕ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  rw [completed,dite_eq_left hL.ne_zero,class_crt hC hL,prod_congr rfl he,
    prod_mul_distrib,sqrt_product hL,split_pieces hc,hs,line_phase,div_eq_iff hn]
  ring

theorem amplitude_unit {L p c e : ℕ} [Fact p.Prime] (hL : Squarefree L)
    (hp : p∣L) (hC : (c*e).Coprime L) {A : ZMod p} (hu : IsUnit A) :
    IsUnit (amplitude c e (L/p) A) := by
  have hc := unit_at hp (hC.of_dvd_left (dvd_mul_right c e))
  have he := unit_at hp (hC.of_dvd_left (dvd_mul_left e c))
  have hm := isUnit_iff_ne_zero.mp (complement_unit hL hp)
  exact hu.mul (isUnit_iff_ne_zero.mpr (inv_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc) he) (pow_ne_zero 2 hm))))

theorem outer_unit {M d c e : ℕ} (hL : Squarefree (M*d))
    (hC : (c*e).Coprime (M*d)) (A : Points)
    (hA : ∀ p ∈ (M*d).primeFactors, IsUnit (A p)) :
    (∀ p ∈ M.primeFactors, IsUnit (fixed_coeff M c e A p)) ∧
    (∀ p ∈ d.primeFactors, IsUnit (moving_coeff M c e A d p)) := by
  have hc := Nat.coprime_of_squarefree_mul hL
  constructor
  · intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    refine amplitude_unit hL.of_mul_left (Nat.dvd_of_mem_primeFactors hp)
      (hC.of_dvd_right (dvd_mul_right M d)) (hA p ?_)
    rw [hc.primeFactors_mul]
    exact mem_union.mpr (Or.inl hp)
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hv := Nat.dvd_of_mem_primeFactors hp
  rw [moving_coeff,← Nat.mul_div_assoc M hv]
  refine amplitude_unit hL (dvd_mul_of_dvd_right hv M) hC (hA p ?_)
  rw [hc.primeFactors_mul]
  exact mem_union.mpr (Or.inr hp)

theorem full_gcd {E : ℕ} (hE : 0<E) (M d : ℕ) (B : ℤ) :
    B.natAbs.gcd (E*(M*d))=E ↔ (E:ℤ)∣B ∧
      M.Coprime (B/(E:ℤ)).natAbs ∧ d.Coprime (B/(E:ℤ)).natAbs := by
  have hf (hb : (E:ℤ)∣B) : B.natAbs.gcd (E*(M*d))=E ↔
      (M*d).Coprime (B/(E:ℤ)).natAbs := by
    have hh : B.natAbs = E*(B/(E:ℤ)).natAbs := by
      simpa only [Int.natAbs_mul,Int.natAbs_natCast] using
        congrArg Int.natAbs (Int.mul_ediv_cancel' hb).symm
    rw [hh,Nat.gcd_mul_left,Nat.gcd_comm _ (M*d)]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hE (h.trans (Nat.mul_one E).symm),
      fun h => by rw [h.gcd_eq_one,mul_one]⟩
  rw [← Nat.coprime_mul_iff_left]
  constructor
  · intro h
    have hi : E∣B.natAbs := h ▸ Nat.gcd_dvd_left B.natAbs (E*(M*d))
    have hv := Int.natCast_dvd.mpr hi
    exact ⟨hv,(hf hv).mp h⟩
  rintro ⟨h,h'⟩
  exact (hf h).mpr h'

def freq_box (a b H K : ℕ) (t : Triple) : Prop :=
  t.1.1 ≠ 0 ∧ t.1.2 ≠ 0 ∧ t.2 ≠ 0 ∧ det b a t ≠ 0 ∧
    |t.1.1|≤H ∧ |t.1.2|≤H ∧ |t.2|≤K

theorem freq_bounds {a b H K E : ℕ} {X : ℝ} (hE : 0<E)
    (hX : ((a:ℝ)+b)*H*K≤E*X)
    {t : Triple} (ht : freq_box a b H K t) (he : (E:ℤ)∣det b a t) :
    marked a b E H t ∧ value b a E t ≠ 0 ∧ |(value b a E t:ℝ)|≤X := by
  obtain ⟨_,_,hk,hB,h₁,h₂,h₃⟩ := ht
  have hdet : |det b a t| ≤ ((a:ℤ)+b)*H := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg a),
      abs_of_nonneg (Int.natCast_nonneg b),add_mul,mul_comm (a:ℤ),mul_comm (b:ℤ)]
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (Int.natCast_nonneg _))
  have heq : (E:ℤ)*value b a E t = det b a t * t.2 := by
    rw [value,← mul_assoc,Int.mul_ediv_cancel' he]
  have hne : value b a E t≠0 := right_ne_zero_of_mul (heq.trans_ne (mul_ne_zero hB hk))
  have hm : (E:ℤ)*|value b a E t| ≤ ((a:ℤ)+b)*H*K := by
    have h := mul_le_mul hdet h₃ (abs_nonneg _) (by positivity)
    rwa [← abs_mul,← heq,abs_mul,abs_of_nonneg (Int.natCast_nonneg E)] at h
  have hr : (E:ℝ)*|(value b a E t:ℝ)|≤((a:ℝ)+b)*H*K := by exact_mod_cast hm
  exact ⟨⟨(abs_le.mp h₁).1,(abs_le.mp h₁).2,he⟩,hne,
    le_of_mul_le_mul_left (hr.trans hX) (by positivity)⟩

def phase_family (M a b E : ℕ) (F : Finset Triple) :=
  F.filter (fun t => (E:ℤ)∣det b a t ∧ M.Coprime (det_abs a b E t))

def complete_profile (M c e E : ℕ) [NeZero (c*e)] (n₀ : ZMod (c*e)) (A ρ : Points)
    (U : Finset ℕ) (a b : ℕ) (F : Finset Triple)
    (v : Triple → ℂ) (m : ∀ d, ZMod d → ℂ) (D : ℝ) (ψ χ : 𝓢(ℝ,ℂ)) (r s k : ℝ) :=
  ∑ d ∈ U, ∑ t ∈ F, if (det b a t).natAbs.gcd (E*(M*d))=E then
    m d (value b a E t) * completed M d c e E n₀ A ρ (det b a t) t.2 *
      (v t * profile ψ χ r s k t (D/d)) else 0

theorem complete_profile_eq {M d₀ c e E : ℕ} [NeZero (c*e)] (n₀ : ZMod (c*e)) (A ρ : Points)
    (hE : 0<E) (U : Finset ℕ)
    (hu : ∀ d ∈ U, Squarefree (M*d) ∧ E.Coprime (M*d) ∧ (c*e).Coprime (M*d) ∧
      d ≡ d₀ [MOD c*e])
    (hA : ∀ d ∈ U, ∀ p ∈ (M*d).primeFactors, IsUnit (A p))
    (a b : ℕ) (F : Finset Triple) (v : Triple → ℂ) (m : ∀ d, ZMod d → ℂ)
    (D : ℝ) (ψ χ : 𝓢(ℝ,ℂ)) (r s k : ℝ) :
    complete_profile M c e E n₀ A ρ U a b F v m D ψ χ r s k =
      profile_sum M (fixed_coeff M c e A) U (moving_coeff M c e A) a b E
        (phase_family M a b E F) (fun t => v t * line_phase M d₀ c e n₀ ρ t.2)
        m D ψ χ r s k := by
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hL,hE',hC,hd'⟩ := hu d hd
  simp only [row_map,LinearMap.coe_mk,AddHom.coe_mk,phase_family,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  have he : (det b a t).natAbs.gcd (E*(M*d))=E ↔
      (E:ℤ)∣det b a t ∧ M.Coprime (det_abs a b E t) ∧ d.Coprime (det_abs a b E t) :=
    full_gcd hE M d _
  by_cases ht : (E:ℤ)∣det b a t ∧ M.Coprime (det_abs a b E t)
  · by_cases hj : d.Coprime (det_abs a b E t)
    · rw [ite_eq_left (he.mpr ⟨ht.1,ht.2,hj⟩),ite_eq_left ht,ite_eq_left hj,
        completed_eq hL hE' hC hd' n₀ A ρ (hA d hd) ht.1
          (Nat.coprime_mul_iff_left.mpr ⟨ht.2,hj⟩)]
      unfold value
      ring
    rw [ite_eq_right (fun hh => hj (he.mp hh).2.2),ite_eq_left ht,ite_eq_right hj]
  rw [ite_eq_right (fun hh => ht ⟨(he.mp hh).1,(he.mp hh).2.1⟩),ite_eq_right ht]


set_option maxHeartbeats 1000000 in
/-- Original complete sum and three signed Fourier frequencies on actual squarefree
moduli. No restrictions on the gcd of k with the real modulus are imposed. -/
theorem physical_window (hK : AllIncidenceRankFourBounds) (ε : ℝ) (hε : 0<ε) :
    ∃ C₀ : ℝ, 0<C₀ ∧ ∀ M : ℕ, ∀ [NeZero M], Squarefree M →
      ∀ d₀ c e E : ℕ, ∀ [NeZero (c*e)], 0<E → e∣E →
      ∀ n₀ : ZMod (c*e), ∀ A ρ : Points, ∀ D X : ℝ, 0<D → 0<X → 2*X<M →
      ∀ U : Finset ℕ, (∀ d ∈ U, Squarefree (E*(M*d)) ∧ c.Coprime (E*(M*d)) ∧
        d ≡ d₀ [MOD c*e] ∧ D≤d ∧ (d:ℝ)≤2*D) →
      (∀ d ∈ U, ∀ p ∈ (M*d).primeFactors, IsUnit (A p)) →
      ∀ a b H K : ℕ, a.Coprime b → 0<b → ((a:ℝ)+b)*H*K≤E*X →
      ∀ F : Finset Triple, (∀ t ∈ F, freq_box a b H K t) →
      ∀ v : Triple → ℂ, ∀ V : ℝ, 0≤V → (∀ t ∈ F, ‖v t‖≤V) →
      ∀ B : ℝ, ∀ m : (∀ d, ZMod d → ℂ), (∀ d ∈ U, ∀ t, ‖m d t‖≤B) →
      ∀ ψ χ : 𝓢(ℝ,ℂ), ∀ r s k : ℝ,
      ‖complete_profile M c e E n₀ A ρ U a b F v m D ψ χ r s k‖^2 ≤
        (5*(cap ψ χ)^3/2)^2 * C₀ * (M:ℝ)^ε * D^2 * B^2 *
        (D+X*Real.sqrt M/D+Real.sqrt M) * ((V*((2*H/b+1:ℕ):ℝ))^2*X) := by
  obtain ⟨C₀,hC,h⟩ := smooth_window hK ε hε
  refine ⟨C₀,hC,?_⟩
  intro M _ hM d₀ c e E _ hE he n₀ A ρ D X hd hx hq U hu hA a b H K hab hb hX F hf v V hv hw B m hm ψ χ r s k
  rcases U.eq_empty_or_nonempty with hz|hn
  · subst U
    rw [complete_profile,sum_empty,norm_zero]
    norm_num
    positivity
  obtain ⟨q,hq'⟩ := hn
  have hh (d : ℕ) (h : d∈U) : Squarefree (M*d) ∧ E.Coprime (M*d) ∧
      (c*e).Coprime (M*d) ∧ d ≡ d₀ [MOD c*e] := by
    obtain ⟨hs,hc,hr,_⟩ := hu d h
    have hg := Nat.coprime_of_squarefree_mul hs
    exact ⟨hs.of_mul_right,hg,Nat.coprime_mul_iff_left.mpr
      ⟨hc.of_dvd_right (dvd_mul_left _ _),hg.of_dvd_left he⟩,hr⟩
  have hu' (d : ℕ) (hd : d∈U) :
      d.Coprime M ∧ Squarefree d ∧ D≤d ∧ (d:ℝ)≤2*D := by
    have hs := (hh d hd).1
    exact ⟨(Nat.coprime_of_squarefree_mul hs).symm,hs.of_mul_right,(hu d hd).2.2.2⟩
  have hr (d : ℕ) (hd : d∈U) :=
    outer_unit (hh d hd).1 (hh d hd).2.2.1 A (hA d hd)
  have hF (t : Triple) (ht : t∈phase_family M a b E F) :
      marked a b E H t ∧ value b a E t≠0 ∧ |(value b a E t:ℝ)|≤X :=
    freq_bounds hE hX (hf t (mem_filter.mp ht).1) (mem_filter.mp ht).2.1
  rw [complete_profile_eq n₀ A ρ hE U hh hA]
  refine h M hM _ (hr q hq').1 D X hd hx hq U hu' _ (fun d hd => (hr d hd).2)
    a b E H hab hb hE (phase_family M a b E F) (fun t ht => (hF t ht).1)
    (fun t ht => (hF t ht).2) _ V hv ?_ B m hm ψ χ r s k
  intro t ht
  rw [norm_mul,line_norm,mul_one]
  exact hw t (mem_filter.mp ht).1

#print axioms physical_window
#print axioms line_norm
#print axioms completed_eq
#print axioms amplitude_unit
#print axioms outer_unit
#print axioms full_gcd
#print axioms freq_bounds
#print axioms complete_profile_eq
end PrimeGap37.PeriodFront.Window


