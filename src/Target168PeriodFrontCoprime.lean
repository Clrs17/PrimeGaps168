import Target168PeriodFrontFold

/-! target168_periodfront_window.md §12. Restore gcd(d,B/E) = 1 with the original
phase values throughout. The signed combination includes all permitted j. -/
noncomputable section
open Finset PrimeGap182Audit
open scoped ArithmeticFunction.Moebius
namespace PrimeGap37.PeriodFront.Window

def divisors_of (U : Finset ℕ) := U.biUnion Nat.divisors
def quotients (U : Finset ℕ) (j : ℕ) :=
  (U.filter (fun d => j∣d)).image (fun d => d/j)

theorem quotient_mem {j q : ℕ} {U : Finset ℕ} (hq : q ∈ quotients U j) : j*q ∈ U := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
  rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]
  exact (mem_filter.mp hd).1

theorem quotient_sum (U : Finset ℕ) (j : ℕ) (g : ℕ → ℂ) :
    (∑ d ∈ U with j∣d, g d) = ∑ q ∈ quotients U j, g (j*q) := by
  let S := U.filter (fun d => j∣d)
  have hi : Set.InjOn (fun d => d/j) (S:Set ℕ) := by
    intro v hv w hw he
    have he' : v/j=w/j := he
    rw [← Nat.mul_div_cancel' (mem_filter.mp hv).2,he',Nat.mul_div_cancel' (mem_filter.mp hw).2]
  rw [quotients,sum_image hi]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.mul_div_cancel' (mem_filter.mp hd).2]

theorem mu_sum (n : ℕ) :
    (∑ j ∈ n.divisors, (μ j:ℂ)) = if n=1 then 1 else 0 := by
  simpa only [ArithmeticFunction.coe_zeta_mul_apply,ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using
    congrArg (fun f : ArithmeticFunction ℂ => f n)
      (ArithmeticFunction.coe_zeta_mul_coe_moebius (R:=ℂ))

theorem mu_mask {U : Finset ℕ} {d : ℕ} (hd : d∈U) (hn : d≠0) (r : ℕ) (z : ℂ) :
    (if d.Coprime r then z else 0) =
      ∑ j ∈ divisors_of U, if j∣d then (if j∣r then (μ j:ℂ)*z else 0) else 0 := by
  have hg := (Nat.gcd_pos_of_pos_left r (Nat.pos_of_ne_zero hn)).ne'
  have he : (divisors_of U).filter (fun j => j∣d ∧ j∣r) = (d.gcd r).divisors := by
    ext j
    constructor
    · intro hj
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hj
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h₁ h₂,hg⟩
    intro hj
    have hv := (Nat.mem_divisors.mp hj).1
    have h₁ := hv.trans (Nat.gcd_dvd_left d r)
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨d,hd,Nat.mem_divisors.mpr ⟨h₁,hn⟩⟩,
      h₁,hv.trans (Nat.gcd_dvd_right _ _)⟩
  calc
    _ = (∑ j ∈ (d.gcd r).divisors, (μ j:ℂ))*z := by
      rw [mu_sum]
      simp only [Nat.Coprime,ite_mul,one_mul,zero_mul]
    _ = _ := by
      rw [← he,sum_mul,sum_filter]
      exact sum_congr rfl fun j _ => by by_cases hj : j∣d <;> simp [hj]

theorem expand_mask {ι : Type*} (U : Finset ℕ) (F : Finset ι) (r : ι → ℕ)
    (hU : ∀ d ∈ U, d≠0) (g : ℕ → ι → ℂ) :
    (∑ d ∈ U, ∑ t ∈ F, if d.Coprime (r t) then g d t else 0) =
    ∑ j ∈ divisors_of U, (μ j:ℂ) *
      ∑ q ∈ quotients U j, ∑ t ∈ F with j∣r t, g (j*q) t := by
  calc
    _ = ∑ d ∈ U, ∑ j ∈ divisors_of U, ∑ t ∈ F,
        if j∣d then (if j∣r t then (μ j:ℂ)*g d t else 0) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [sum_comm (s:=divisors_of U)]
      exact sum_congr rfl fun t _ => mu_mask hd (hU d hd) (r t) (g d t)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← quotient_sum U j (fun d => ∑ t ∈ F with j∣r t, g d t),sum_filter,mul_sum]
      refine sum_congr rfl fun d _ => ?_
      by_cases hj : j∣d <;> simp [hj,sum_filter,mul_sum]

theorem mu_bound (J : Finset ℕ) (G : ℕ → ℂ) {P : ℝ} (hp : 0≤P)
    (hg : ∀ j ∈ J, ‖G j‖^2 ≤ P/(j:ℝ)^4) :
    ‖∑ j ∈ J, (μ j:ℂ)*G j‖^2 ≤ (Real.pi^2/6)^2*P := by
  have hμ (j : ℕ) : ‖(μ j:ℂ)‖ ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or j with he|he|he <;> simp [he]
  have hi (j : ℕ) (hj : j ∈ J) : ‖(μ j:ℂ)*G j‖ ≤ (1/(j:ℝ)^2)*Real.sqrt P := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hμ j)).trans ?_
    apply le_of_sq_le_sq (a:=‖G j‖) (b:=1/(j:ℝ)^2*Real.sqrt P) _ (by positivity)
    refine (hg j hj).trans (le_of_eq ?_)
    rw [mul_pow,Real.sq_sqrt hp,div_pow,one_pow,← pow_mul]
    ring
  have hs : (∑ j ∈ J, (1:ℝ)/(j:ℝ)^2) ≤ Real.pi^2/6 :=
    (hasSum_zeta_two.summable.sum_le_tsum J (fun _ _ => by positivity)).trans_eq
      hasSum_zeta_two.tsum_eq
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum hi)) 2).trans ?_
  rw [← sum_mul,mul_pow,Real.sq_sqrt hp]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs _) hp

/-- r = |B/E|, with the integer sign still preserved by value. -/
def det_abs (a b E : ℕ) (t : Triple) := (det b a t/(E:ℤ)).natAbs

theorem marked_of_dvd {a b E H j : ℕ} {t : Triple}
    (h : marked a b E H t) (hj : j∣det_abs a b E t) : marked a b (E*j) H t := by
  refine ⟨h.1,h.2.1,?_⟩
  have hd : (j:ℤ) ∣ det b a t/(E:ℤ) := Int.natCast_dvd.mpr hj
  have ht := mul_dvd_mul_left (E:ℤ) hd
  rw [Int.mul_ediv_cancel' h.2.2] at ht
  rw [Nat.cast_mul]
  exact ht

def coprime_sum (M : ℕ) (η : ∀ p, ZMod p) (U : Finset ℕ)
    (θ : ℕ → ∀ p, ZMod p) (a b E : ℕ) (F : Finset Triple)
    (c : Triple → ℂ) (m : ∀ d, ZMod d → ℂ) :=
  ∑ d ∈ U, ∑ t ∈ F, if d.Coprime (det_abs a b E t) then
    m d (value b a E t) * local_sum d (θ d) 1 (value b a E t) *
    (c t * local_sum M η d (value b a E t)) else 0

theorem coprime_window (hK : AllIncidenceRankFourBounds) (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ M : ℕ, ∀ [NeZero M], Squarefree M →
      ∀ η : (∀ p, ZMod p), (∀ p ∈ M.primeFactors, IsUnit (η p)) →
      ∀ D X : ℝ, 0<D → 0<X → 2*X<M →
      ∀ U : Finset ℕ, (∀ d ∈ U, d.Coprime M ∧ Squarefree d ∧ D≤d ∧ (d:ℝ)≤2*D) →
      ∀ θ : (ℕ → ∀ p, ZMod p), (∀ d ∈ U, ∀ p ∈ d.primeFactors, IsUnit (θ d p)) →
      ∀ a b E H : ℕ, a.Coprime b → 0<b → 0<E →
      ∀ F : Finset Triple, (∀ t ∈ F, marked a b E H t) →
      (∀ t ∈ F, value b a E t≠0 ∧ |(value b a E t:ℝ)|≤X) →
      ∀ c : Triple → ℂ, ∀ C : ℝ, 0≤C → (∀ t ∈ F, ‖c t‖≤C) →
      ∀ B : ℝ, ∀ m : (∀ d, ZMod d → ℂ), (∀ d ∈ U, ∀ t, ‖m d t‖≤B) →
      ‖coprime_sum M η U θ a b E F c m‖^2 ≤
        K * (M:ℝ)^ε * D^2 * B^2 * (D+X*Real.sqrt M/D+Real.sqrt M) *
          ((C*((2*H/b+1:ℕ):ℝ))^2*X) := by
  obtain ⟨K,hk,h⟩ := triple_window hK ε hε
  refine ⟨(Real.pi^2/6)^2*K,by positivity,?_⟩
  intro M _ hM η hη D X hd hx hq U hu θ hθ a b E H hab hb hE F hf hs c C hC hw B m hm
  let F' (j : ℕ) := F.filter (fun t => j∣det_abs a b E t)
  let G (j : ℕ) := ∑ q ∈ quotients U j,
    triple_row M η j q (θ (j*q)) a b E (F' j) c (m (j*q))
  let P := K * (M:ℝ)^ε * D^2 * B^2 * (D+X*Real.sqrt M/D+Real.sqrt M) *
      ((C*((2*H/b+1:ℕ):ℝ))^2*X)
  have hG (j : ℕ) (hj : j ∈ divisors_of U) : ‖G j‖^2 ≤ P/(j:ℝ)^4 := by
    obtain ⟨d,hd',hj'⟩ := mem_biUnion.mp hj
    have hdv := (Nat.mem_divisors.mp hj').1
    have hsj := (hu d hd').2.1.squarefree_of_dvd hdv
    have hc := (hu d hd').1.of_dvd_left hdv
    have hu' (q : ℕ) (hq : q ∈ quotients U j) :
        q.Coprime M ∧ Squarefree (j*q) ∧ D≤j*(q:ℝ) ∧ j*(q:ℝ)≤2*D := by
      obtain ⟨hco,hf,hl,hr⟩ := hu _ (quotient_mem hq)
      rw [Nat.cast_mul] at hl hr
      exact ⟨hco.of_dvd_left (dvd_mul_left _ _),hf,hl,hr⟩
    refine h M hM η hη D X hd hx hq j hsj hc (quotients U j) hu' θ
      (fun q hq => hθ _ (quotient_mem hq)) a b E H hab hb hE (F' j)
      (fun t ht => marked_of_dvd (hf t (mem_filter.mp ht).1) (mem_filter.mp ht).2)
      (fun t ht => hs t (mem_filter.mp ht).1) c C hC
      (fun t ht => hw t (mem_filter.mp ht).1) B m (fun q hq => hm _ (quotient_mem hq))
  rw [coprime_sum,expand_mask U F (det_abs a b E) (fun d hd => (hu d hd).2.1.ne_zero)]
  refine (mu_bound (divisors_of U) G (by unfold P; positivity) hG).trans (le_of_eq ?_)
  unfold P
  ring

#print axioms quotient_mem
#print axioms quotient_sum
#print axioms mu_sum
#print axioms mu_mask
#print axioms expand_mask
#print axioms mu_bound
#print axioms marked_of_dvd
#print axioms coprime_window
#print axioms hasSum_zeta_two
end PrimeGap37.PeriodFront.Window
