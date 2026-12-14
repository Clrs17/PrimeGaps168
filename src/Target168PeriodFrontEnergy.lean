import Target168DeterminantSelections
import Target168SwitchLocal

/-! target168_periodfront_energy.md §§1–2.  Both frequencies and the
signed Poisson label are retained in the coefficient energy.  No
estimate for an infinite sum or a sheaf is postulated. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront
open PrimeGap37.MissingMacro

/-- On the Möbius factor e, the extra allowed residue is either zero or
the second pole -ℓ r₀ E₁ d'.  The factor t is (ce/p)M. -/
theorem sieve_line {p : ℕ} [Fact p.Prime] (k ℓ r₀ E₁ t d : ZMod p)
    (hd : d ≠ 0) (second : Bool) :
    k * (if second then -(ℓ*r₀*E₁*d) else 0) / (t*d) =
      (if second then -k*(ℓ*r₀*E₁)/t else 0) := by
  cases second
  · simp
  · simpa only [ite_true,one_mul,mul_neg,neg_div,neg_mul,mul_div_assoc,
      div_mul_eq_mul_div,mul_assoc] using
      (PrimeGap37.SwitchLocal.fixed_shift k (ℓ*r₀*E₁) 1 1 t d hd)

abbrev Triple := (ℤ × ℤ) × ℤ

/-- w and z are the reduced integers w/g, w'/g. -/
def det (w z : ℤ) (r : Triple) : ℤ := r.1.1*z-r.1.2*w
def value (w z E : ℤ) (r : Triple) : ℤ := det w z r / E * r.2

/-- A signed product j fixes k when the signed divisor B' is given.
For fixed B' the first frequency has a prescribed class modulo w/g. -/
theorem product_multiplicity {w z E H j : ℤ} {S : Finset Triple}
    (hw : 0 < w) (hc : IsCoprime w z) (hj : j ≠ 0)
    (hS : ∀ r ∈ S, -H ≤ r.1.1 ∧ r.1.1 ≤ H ∧ E ∣ det w z r) :
    (S.filter (fun r => value w z E r = j)).card ≤
      j.divisors.card * (Icc (0:ℤ) (2*H/w)).card := by
  rw [←card_product]
  let ix : Triple → ℤ × ℤ := fun r => (det w z r/E,(r.1.1+H)/w)
  refine card_le_card_of_injOn ix ?_ ?_
  · intro r hr
    obtain ⟨hs,hv⟩ := mem_filter.mp hr
    obtain ⟨hl,hu,_⟩ := hS r hs
    exact mem_product.mpr ⟨Int.mem_divisors.mpr ⟨⟨r.2,hv.symm⟩,hj⟩,
      mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hw.le,Int.ediv_le_ediv hw (by omega)⟩⟩
  · intro r hr s hs h
    obtain ⟨hr',hra⟩ := mem_filter.mp hr
    obtain ⟨hs',hsa⟩ := mem_filter.mp hs
    have hx : det w z r/E = det w z s/E := congrArg Prod.fst h
    have hy : (r.1.1+H)/w = (s.1.1+H)/w := congrArg Prod.snd h
    have hdet : det w z r = det w z s := by
      rw [←Int.ediv_mul_cancel (hS r hr').2.2,←Int.ediv_mul_cancel (hS s hs').2.2,hx]
    have hk : r.2 = s.2 := by
      unfold value at hra hsa
      rw [hx] at hra
      exact mul_left_cancel₀ (left_ne_zero_of_mul (hra.trans_ne hj)) (hra.trans hsa.symm)
    unfold det at hdet
    have hdiv : w ∣ (s.1.1+H)-(r.1.1+H) := by
      apply hc.dvd_of_dvd_mul_right
      exact ⟨s.1.2-r.1.2, by linear_combination -hdet⟩
    have hrem := (ZMod.intCast_eq_intCast_iff' _ _ _).mp
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
        (show (w.natAbs:ℤ) ∣ (s.1.1+H)-(r.1.1+H) by
          rwa [Int.natCast_natAbs,abs_of_pos hw]))
    rw [Int.natCast_natAbs,abs_of_pos hw] at hrem
    have h₁ : r.1.1=s.1.1 := by
      have ha := Int.emod_add_mul_ediv (r.1.1+H) w
      rw [hrem,hy,Int.emod_add_mul_ediv] at ha
      omega
    rw [h₁] at hdet
    have h₂ := mul_right_cancel₀ hw.ne' (sub_right_inj.mp hdet)
    exact Prod.ext (Prod.ext h₁ h₂) hk

/-- Square sum before taking a supremum over the number of real
determinant/Poisson products. This also permits arbitrary deletions of
triples by the original nonzero-frequency and gcd tests. -/
theorem product_energy {w z E H : ℤ} {S : Finset Triple}
    (hw : 0 < w) (hc : IsCoprime w z)
    (hS : ∀ r ∈ S, -H ≤ r.1.1 ∧ r.1.1 ≤ H ∧ E ∣ det w z r)
    (hn : ∀ r ∈ S, value w z E r ≠ 0) (F : Triple → ℂ) :
    let J := S.image (value w z E)
    (∑ j ∈ J, ‖∑ r ∈ S with value w z E r = j, F r‖^2) ≤
      ((J.sup fun j => j.divisors.card : ℕ) * ((Icc (0:ℤ) (2*H/w)).card:ℝ)) *
      ∑ r ∈ S, ‖F r‖^2 := by
  intro J
  let K : ℝ := (J.sup fun j => j.divisors.card : ℕ) * ((Icc (0:ℤ) (2*H/w)).card:ℝ)
  calc
    _ ≤ ∑ j ∈ J, K * ∑ r ∈ S with value w z E r = j, ‖F r‖^2 := by
      refine sum_le_sum fun j hj => ?_
      have hz : j ≠ 0 := by
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
        exact hn r hr
      let A := S.filter fun r => value w z E r = j
      have hcard : (A.card:ℝ) ≤ K := by
        have hn' := Nat.mul_le_mul_right (Icc (0:ℤ) (2*H/w)).card
          (le_sup (f:=fun j : ℤ => j.divisors.card) hj)
        have hl := (product_multiplicity hw hc hz hS).trans hn'
        unfold K A
        exact_mod_cast hl
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A F) 2).trans ?_
      have cs : (∑ r ∈ A, ‖F r‖)^2 ≤ A.card * ∑ r ∈ A, ‖F r‖^2 := by
        simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun r => ‖F r‖)
      exact cs.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = _ := by
      rw [←mul_sum]
      exact congrArg (K * ·) (sum_fiberwise_of_maps_to
        (fun _ => mem_image_of_mem (value w z E)) (fun r => ‖F r‖^2))

/-- Logarithmic losses relative to sqrt(H/V) W sqrt(L)/N after removing
the 1/E₁ reserved for the harmonic average. The actual multiplicity A is
bounded by 2cg. The 2 costs only a constant. -/
theorem losses {c a g E₁ E₂ e A : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hg : 0 ≤ g) (he : 0 ≤ e)
    (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) (hcA : A ≤ c+g) :
    let E := E₁+E₂
    let F := A/2-5*c/2-a-g-E
    F+c+a+g+E-(E₁+e)/2 ≤ g/2 ∧
    F+E₁/2-(2*c+a+g+E₂)/4 ≤ 0 ∧
    F+(2*c+a+g+E₂)/4 ≤ 0 := by
  dsimp only
  repeat' apply And.intro
  all_goals linarith

theorem true_powers {t γ σ h v b f : ℝ}
    (hb : γ-2*h-f-0.000002 ≤ b) (hu : b ≤ γ-2*h-0.000002)
    (hg : 2*v < γ)
    (hineq : 6*t+3*σ+5*v+12*h+3*(f+0.000003) < 10*γ) :
    let u := 2*t-γ+σ+v
    let P := u+h+v-γ
    let C := u/2+(3*h+v)/2-γ
    C+(b-P)/2 < 0 ∧ C+(u-3*b)/4 < 0 ∧ C-(u-b)/4 < 0 := by
  dsimp only
  repeat' apply And.intro
  all_goals linarith

theorem single_guard {t t₀ γ γ₀ σ h v d e f : ℝ}
    (ht : t ≤ t₀) (hγ : γ₀ ≤ γ) (hσ : σ ≤ e+0.000002)
    (hh : h=2*t-1+σ) (hv : v ≤ h+d+0.000002)
    (hc : let H := 2*t₀-1+e+0.000003
          6*t₀+3*(e+0.000003)+5*(H+d+0.000003)+12*H+3*(f+0.000003) < 10*γ₀) :
    6*t+3*σ+5*v+12*h+3*(f+0.000003) < 10*γ := by
  dsimp only at hc
  linarith

private theorem residual {Q A : Root} {f : ℝ}
    (hQ : ∀ v ∈ Q, 0 ≤ v) (ha : A ⊆ Q)
    (hp : ∀ p ∈ Q \ A, below A p < p)
    (h : PairTest Q f) :
    Thin (Q \ A) f := by
  intro p hh
  by_cases hs : f < p
  · linarith [h p (mem_sdiff.mp hh).1 hs,hp p hh,below_sdiff ha p]
  · have hpos : 0 ≤ below (Q \ A) p :=
      sum_nonneg (fun v hx => hQ v (mem_sdiff.mp (mem_filter.mp hx).1).1)
    linarith

/- Either first target can be used. The third target is gamma - 2h -
2μ, with h determined by the actual common factor, after the first two
divisor selections. -/
set_option maxHeartbeats 1400000 in
theorem actual_factors {Q : Root} {t γ d e f s : ℝ}
    (hQ : ∀ v ∈ Q, 0 ≤ v) (hm : mass Q = t)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h₁ : Thin Q d) (h₂ : PairTest Q e) (h₃ : ThirdTest Q f)
    (ht : 0.515 ≤ t) (hg : 0.39 ≤ γ)
    (hs : 0 ≤ s) (hs' : s ≤ t-γ) (he' : e+0.000003 < 0.02)
    (hb : 2*(2*t-1+e+0.000003)+f+0.000003 < γ) :
    ∃ S ⊆ Q, ∃ V ⊆ Q \ S, ∃ D ⊆ ((Q \ S) \ V),
      let R := (Q \ S) \ V
      let σ := γ-mass R
      let h := 2*t-1+σ
      0.000002 ≤ σ ∧ σ ≤ e+0.000002 ∧
      s-d ≤ mass S ∧ mass S ≤ s ∧
      mass V = t-γ+σ-mass S ∧
      γ-2*h-f-0.000002 ≤ mass D ∧ mass D ≤ γ-2*h-0.000002 := by
  obtain ⟨S,hS,sl,su,sp⟩ := take_once hs (by linarith) hd h₁
  have sm : mass (Q \ S) + mass S = mass Q := sum_sdiff hS
  have ep := residual hQ hS sp h₂
  have fp : PairTest (Q \ S) f := by
    intro p hp hh
    linarith [h₃ p (mem_sdiff.mp hp).1 hh,sp p hp,below_sdiff hS p]
  obtain ⟨V,hV,vl,vu,vp⟩ := take_once (s:=t-γ-mass S+e+0.000002)
    (by linarith) (by linarith) he ep
  have vm : mass ((Q \ S) \ V) + mass V = mass (Q \ S) := sum_sdiff hV
  have hqs : ∀ v ∈ Q \ S, 0 ≤ v := fun v hv => hQ v (mem_sdiff.mp hv).1
  have fr := residual hqs hV vp fp
  let h := 2*t-1+(γ-mass ((Q \ S) \ V))
  obtain ⟨D,hD,dl,du,_⟩ := take_once (s:=γ-2*h-0.000002)
    (by unfold h; linarith) (by unfold h; linarith) hf fr
  refine ⟨S,hS,V,hV,D,hD,?_⟩
  dsimp only
  unfold h at dl du
  repeat' apply And.intro
  all_goals linarith

theorem single_width {t γ σ d S : ℝ}
    (hl : 1-t-γ-0.000002-d ≤ S) (hu : S ≤ 1-t-γ-0.000002) :
    let h := 2*t-1+σ
    let v := t-γ+σ-S
    h+0.000002 ≤ v ∧ v ≤ h+d+0.000002 := by
  dsimp only
  constructor <;> linarith

theorem double_width {t γ σ d e S : ℝ}
    (hl : max 0 (0.5-γ-0.000002)-d ≤ S)
    (hu : S ≤ max 0 (0.5-γ-0.000002))
    (hg : γ ≤ 0.5) (hs : 0.000002 ≤ σ) (he : σ ≤ e+0.000002) :
    let h := 2*t-1+σ
    let v := 2*(t-γ+σ-S)
    h+0.000002 ≤ v ∧ v ≤ h+2*d+e+0.000006 := by
  dsimp only
  rcases le_total 0 (0.5-γ-0.000002) with hh | hh
  · rw [max_eq_right hh] at hl hu
    constructor <;> linarith
  · rw [max_eq_left hh] at hl hu
    constructor <;> linarith

#print axioms sieve_line
#print axioms product_multiplicity
#print axioms product_energy
#print axioms losses
#print axioms true_powers
#print axioms single_guard
#print axioms actual_factors
#print axioms single_width
#print axioms double_width
end PrimeGap37.PeriodFront
