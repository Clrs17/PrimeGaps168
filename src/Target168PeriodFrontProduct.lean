import Target168PeriodFrontWindow
import IncidenceShearedBox

/-! target168_periodfront_window.md §§2–3,6. The row and CRT normalization are
the ones in PrimeGap182Audit. Only the final box estimate uses the explicit
rank-four finite-sum premise. -/
noncomputable section
open Finset PrimeGap182Audit
open scoped Matrix
namespace PrimeGap37.PeriodFront.Window

theorem incidence_eq {q : ℕ} [NeZero q] (A e g b : ZMod q) :
    R A e g b = incidenceMatrixMod A (e,g) b := by
  classical
  unfold R incidenceMatrixMod
  dsimp
  rw [show e*g+e^2*b=e*(g+e*b) by ring]

section Split
variable {m n : ℕ} [NeZero m] [NeZero n]

theorem completed_split (h : m.Coprime n) (A e x : ZMod (m*n)) :
    J A e x =
    J (incidenceCRTScaledLeft h A) (incidenceCRTLeft h e) (incidenceCRTScaledLeft h x) *
    J (incidenceCRTScaledRight h A) (incidenceCRTRight h e) (incidenceCRTScaledRight h x) := by
  let f (b : ZMod m) := R (incidenceCRTScaledLeft h A) (incidenceCRTLeft h e) 0 b *
    ZMod.stdAddChar (b * incidenceCRTScaledLeft h x)
  let g (c : ZMod n) := R (incidenceCRTScaledRight h A) (incidenceCRTRight h e) 0 c *
    ZMod.stdAddChar (c * incidenceCRTScaledRight h x)
  have ht : ∑ b : ZMod (m*n), R A e 0 b * ZMod.stdAddChar (b*x) =
      ∑ z : ZMod m × ZMod n, f z.1 * g z.2 := by
    refine Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv _ _ ?_
    intro b
    change _ = f (incidenceCRTLeft h b) * g (incidenceCRTRight h b)
    have hc := PrimeGap186.stdAddChar_coprime_crt m n h (b*x)
    change ZMod.stdAddChar (b*x) =
      ZMod.stdAddChar ((n:ZMod m)⁻¹ * incidenceCRTLeft h (b*x)) *
      ZMod.stdAddChar ((m:ZMod n)⁻¹ * incidenceCRTRight h (b*x)) at hc
    rw [map_mul (incidenceCRTLeft h),map_mul (incidenceCRTRight h), mul_left_comm (n:ZMod m)⁻¹,mul_left_comm (m:ZMod n)⁻¹] at hc
    rw [incidence_eq, incidenceMatrixMod_crt h, hc]
    simp only [f,g,incidence_eq,map_zero,incidenceCRTScaledLeft,incidenceCRTScaledRight]
    ring
  rw [Fintype.sum_prod_type] at ht
  simp only [← Finset.mul_sum,← Finset.sum_mul] at ht
  have hs : (Real.sqrt ((m*n:ℕ):ℝ) : ℂ) =
      (Real.sqrt m:ℂ)*(Real.sqrt n:ℂ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity),Complex.ofReal_mul]
  unfold J
  rw [ht,hs,div_mul_div_comm]

end Split

def reduced (p : ℕ) {q : ℕ} (z : ZMod q) : ZMod p := (z.val : ZMod p)
def scaled (p : ℕ) {q : ℕ} (z : ZMod q) : ZMod p :=
  ((q/p:ℕ):ZMod p)⁻¹ * reduced p z

theorem reduced_left {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (z : ZMod (m*n)) : reduced m z = incidenceCRTLeft h z := by
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective z
  rw [map_natCast]
  have hc := map_natCast (ZMod.castHom (dvd_mul_right m n) (ZMod m)) b
  rw [ZMod.castHom_apply,ZMod.cast_eq_val] at hc
  exact hc

theorem scaled_left {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (z : ZMod (m*n)) : scaled m z = incidenceCRTScaledLeft h z := by
  rw [scaled,Nat.mul_div_cancel_left _ (NeZero.pos _),reduced_left h]
  rfl

theorem reduced_nested {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]
    (h : m.Coprime n) (hp : p ∣ n) (z : ZMod (m*n)) :
    reduced p (incidenceCRTRight h z) = reduced p z := by
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective z
  rw [map_natCast]
  have h₁ := map_natCast (ZMod.castHom hp (ZMod p)) b
  have h₂ := map_natCast (ZMod.castHom (dvd_mul_of_dvd_right hp m) (ZMod p)) b
  rw [ZMod.castHom_apply,ZMod.cast_eq_val] at h₁ h₂
  exact h₁.trans h₂.symm

theorem scaled_nested {m n p : ℕ} [NeZero m] [NeZero n] [Fact p.Prime]
    (h : m.Coprime n) (hp : p ∣ n) (z : ZMod (m*n)) :
    scaled p (incidenceCRTScaledRight h z) = scaled p z := by
  let f := ZMod.castHom hp (ZMod p)
  have hr (u : ZMod n) : reduced p u = f u := by
    rw [show f = ZMod.castHom hp (ZMod p) by rfl,ZMod.castHom_apply,ZMod.cast_eq_val]
    rfl
  have hd : f (incidenceCRTRight h z) = reduced p z := by
    rw [← hr,reduced_nested h hp]
  have hu : IsUnit (m:ZMod n) := (ZMod.isUnit_iff_coprime _ _).mpr h
  rw [scaled,scaled,hr,incidenceCRTScaledRight,map_mul,PrimeGap186.phaseCRT_map_inv f hu,
      hd,map_natCast,Nat.mul_div_assoc _ hp,Nat.cast_mul,mul_inv_rev,mul_assoc]

def prime_factor (p : ℕ) (A e x : ZMod p) : ℂ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    PrimeGap37.SwitchLocal.kl (A*x/e^2)
  else 0

def physical {q : ℕ} (A e x : ZMod q) :=
  ∏ p ∈ q.primeFactors, prime_factor p (scaled p A) (reduced p e) (scaled p x)

/-- Complete squarefree factorization. No prime is required to be coprime to x. -/
theorem physical_eq {q : ℕ} [NeZero q] (hq : Squarefree q) (A e x : ZMod q)
    (hA : IsUnit A) (he : IsUnit e) : J A e x = physical A e x := by
  have main : ∀ q : ℕ, ∀ [NeZero q], Squarefree q →
      ∀ A e x : ZMod q, IsUnit A → IsUnit e → J A e x = physical A e x := by
    refine induction_on_primes ?_ ?_ ?_
    · intro _
      exact False.elim (NeZero.ne 0 rfl)
    · intro _ _ B E X _ _
      have h0 : IsUnit (0:ZMod 1) := by
        rw [Subsingleton.elim (0:ZMod 1) 1]
        exact isUnit_one
      have hr (b : ZMod 1) : R B E 0 b * ZMod.stdAddChar (b*X)=1 := by
        unfold R
        simp only [Subsingleton.elim (E*0+E^2*b) 0,h0,ite_true,
          Subsingleton.elim (B*(0:ZMod 1)⁻¹) 0,Subsingleton.elim (b*X) 0,
          AddChar.map_zero_eq_one,mul_one]
      simp only [J,hr,sum_const,card_univ,ZMod.card,one_smul, Nat.cast_one,
        Real.sqrt_one,Complex.ofReal_one,div_one,physical,Nat.primeFactors_one,prod_empty]
    · intro p n hp ih _ hpn B E X hB hE
      have hn := hpn.of_mul_right
      let : NeZero n := ⟨hn.ne_zero⟩
      let : Fact p.Prime := ⟨hp⟩
      have hcop := Nat.coprime_of_squarefree_mul hpn
      have hL := incidenceCRTScaledLeft_isUnit hcop B hB
      have hR := incidenceCRTScaledRight_isUnit hcop B hB
      have eL := hE.map (incidenceCRTLeft hcop)
      have eR := hE.map (incidenceCRTRight hcop)
      rw [completed_split hcop,prime_J _ _ _ (isUnit_iff_ne_zero.mp hL) (isUnit_iff_ne_zero.mp eL),
          ih hn _ _ _ hR eR]
      unfold physical
      rw [hcop.primeFactors_mul,prod_union hcop.disjoint_primeFactors,
        hp.primeFactors,prod_singleton,scaled_left hcop,scaled_left hcop,reduced_left hcop]
      refine congrArg₂ (· * ·) ?_ ?_
      · simp only [prime_factor,dite_eq_left hp]
      · refine prod_congr rfl fun r hr => ?_
        let : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
        have hd := Nat.dvd_of_mem_primeFactors hr
        rw [scaled_nested hcop hd,scaled_nested hcop hd,reduced_nested hcop hd]
  exact main q hq A e x hA he

/-- A finite subset of the actual 182 rectangle. Its constant is uniform in M and A. -/
theorem finite_window (hK : AllIncidenceRankFourBounds) (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, ∀ [NeZero M], Squarefree M →
      ∀ A : ZMod M, IsUnit A → ∀ D E : ℝ, 0<D → 0<E →
      ∀ S : Finset (ℤ × ℤ), (∀ z ∈ S, |(z.1:ℝ)| ≤ D ∧ |(z.2:ℝ)| ≤ E) →
      ∀ v : ZMod M → ℂ,
        (∑ z ∈ S, ‖∑ b : ZMod M, R A z.1 z.2 b * v b‖^2) ≤
          C * incidenceWindowScale η M D E * ∑ b, ‖v b‖^2 := by
  obtain ⟨C,hC,h⟩ := incidenceShearedBox_bound hK η hη
  refine ⟨C,hC,?_⟩
  intro M _ hM A hA D E hD hE S hs v
  let w : ℤ × ℤ → ℝ := fun z => if z∈S then 1 else 0
  have hj := h M hM A hA D E 0 0 0 1 hD hE zero_le_one w
    (fun z => by dsimp [w];split <;> norm_num) (fun z => by dsimp [w];split <;> norm_num)
    (fun z hz => by
      have hmem : z∈S := by by_contra hh;exact hz (ite_eq_right hh)
      simpa using hs z hmem) v
  rw [tsum_eq_sum (s:=S) (fun z hz => by simp [w,hz]),mul_one] at hj
  have eq : ∀ z ∈ S, w z * ‖(incidenceMatrixMod A *ᵥ v) (incidenceIntegerResidue M z)‖^2 =
      ‖∑ b : ZMod M, R A z.1 z.2 b * v b‖^2 := by
    intro z hz
    simp only [w,ite_eq_left hz,one_mul,Matrix.mulVec,dotProduct,incidence_eq,incidenceIntegerResidue]
  rw [sum_congr rfl eq] at hj
  exact hj

#print axioms incidence_eq
#print axioms completed_split
#print axioms reduced_left
#print axioms scaled_left
#print axioms reduced_nested
#print axioms scaled_nested
#print axioms physical_eq
#print axioms finite_window
#print axioms PrimeGap182Audit.incidenceShearedBox_bound
end PrimeGap37.PeriodFront.Window


