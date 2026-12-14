import Target168SwitchShared

/-!
Per-complementary-integer inequality of target168_switch_divisor.md §§2,5.
The extension is fixed on the full integer square *before* the Fourier
twist. The compactly supported weight will restrict back to positive d.
-/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace PrimeGap37.SwitchLocal

def switched (M : ℕ) (η : ∀ p, ZMod p) (z n m : ℤ) : ℂ :=
  let a := z.natAbs
  let e := M.gcd a
  let N := M/e
  let A := crtEntry N.primeFactors (fun p => η p * (z:ZMod p)^2) (m:=N)
  packet (shared a e η) A (addr a e N n) (addr a e N m)

theorem factors_pos {M a : ℕ} (hM : Squarefree M) (ha : 0 < a) :
    0 < M.gcd a ∧ 0 < M/M.gcd a ∧ M.gcd a * (M/M.gcd a) = M := by
  have hE : 0 < M.gcd a := Nat.gcd_pos_of_pos_right M ha
  have hdiv := Nat.gcd_dvd_left M a
  exact ⟨hE, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM.ne_zero) hdiv) hE,
    Nat.mul_div_cancel' hdiv⟩

theorem switched_agrees {M : ℕ} (η : ∀ p, ZMod p) (hM : Squarefree M)
    {z n m : ℤ} {d : ℕ} (hz : z ≠ 0) (hd : n-m=z*d) :
    switched M η z n m = unitProduct M.primeFactors η n m d := by
  have ha := Int.natAbs_pos.mpr hz
  obtain ⟨he,hn,_⟩ := factors_pos hM ha
  have : NeZero z.natAbs := ⟨ha.ne'⟩
  have : NeZero (M.gcd z.natAbs) := ⟨he.ne'⟩
  have : NeZero (M/M.gcd z.natAbs) := ⟨hn.ne'⟩
  exact (actual_packet η hM hz hd).symm

theorem switched_outside {M : ℕ} (η : ∀ p, ZMod p)
    {z n m : ℤ} (hz : ¬ z ∣ n-m) : switched M η z n m = 0 := by
  have he : (n:ZMod z.natAbs) ≠ (m:ZMod z.natAbs) := by
    intro h
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
    apply hz
    simpa only [Int.natCast_natAbs,abs_dvd] using h1
  exact ite_eq_right he

private theorem join_factors {E N M : ℕ} (he : 0 < E) (hn : 0 < N)
    (h : E*N = M) (B C ε : ℝ) :
    (E * (C * (E:ℝ)^ε)) * (B * (N:ℝ)^((1:ℝ)/2+ε)) =
      B*C * (M:ℝ)^ε * Real.sqrt ((M:ℝ)*E) := by
  have he' : (0:ℝ) < E := by exact_mod_cast he
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  rw [← h,Nat.cast_mul,Real.mul_rpow he'.le hn'.le,
    Real.rpow_add hn',← Real.sqrt_eq_rpow]
  rw [show (E:ℝ)*N*E=(E:ℝ)^2*N by ring,Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he'.le]
  ring

/-- The sole analytic inputs in this per-z estimate are the rank-two Weil
bound and the column control at each fixed dyadic iterate. -/
theorem off_diagonal {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ (p : ℕ) [Fact p.Prime] (u : ZMod p), ‖kl u‖ ≤ 2)
    (hcol : ∀ j : ℕ, ColumnEstimate (2^j)) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {M : ℕ}, Squarefree M → ∀ (η : ∀ p, ZMod p),
      (∀ p ∈ M.primeFactors, η p ≠ 0) →
      ∀ {z : ℤ}, z ≠ 0 → ∀ {S : Finset ℤ} {X : ℕ},
      (∀ n ∈ S, -(X:ℤ) ≤ n ∧ n ≤ X) → ∀ f : ℤ → ℂ,
      ‖∑ n ∈ S, conj (f n) * ∑ m ∈ S, switched M η z n m * f m‖ ≤
       L * (M:ℝ)^ε * Real.sqrt ((M:ℝ)*M.gcd z.natAbs) *
       ((1+2*(X:ℝ)/↑(z.natAbs*M)) * ∑ n ∈ S, ‖f n‖^2) := by
  obtain ⟨B,hB,hu⟩ := uniform_squarefree hε hcol
  obtain ⟨C,hC,hc⟩ := absorb_constants 4 (by norm_num) hε
  refine ⟨B*C,one_le_mul_of_one_le_of_one_le hB hC,?_⟩
  intro M hM η hη z hz S X hS f
  let a := z.natAbs
  let E := M.gcd a
  let N := M/E
  have ha : 0 < a := Int.natAbs_pos.mpr hz
  obtain ⟨he,hn,h⟩ := factors_pos hM ha
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero E := ⟨he.ne'⟩
  have : NeZero N := ⟨hn.ne'⟩
  have hs : Squarefree E := hM.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have ht : Squarefree N := hM.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have hD := hc E.primeFactors (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
  rw [prod_const, Nat.prod_primeFactors_of_squarefree hs] at hD
  have hA := hu N ht (fun p => η p * (z:ZMod p)^2) (kernel_parameter_units η hM hz hη)
  have ht' := lift_packet (a:=a) (e:=E) (N:=N)
    (fun r i j => (shared_le η hw r i j).trans hD) hA (addr_coprime hM hz) hS f
  rw [join_factors he hn h B C ε, Nat.mul_assoc,h] at ht'
  have hB' : 0 < B := by linarith
  have hC' : 0 < C := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ht'

#print axioms factors_pos
#print axioms switched_agrees
#print axioms switched_outside
#print axioms off_diagonal
end PrimeGap37.SwitchLocal
