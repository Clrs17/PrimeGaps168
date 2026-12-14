import Mathlib

 

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtSixthMean

 

 
def physMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![-2, 1; 1, -2]

 
def smithU : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, -2]

 
def smithV : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 1]

theorem physMatrix_det : physMatrix.det = 3 := by
  simp [physMatrix, Matrix.det_fin_two]

theorem smithU_det : smithU.det = 1 := by
  simp [smithU, Matrix.det_fin_two]

theorem smithV_det : smithV.det = 1 := by
  simp [smithV, Matrix.det_fin_two]

 
theorem physMatrix_smith : smithU * physMatrix * smithV = !![1, 0; 0, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [physMatrix, smithU, smithV, Matrix.mul_apply, Fin.sum_univ_two]

 

 
def physMap (r : ℕ) (x : (ZMod r)ˣ × (ZMod r)ˣ) : (ZMod r)ˣ × (ZMod r)ˣ :=
  (x.2 / x.1 ^ 2, x.1 / x.2 ^ 2)

 
def cubeRoots (r : ℕ) [NeZero r] : Finset (ZMod r)ˣ :=
  univ.filter (fun u => u ^ 3 = 1)

 
theorem physMap_scale (r : ℕ) (x : (ZMod r)ˣ × (ZMod r)ˣ)
    {u : (ZMod r)ˣ} (hu : u ^ 3 = 1) :
    physMap r (u * x.1, u ^ 2 * x.2) = physMap r x := by
  have hu4 : u ^ 4 = u := by
    calc u ^ 4 = u ^ 3 * u := pow_succ u 3
      _ = u := by rw [hu, one_mul]
  have h22 : (u ^ 2) ^ 2 = u ^ 4 := by rw [← pow_mul]
  apply Prod.ext
  · simp only [physMap, mul_pow, div_eq_mul_inv, mul_inv]
    have t : u ^ 2 * x.2 * ((u ^ 2)⁻¹ * (x.1 ^ 2)⁻¹) =
        (u ^ 2 * (u ^ 2)⁻¹) * (x.2 * (x.1 ^ 2)⁻¹) := by ac_rfl
    rw [t, mul_inv_cancel, one_mul]
  · simp only [physMap, mul_pow, div_eq_mul_inv, mul_inv]
    have t : (u ^ 2) ^ 2 = u := by rw [h22, hu4]
    rw [t]
    have s : (u * x.1) * (u⁻¹ * (x.2 ^ 2)⁻¹) =
        (u * u⁻¹) * (x.1 * (x.2 ^ 2)⁻¹) := by ac_rfl
    rw [s, mul_inv_cancel, one_mul]

 
theorem physMap_fiber_mem (r : ℕ) [NeZero r] (x x₀ : (ZMod r)ˣ × (ZMod r)ˣ)
    (h : physMap r x = physMap r x₀) :
    ∃ u ∈ cubeRoots r, x = (u * x₀.1, u ^ 2 * x₀.2) := by
  have h1 : x.2 / x.1 ^ 2 = x₀.2 / x₀.1 ^ 2 := congrArg Prod.fst h
  have h2 : x.1 / x.2 ^ 2 = x₀.1 / x₀.2 ^ 2 := congrArg Prod.snd h
  let u : (ZMod r)ˣ := x.1 / x₀.1
  have hx1 : x.1 = u * x₀.1 := (div_mul_cancel x.1 x₀.1).symm
  have hx2 : x.2 = u ^ 2 * x₀.2 := by
    have t : x.2 = (x₀.2 / x₀.1 ^ 2) * x.1 ^ 2 := by
      rw [← h1, div_mul_cancel]
    rw [t, hx1]
    simp only [mul_pow, div_eq_mul_inv]
    have s : x₀.2 * (x₀.1 ^ 2)⁻¹ * (u ^ 2 * x₀.1 ^ 2) =
        u ^ 2 * (x₀.2 * ((x₀.1 ^ 2)⁻¹ * x₀.1 ^ 2)) := by ac_rfl
    rw [s, inv_mul_cancel, mul_one]
  have hu3 : u ^ 3 = 1 := by
    have t : x.1 = u ^ 4 * x₀.1 := by
      have s : x.1 = (x₀.1 / x₀.2 ^ 2) * x.2 ^ 2 := by
        rw [← h2, div_mul_cancel]
      rw [s, hx2]
      simp only [mul_pow, div_eq_mul_inv]
      have q : (u ^ 2) ^ 2 = u ^ 4 := by rw [← pow_mul]
      rw [q]
      have s2 : x₀.1 * (x₀.2 ^ 2)⁻¹ * (u ^ 4 * x₀.2 ^ 2) =
          u ^ 4 * (x₀.1 * ((x₀.2 ^ 2)⁻¹ * x₀.2 ^ 2)) := by ac_rfl
      rw [s2, inv_mul_cancel, mul_one]
    rw [hx1] at t
    have t' : u = u ^ 4 := mul_right_cancel t
    rw [pow_succ] at t'
    have t'' : 1 * u = u ^ 3 * u := by rw [one_mul]; exact t'
    exact (mul_right_cancel t'').symm
  refine ⟨u, ?_, ?_⟩
  · simp only [cubeRoots, mem_filter, mem_univ, true_and]
    exact hu3
  · apply Prod.ext
    · exact hx1
    · exact hx2

 

 
def cubeRootsZ (r : ℕ) [NeZero r] : Finset (ZMod r) :=
  univ.filter (fun x => x ^ 3 = 1)

 
theorem card_cubeRootsZ_prime_le (p : ℕ) [Fact p.Prime] : (cubeRootsZ p).card ≤ 3 := by
  have hp0 : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)) ≠ 0 := by
    intro h
    have h1 : Polynomial.eval 0 (Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)) = 0 := by
      rw [h]; simp
    simp at h1
  have hdeg : (Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)).natDegree = 3 := by
    rw [← Polynomial.C_1]
    exact Polynomial.natDegree_X_pow_sub_C
  calc (cubeRootsZ p).card
      ≤ ((Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)).roots.toFinset).card := by
        refine Finset.card_le_card fun x hx => ?_
        simp only [cubeRootsZ, mem_filter, mem_univ, true_and] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, hx, sub_self]
    _ ≤ (Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Polynomial.X ^ 3 - 1 : Polynomial (ZMod p)).natDegree := Polynomial.card_roots' _
    _ = 3 := hdeg

 
theorem card_cubeRootsZ_congr (r s : ℕ) [NeZero r] [NeZero s] (h : r = s) :
    (cubeRootsZ r).card = (cubeRootsZ s).card := by
  subst h
  rfl

 
theorem card_cubeRootsZ_mul {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (h : m.Coprime n) :
    (cubeRootsZ (m * n)).card = (cubeRootsZ m).card * (cubeRootsZ n).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun x _ => (ZMod.chineseRemainder h).symm x) ?_ ?_ ?_
  · intro x hx
    simp only [cubeRootsZ, mem_product, mem_filter, mem_univ, true_and] at hx ⊢
    have hx3 : x ^ 3 = 1 := by
      ext <;> simp [hx.1, hx.2]
    rw [← map_pow, hx3, map_one]
  · intro x _ y _ hxy
    exact (ZMod.chineseRemainder h).symm.injective hxy
  · intro y hy
    simp only [cubeRootsZ, mem_filter, mem_univ, true_and] at hy
    refine ⟨(ZMod.chineseRemainder h) y, ?_, (ZMod.chineseRemainder h).symm_apply_apply y⟩
    simp only [cubeRootsZ, mem_product, mem_filter, mem_univ, true_and]
    have hy' : (ZMod.chineseRemainder h) y ^ 3 = 1 := by
      rw [← map_pow, hy, map_one]
    have h1 : ((ZMod.chineseRemainder h) y).1 ^ 3 = 1 := by
      have t := congrArg Prod.fst hy'
      simpa using t
    have h2 : ((ZMod.chineseRemainder h) y).2 ^ 3 = 1 := by
      have t := congrArg Prod.snd hy'
      simpa using t
    exact ⟨h1, h2⟩

 
theorem card_cubeRootsZ_le_of_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ (n : ℕ) [NeZero n], ∏ p ∈ S, p = n → (cubeRootsZ n).card ≤ 3 ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    intro n _ hn
    have h1 : (cubeRootsZ n).card = (cubeRootsZ 1).card :=
      card_cubeRootsZ_congr n 1 hn.symm
    rw [h1, Finset.card_empty, pow_zero]
    refine le_trans (Finset.card_le_one.mpr ?_) le_rfl
    intro a _ b _
    exact Subsingleton.elim a b
  | @insert a T ha ih =>
    intro n _ hn
    have haP : a.Prime := hS a (mem_insert_self a T)
    have hT : ∀ p ∈ T, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ T, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      rw [Nat.Prime.coprime_iff_not_dvd haP]
      intro hdvd
      have hpq : p = a := ((hT p hp).dvd_iff_eq haP.ne_one).mp hdvd
      exact ha (hpq ▸ hp)
    have hnT : ∏ p ∈ T, p ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact (hT p hp).ne_zero
    have : NeZero a := ⟨haP.ne_zero⟩
    have : NeZero (∏ p ∈ T, p) := ⟨hnT⟩
    have : NeZero (a * ∏ p ∈ T, p) := ⟨mul_ne_zero haP.ne_zero hnT⟩
    have hins : ∏ p ∈ insert a T, p = a * ∏ p ∈ T, p := Finset.prod_insert ha
    have hn' : a * ∏ p ∈ T, p = n := hins.symm.trans hn
    have hcard : (cubeRootsZ n).card =
        (cubeRootsZ a).card * (cubeRootsZ (∏ p ∈ T, p)).card := by
      rw [card_cubeRootsZ_congr n (a * ∏ p ∈ T, p) hn'.symm]
      exact card_cubeRootsZ_mul hcop
    rw [hcard, Finset.card_insert_of_notMem ha, pow_succ]
    have h3 : (cubeRootsZ a).card ≤ 3 := by
      have : Fact a.Prime := ⟨haP⟩
      exact card_cubeRootsZ_prime_le a
    have ihT : (cubeRootsZ (∏ p ∈ T, p)).card ≤ 3 ^ T.card := ih hT (∏ p ∈ T, p) rfl
    calc (cubeRootsZ a).card * (cubeRootsZ (∏ p ∈ T, p)).card
        ≤ 3 * 3 ^ T.card := Nat.mul_le_mul h3 ihT
      _ = 3 ^ T.card * 3 := mul_comm _ _

 
theorem card_cubeRootsZ_le (r : ℕ) [NeZero r] (hr : Squarefree r) :
    (cubeRootsZ r).card ≤ 3 ^ r.primeFactors.card :=
  card_cubeRootsZ_le_of_prod r.primeFactors
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1) r (Nat.prod_primeFactors_of_squarefree hr)

 
theorem card_cubeRoots_le (r : ℕ) [NeZero r] (hr : Squarefree r) :
    (cubeRoots r).card ≤ 3 ^ r.primeFactors.card := by
  refine le_trans ?_ (card_cubeRootsZ_le r hr)
  refine Finset.card_le_card_of_injOn (fun u : (ZMod r)ˣ => (u : ZMod r)) ?_ ?_
  · intro u hu
    simp only [cubeRoots, cubeRootsZ, Finset.mem_coe, mem_filter, mem_univ, true_and] at hu ⊢
    rw [← Units.val_pow_eq_pow_val, hu]
    rfl
  · intro u _ v _ h
    exact Units.ext h

 

 
theorem physMap_fiber_card_le (r : ℕ) [NeZero r] (hr : Squarefree r)
    (d : (ZMod r)ˣ × (ZMod r)ˣ) :
    (univ.filter (fun x => physMap r x = d)).card ≤ 3 ^ r.primeFactors.card := by
  by_cases hne : (univ.filter (fun x => physMap r x = d)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub : univ.filter (fun x => physMap r x = d) ⊆
        (cubeRoots r).image (fun u => (u * x₀.1, u ^ 2 * x₀.2)) := by
      intro x hx
      have hxd : physMap r x = d := (mem_filter.mp hx).2
      have hx₀d : physMap r x₀ = d := (mem_filter.mp hx₀).2
      obtain ⟨u, hu, hxe⟩ := physMap_fiber_mem r x x₀ (hxd.trans hx₀d.symm)
      exact mem_image.mpr ⟨u, hu, hxe.symm⟩
    calc (univ.filter (fun x => physMap r x = d)).card
        ≤ ((cubeRoots r).image (fun u => (u * x₀.1, u ^ 2 * x₀.2))).card :=
          Finset.card_le_card hsub
      _ ≤ (cubeRoots r).card := Finset.card_image_le
      _ ≤ 3 ^ r.primeFactors.card := card_cubeRoots_le r hr
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty]
    exact Nat.zero_le _

 
theorem physMap_sum_le (r : ℕ) [NeZero r] (hr : Squarefree r)
    (f : (ZMod r)ˣ × (ZMod r)ˣ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ x, f (physMap r x)) ≤ (3 : ℝ) ^ r.primeFactors.card * ∑ d, f d := by
  calc (∑ x, f (physMap r x))
      = ∑ x, ∑ d, (if physMap r x = d then f d else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp
    _ = ∑ d, ∑ x, (if physMap r x = d then f d else 0) := Finset.sum_comm
    _ = ∑ d, ((univ.filter (fun x => physMap r x = d)).card : ℝ) * f d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ d, (3 : ℝ) ^ r.primeFactors.card * f d := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hc : ((univ.filter (fun x => physMap r x = d)).card : ℝ) ≤
              (3 : ℝ) ^ r.primeFactors.card := by
            exact_mod_cast physMap_fiber_card_le r hr d
          have hsub : 0 ≤ ((3 : ℝ) ^ r.primeFactors.card -
              ((univ.filter (fun x => physMap r x = d)).card : ℝ)) * f d :=
            mul_nonneg (sub_nonneg.mpr hc) (hf d)
          have hring : (3 : ℝ) ^ r.primeFactors.card * f d -
              ((univ.filter (fun x => physMap r x = d)).card : ℝ) * f d =
              ((3 : ℝ) ^ r.primeFactors.card -
                ((univ.filter (fun x => physMap r x = d)).card : ℝ)) * f d := by ring
          linarith
    _ = (3 : ℝ) ^ r.primeFactors.card * ∑ d, f d := by rw [← Finset.mul_sum]

 
theorem physMap_mean_le (r : ℕ) [NeZero r] (hr : Squarefree r)
    (f : (ZMod r)ˣ × (ZMod r)ˣ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ x, f (physMap r x)) / (Nat.totient r : ℝ) ^ 2 ≤
      (3 : ℝ) ^ r.primeFactors.card * ((∑ d, f d) / (Nat.totient r : ℝ) ^ 2) := by
  have hpos : (0 : ℝ) < (Nat.totient r : ℝ) ^ 2 := by
    have h1 : (0 : ℝ) < (Nat.totient r : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
    positivity
  have h := physMap_sum_le r hr f hf
  calc (∑ x, f (physMap r x)) / (Nat.totient r : ℝ) ^ 2
      ≤ ((3 : ℝ) ^ r.primeFactors.card * ∑ d, f d) / (Nat.totient r : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h hpos.le
    _ = (3 : ℝ) ^ r.primeFactors.card * ((∑ d, f d) / (Nat.totient r : ℝ) ^ 2) := by
        ring

#print axioms physMatrix_det
#print axioms smithU_det
#print axioms smithV_det
#print axioms physMatrix_smith
#print axioms physMap_scale
#print axioms physMap_fiber_mem
#print axioms card_cubeRootsZ_prime_le
#print axioms card_cubeRootsZ_congr
#print axioms card_cubeRootsZ_mul
#print axioms card_cubeRootsZ_le_of_prod
#print axioms card_cubeRootsZ_le
#print axioms card_cubeRoots_le
#print axioms physMap_fiber_card_le
#print axioms physMap_sum_le
#print axioms physMap_mean_le

end PrimeGap37.ExtSixthMean
end
