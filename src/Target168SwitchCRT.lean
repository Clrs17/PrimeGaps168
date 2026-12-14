import Target168SwitchOperator

/-! target168_switch_operator.md §5.
Unnormalised CRT expansion over the actual squarefree modulus.
-/
noncomputable section
open Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace PrimeGap37.SwitchLocal

def Acts {ι : Type*} [Fintype ι] (A : ι → ι → ℂ) (B : ℝ) : Prop :=
  ∀ v : ι → ℂ, ∑ i, ‖∑ j, A i j * v j‖ ^ 2 ≤ B^2 * ∑ j, ‖v j‖ ^ 2

theorem acts_op {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Acts A ‖A‖ := by
  intro v
  let V : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A V) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq V] at h
  exact h

theorem Acts.tensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → ι → ℂ} {B : κ → κ → ℂ} {a b : ℝ}
    (ha : Acts A a) (hb : Acts B b) :
    Acts (fun x y : ι × κ => A x.1 y.1 * B x.2 y.2) (a*b) := by
  intro v
  let w (k : ι) (j : κ) := ∑ l, B j l * v (k,l)
  simp only [Fintype.sum_prod_type, mul_assoc,← mul_sum]
  change ∑ i, ∑ j, ‖∑ k, A i k * w k j‖ ^ 2 ≤ _
  rw [sum_comm]
  calc
    _ ≤ ∑ j, a^2 * ∑ k, ‖w k j‖^2 := sum_le_sum fun j _ => ha (fun k => w k j)
    _ = a^2 * ∑ k, ∑ j, ‖w k j‖^2 := by rw [← mul_sum,sum_comm]
    _ ≤ a^2 * ∑ k, b^2 * ∑ l, ‖v (k,l)‖^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hb (fun l => v (k,l))) (sq_nonneg a)
    _ = _ := by rw [← mul_sum,mul_pow,mul_assoc]

theorem Acts.reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ι → ι → ℂ} {a : ℝ} (ha : Acts A a) (e : κ ≃ ι) :
    Acts (fun x y => A (e x) (e y)) a := by
  intro v
  have h := ha (v ∘ e.symm)
  rw [← Equiv.sum_comp e,← Equiv.sum_comp e (fun j => ‖(v ∘ e.symm) j‖ ^ 2)] at h
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  simp

theorem Acts.bilinear {ι : Type*} [Fintype ι]
    {A : ι → ι → ℂ} {a : ℝ} (ha : Acts A a) (f g : ι → ℂ) :
    ‖∑ i, conj (f i) * ∑ j, A i j * g j‖ ^ 2 ≤
    (∑ i, ‖f i‖^2) * (a^2 * ∑ j, ‖g j‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,RCLike.norm_conj]
  apply le_trans (sum_mul_sq_le_sq_mul_sq univ _ _)
  exact mul_le_mul_of_nonneg_left (ha g) (by positivity)

def localEntry (p : ℕ) (a x y : ZMod p) : ℂ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    kernel a x y
  else 0

def localNorm (p : ℕ) (a : ZMod p) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    ‖kernel a‖
  else 0

def crtEntry (S : Finset ℕ) (a : ∀ p, ZMod p) {m : ℕ} (x y : ZMod m) : ℂ :=
  ∏ p ∈ S, localEntry p (a p) x.val y.val

theorem crt_projection {p n : ℕ} [NeZero p] [NeZero n] (h : p.Coprime n)
    (x : ZMod (p*n)) :
    (ZMod.chineseRemainder h x).1 = (x.val : ZMod p) ∧
    (ZMod.chineseRemainder h x).2 = (x.val : ZMod n) := by
  obtain ⟨b,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast]
  change (b : ZMod p) = _ ∧ (b : ZMod n) = _
  constructor
  · have hc := map_natCast (ZMod.castHom (dvd_mul_right p n) (ZMod p)) b
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hc
    exact hc.symm
  · have hc := map_natCast (ZMod.castHom (dvd_mul_left n p) (ZMod n)) b
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hc
    exact hc.symm

theorem crt_nested {p n q : ℕ} [NeZero p] [NeZero n] (h : p.Coprime n)
    (hq : q ∣ n) (x : ZMod (p*n)) :
    ((ZMod.chineseRemainder h x).2.val : ZMod q) = (x.val : ZMod q) := by
  rw [(crt_projection h x).2]
  have hc := map_natCast (ZMod.castHom hq (ZMod q)) x.val
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hc
  exact hc

theorem product_acts (a : ∀ p, ZMod p) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {m : ℕ} [NeZero m] (hm : m = ∏ p ∈ S, p) :
    Acts (crtEntry S a (m:=m)) (∏ p ∈ S, localNorm p (a p)) := by
  induction S using Finset.induction_on generalizing m with
  | empty =>
    simp only [prod_empty] at hm
    subst m
    intro v
    simp [crtEntry]
  | @insert p S hp ih =>
    have hP : p.Prime := hS p (mem_insert_self p S)
    have hT : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    let n := ∏ q ∈ S, q
    have hn : 0 < n := prod_pos fun q hq => (hT q hq).pos
    let : NeZero n := ⟨hn.ne'⟩
    let : Fact p.Prime := ⟨hP⟩
    have h : p.Coprime n := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hP (hT q hq)).mpr (fun he => hp (he ▸ hq))
    rw [prod_insert hp] at hm
    change m = p*n at hm
    subst m
    rw [prod_insert hp]
    have hL : Acts (localEntry p (a p)) (localNorm p (a p)) := by
      have He : localEntry p (a p) = kernel (a p) := by
        funext x y
        simp only [localEntry,dite_eq_left hP]
      rw [He,localNorm,dite_eq_left hP]
      exact acts_op (kernel (a p))
    have hR := ih hT (m:=n) rfl
    have hA := (hL.tensor hR).reindex (ZMod.chineseRemainder h).toEquiv
    refine Eq.mp ?_ hA
    congr 1
    funext x y
    change localEntry p (a p) (ZMod.chineseRemainder h x).1
      (ZMod.chineseRemainder h y).1 *
      crtEntry S a (ZMod.chineseRemainder h x).2 (ZMod.chineseRemainder h y).2 =
        crtEntry (insert p S) a x y
    rw [(crt_projection h x).1,(crt_projection h y).1]
    unfold crtEntry
    rw [prod_insert hp]
    congr 1
    refine prod_congr rfl fun q hq => ?_
    have hd : q ∣ n := dvd_prod_of_mem (fun v : ℕ => v) hq
    rw [crt_nested h hd,crt_nested h hd]

theorem squarefree_acts {m : ℕ} [NeZero m] (hm : Squarefree m) (a : ∀ p, ZMod p) :
    Acts (crtEntry m.primeFactors a (m:=m))
      (∏ p ∈ m.primeFactors, localNorm p (a p)) :=
  product_acts a m.primeFactors (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
    (Nat.prod_primeFactors_of_squarefree hm).symm

theorem finite_prod_rpow (S : Finset ℕ) (t : ℝ) :
    (∏ p ∈ S, (p:ℝ)^t) = ((∏ p ∈ S, p : ℕ):ℝ)^t := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, ih, Nat.cast_mul, Real.mul_rpow (by positivity)
      (by positivity)]

/-- Absorb the factor per prime, with a constant independent of the squarefree
modulus and the units of all the local kernels. -/
theorem absorb_constants (C : ℝ) (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (∏ _p ∈ S, C) ≤ L * ((∏ p ∈ S, p : ℕ):ℝ)^ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C^ε⁻¹)
  refine ⟨C^m, one_le_pow₀ hC, ?_⟩
  intro S hS
  have hc : (0:ℝ) < C := by linarith
  calc
    _ ≤ ∏ p ∈ S, ((if p < m then C else 1) * (p:ℝ)^ε) := by
      refine prod_le_prod₀ (fun _ _ => hc.le) fun p hp => ?_
      have hP : (1:ℝ) ≤ p := by exact_mod_cast (hS p hp).pos
      split
      · exact le_mul_of_one_le_right hc.le (Real.one_le_rpow hP hε.le)
      · rename_i h
        rw [one_mul]
        have hs : C^ε⁻¹ ≤ (p:ℝ) := hm.le.trans (by exact_mod_cast le_of_not_gt h)
        exact (Real.rpow_inv_rpow hc.le hε.ne').symm.le.trans
          (Real.rpow_le_rpow (by positivity) hs hε.le)
    _ ≤ _ := by
      rw [prod_mul_distrib,finite_prod_rpow,← prod_filter,prod_const]
      have hs : S.filter (· < m) ⊆ range m := fun q hq => mem_range.mpr (mem_filter.mp hq).2
      have hh := card_le_card hs
      rw [card_range] at hh
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hh) (by positivity)

/-- The remaining trace-theoretic information is a statement about columns
of the specific, normalised Kloosterman kernel at a fixed positive power. -/
def ColumnEstimate (n : ℕ) : Prop :=
  ∃ (K : ℕ) (C D : ℝ), ∀ (p : ℕ) [Fact p.Prime] (A : ZMod p), A ≠ 0 →
    ControlledColumns A n K C D

theorem uniform_squarefree {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ j : ℕ, ColumnEstimate (2^j)) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (m : ℕ) [NeZero m], Squarefree m →
       ∀ a : ∀ p, ZMod p, (∀ p ∈ m.primeFactors, a p ≠ 0) →
         Acts (crtEntry m.primeFactors a (m:=m)) (L * (m:ℝ)^((1:ℝ)/2 + ε)) := by
  have he : 0 < ε/2 := half_pos hε
  obtain ⟨j,hj⟩ := pick_power he
  obtain ⟨K,C,D,hb⟩ := hcol j
  let B := 1 + Real.sqrt (C^2 + K*D^2) + Real.sqrt 2
  have hB : 1 ≤ B := by unfold B; linarith [Real.sqrt_nonneg (C^2 + K*D^2), Real.sqrt_nonneg 2]
  obtain ⟨L,hL,hcost⟩ := absorb_constants B hB he
  refine ⟨L,hL,?_⟩
  intro m hm hsq a ha
  have hS : ∀ p ∈ m.primeFactors, p.Prime := fun _ hp => (Nat.mem_primeFactors.mp hp).1
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hN : ∀ p ∈ m.primeFactors, 0 ≤ localNorm p (a p) := by
    intro p hp
    have : Fact p.Prime := ⟨hS p hp⟩
    rw [localNorm,dite_eq_left (hS p hp)]
    exact norm_nonneg (kernel (a p))
  have ht : (∏ p ∈ m.primeFactors, localNorm p (a p)) ≤ L * (m:ℝ)^((1:ℝ)/2 + ε) := by
    calc
      _ ≤ ∏ p ∈ m.primeFactors, B * (p:ℝ)^((1:ℝ)/2 + ε/2) := by
        refine prod_le_prod₀ hN fun p hp => ?_
        have : Fact p.Prime := ⟨hS p hp⟩
        rw [localNorm,dite_eq_left (hS p hp)]
        exact op_bound hj (hb p (a p) (ha p hp))
      _ ≤ (L * (m:ℝ)^(ε/2)) * (m:ℝ)^((1:ℝ)/2 + ε/2) := by
        rw [prod_mul_distrib,finite_prod_rpow,hprod]
        have hs := hcost m.primeFactors hS
        rw [hprod] at hs
        exact mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by
        have hm0 : (0:ℝ) < m := by exact_mod_cast (NeZero.pos m)
        rw [mul_assoc,←Real.rpow_add hm0]
        ring_nf
  intro v
  exact (squarefree_acts hsq a v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (prod_nonneg hN) ht 2) (by positivity))

#print axioms finite_prod_rpow
#print axioms absorb_constants
#print axioms uniform_squarefree

#print axioms product_acts
#print axioms squarefree_acts
#print axioms acts_op
#print axioms Acts.tensor
#print axioms Acts.reindex
#print axioms Acts.bilinear
#print axioms crt_projection
#print axioms crt_nested
end PrimeGap37.SwitchLocal
