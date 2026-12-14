import Target168PeriodFrontProduct

/-! target168_periodfront_window.md §14. The genuine complete sum at a
prescribed class modulo C, with a single additive frequency modulo C L. -/
noncomputable section
open Finset PrimeGap182Audit
namespace PrimeGap37.PeriodFront.Window

abbrev PrimeData := ∀ p, ZMod p → ℂ

def mask (L : ℕ) (f : PrimeData) {q : ℕ} (x : ZMod q) :=
  ∏ p ∈ L.primeFactors, f p (reduced p x)

def transform (f : PrimeData) {L : ℕ} [NeZero L] (k : ZMod L) :=
  ∑ x : ZMod L, mask L f x * ZMod.stdAddChar (x*k)

def prime_transform (p : ℕ) (f : PrimeData) (k : ZMod p) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    ∑ x : ZMod p, f p x * ZMod.stdAddChar (x*k)
  else 0

theorem add_split {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (x k : ZMod (m*n)) :
    ZMod.stdAddChar (x*k) =
    ZMod.stdAddChar (incidenceCRTLeft h x * incidenceCRTScaledLeft h k) *
    ZMod.stdAddChar (incidenceCRTRight h x * incidenceCRTScaledRight h k) := by
  have hc := PrimeGap186.stdAddChar_coprime_crt m n h (x*k)
  change ZMod.stdAddChar (x*k) =
      ZMod.stdAddChar ((n:ZMod m)⁻¹ * incidenceCRTLeft h (x*k)) *
      ZMod.stdAddChar ((m:ZMod n)⁻¹ * incidenceCRTRight h (x*k)) at hc
  rw [map_mul (incidenceCRTLeft h),map_mul (incidenceCRTRight h),
    mul_left_comm (n:ZMod m)⁻¹,mul_left_comm (m:ZMod n)⁻¹] at hc
  exact hc

theorem mask_right {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (x : ZMod (m*n)) (f : PrimeData) : mask n f x = mask n f (incidenceCRTRight h x) := by
  refine prod_congr rfl fun p hp => ?_
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [reduced_nested h (Nat.dvd_of_mem_primeFactors hp)]

theorem split_prime {p n : ℕ} [Fact p.Prime] [NeZero n] (h : p.Coprime n)
    (f : PrimeData) (k : ZMod (p*n)) :
    transform f k = prime_transform p f (scaled p k) *
      transform f (incidenceCRTScaledRight h k) := by
  have hp := (Fact.out : p.Prime)
  let F (x : ZMod p) := f p x * ZMod.stdAddChar (x * incidenceCRTScaledLeft h k)
  let G (y : ZMod n) := mask n f y * ZMod.stdAddChar (y * incidenceCRTScaledRight h k)
  calc
    _ = ∑ w : ZMod p × ZMod n, F w.1 * G w.2 := by
      refine Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv _ _ ?_
      intro x
      have hm : mask (p*n) f x = f p (incidenceCRTLeft h x)*mask n f (incidenceCRTRight h x) := by
        rw [← mask_right h,mask,mask,h.primeFactors_mul,prod_union h.disjoint_primeFactors,
          hp.primeFactors,prod_singleton,reduced_left h]
      change _ = F (incidenceCRTLeft h x)*G (incidenceCRTRight h x)
      rw [hm,add_split h]
      unfold F G
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type,prime_transform,dite_eq_left hp,scaled_left h]
      simp only [← mul_sum,← sum_mul]
      rfl

theorem transform_crt (f : PrimeData) {L : ℕ} [NeZero L] (hL : Squarefree L) (k : ZMod L) :
    transform f k = ∏ p ∈ L.primeFactors, prime_transform p f (scaled p k) := by
  have main : ∀ L : ℕ, ∀ [NeZero L], Squarefree L → ∀ k : ZMod L,
      transform f k = ∏ p ∈ L.primeFactors, prime_transform p f (scaled p k) := by
    refine induction_on_primes ?_ ?_ ?_
    · intro _
      exact False.elim (NeZero.ne 0 rfl)
    · intro _ _ k
      have hz (x : ZMod 1) : x*k=0 := Subsingleton.elim _ _
      simp only [transform,mask,Nat.primeFactors_one,prod_empty,hz,
        AddChar.map_zero_eq_one,mul_one,sum_const,card_univ,ZMod.card,one_smul]
    intro p n hp ih _ hpn k
    let : NeZero n := ⟨hpn.of_mul_right.ne_zero⟩
    let : Fact p.Prime := ⟨hp⟩
    have hc := Nat.coprime_of_squarefree_mul hpn
    rw [split_prime hc,ih hpn.of_mul_right,hc.primeFactors_mul,
      prod_union hc.disjoint_primeFactors,hp.primeFactors,prod_singleton]
    refine congrArg (prime_transform p f (scaled p k) * ·) ?_
    refine prod_congr rfl fun q hq => ?_
    let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    rw [scaled_nested hc (Nat.dvd_of_mem_primeFactors hq)]
  exact main L hL k

def class_dft {C : ℕ} [NeZero C] (L : ℕ) [NeZero L] (n₀ : ZMod C)
    (f : PrimeData) (k : ℤ) :=
  ∑ x : ZMod (C*L), if reduced C x=n₀ then
    mask L f x * ZMod.stdAddChar (x*(k:ZMod (C*L))) else 0

theorem class_split {C L : ℕ} [NeZero C] [NeZero L] (h : C.Coprime L)
    (n₀ : ZMod C) (f : PrimeData) (k : ℤ) :
    class_dft L n₀ f k =
    ZMod.stdAddChar (n₀ * ((L:ZMod C)⁻¹ * (k:ZMod C))) *
      transform f (incidenceCRTScaledRight h (k:ZMod (C*L))) := by
  let F (x : ZMod C) := ZMod.stdAddChar (x * ((L:ZMod C)⁻¹ * (k:ZMod C)))
  let G (y : ZMod L) :=
    mask L f y * ZMod.stdAddChar (y * incidenceCRTScaledRight h (k:ZMod (C*L)))
  calc
    _ = ∑ w : ZMod C × ZMod L, if w.1=n₀ then F w.1 * G w.2 else 0 := by
      refine Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv _ _ ?_
      intro x
      change _ = if incidenceCRTLeft h x=n₀ then
        F (incidenceCRTLeft h x) * G (incidenceCRTRight h x) else 0
      rw [reduced_left h,mask_right h,add_split h]
      unfold F G incidenceCRTScaledLeft
      rw [map_intCast]
      split <;> ring
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_comm]
      simp only [sum_ite_eq',mem_univ,ite_true,← mul_sum]
      rfl

theorem class_crt {C L : ℕ} [NeZero C] [NeZero L] (h : C.Coprime L)
    (hL : Squarefree L) (n₀ : ZMod C) (f : PrimeData) (k : ℤ) :
    class_dft L n₀ f k =
    ZMod.stdAddChar (n₀ * ((L:ZMod C)⁻¹ * (k:ZMod C))) *
    ∏ p ∈ L.primeFactors, prime_transform p f (scaled p (k:ZMod (C*L))) := by
  rw [class_split h,transform_crt f hL]
  refine congrArg (ZMod.stdAddChar (n₀ * ((L:ZMod C)⁻¹ * (k:ZMod C))) * ·) ?_
  refine prod_congr rfl fun p hp => ?_
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [scaled_nested h (Nat.dvd_of_mem_primeFactors hp)]

#print axioms add_split
#print axioms mask_right
#print axioms split_prime
#print axioms transform_crt
#print axioms class_split
#print axioms class_crt
end PrimeGap37.PeriodFront.Window

