import Target168PreRowsWOne
/-! 80:1668–1670. Independent CRT averaging of all inactive primes. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreShared
open PreW ExtSixthMean
variable {m n : Type*} {p d e : ℕ}
set_option maxHeartbeats 2300000

def factor (a b t : Unit e) (p : ℕ) : ℂ :=
  if h : p ∣ e then localMask (down h a) (down h b) (down h t) else 1

def mask (B : Matrix m n ℂ) (ρ : m → Unit e) (σ : n → Unit e) (t : Unit e) :
    Matrix m n ℂ := fun i k => (∏ p ∈ e.primeFactors, factor (ρ i) (σ k) t p) * B i k

theorem pf_insert (hp : p.Prime) (hd : 0 < d) :
    (p*d).primeFactors = insert p d.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hd.ne',hp.primeFactors,singleton_union]

theorem mask_insert (hp : p.Prime) (hd : 0 < d) (hc : Nat.Coprime p d)
    (B : Matrix m n ℂ) (ρ : m → Unit (p*d)) (σ : n → Unit (p*d)) (t : Unit (p*d)) :
    mask B ρ σ t =
    single (mask B (down (dvd_mul_left d p) ∘ ρ) (down (dvd_mul_left d p) ∘ σ)
      (down (dvd_mul_left d p) t))
      (down (dvd_mul_right p d) ∘ ρ) (down (dvd_mul_right p d) ∘ σ)
      (down (dvd_mul_right p d) t) := by
  have hn : p ∉ d.primeFactors := fun h => (hp.dvd_iff_not_coprime.mp
    (Nat.dvd_of_mem_primeFactors h)) hc
  ext i k
  simp only [mask,single,Function.comp_apply,pf_insert hp hd,prod_insert hn]
  rw [show factor (ρ i) (σ k) t p = _ from dite_eq_left (dvd_mul_right p d),mul_assoc]
  congr 2
  apply prod_congr rfl
  intro q hq
  have h := Nat.dvd_of_mem_primeFactors hq
  rw [factor,factor,dite_eq_left h,dite_eq_left (h.trans (dvd_mul_left d p)),
    down_down,down_down,down_down]

def maskPrice (e : ℕ) := ((9:ℝ)^6)^e.primeFactors.card * (e:ℝ)^5

theorem price_mul (hp : p.Prime) (hd : 0 < d) (hc : Nat.Coprime p d) :
    maskPrice (p*d) = (9:ℝ)^6 * p^5 * maskPrice d := by
  have hn : p ∉ d.primeFactors := fun h => (hp.dvd_iff_not_coprime.mp
    (Nat.dvd_of_mem_primeFactors h)) hc
  rw [maskPrice,maskPrice,pf_insert hp hd,card_insert_of_notMem hn,pow_succ,Nat.cast_mul]
  ring

variable [Fintype m] [Fintype n]

theorem step_sum [NeZero p] [NeZero d] (hp : p.Prime) (hc : Nat.Coprime p d)
    (B : Matrix m n ℂ) (ρ : m → Unit (p*d)) (σ : n → Unit (p*d)) :
    (∑ t : Unit (p*d), sixthTrace (mask B ρ σ t)) ≤
      p.totient * (9:ℝ)^6 * p^5 *
       ∑ t : Unit d, sixthTrace
       (mask B (down (dvd_mul_left d p) ∘ ρ) (down (dvd_mul_left d p) ∘ σ) t) := by
  let F := fun a b => sixthTrace (single
    (mask B (down (dvd_mul_left d p) ∘ ρ) (down (dvd_mul_left d p) ∘ σ) b)
    (down (dvd_mul_right p d) ∘ ρ) (down (dvd_mul_right p d) ∘ σ) a)
  simp_rw [mask_insert hp (NeZero.pos d) hc B ρ σ]
  rw [split_sum hc F,sum_comm,mul_sum]
  exact sum_le_sum fun _ _ => single_sum hp _ _ _

theorem mask_sum (B : Matrix m n ℂ) :
    ∀ e : ℕ, [NeZero e] → Squarefree e → ∀ (ρ : m → Unit e) (σ : n → Unit e),
      (∑ t : Unit e, sixthTrace (mask B ρ σ t)) ≤ e.totient * maskPrice e * sixthTrace B := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro hne hs ρ σ
    by_cases h1 : e = 1
    · subst e
      have h (t : Unit 1) : mask B ρ σ t = B := by
        ext i k
        simp [mask]
      simp_rw [h,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
      simp [maskPrice]
    obtain ⟨p,hp,d,hd⟩ := Nat.exists_prime_and_dvd h1
    subst e
    have hdp : 0 < d := Nat.pos_of_mul_pos_left (NeZero.pos (p*d))
    have hc := Nat.coprime_of_squarefree_mul hs
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero d := ⟨hdp.ne'⟩
    have hs' : Squarefree d := Squarefree.squarefree_of_dvd (dvd_mul_left _ _) hs
    have hlt : d < p*d := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hdp
    apply (step_sum hp hc B ρ σ).trans
    apply (mul_le_mul_of_nonneg_left (ih d hlt hs' _ _) (by positivity)).trans_eq
    rw [Nat.totient_mul hc,Nat.cast_mul,price_mul hp hdp hc]
    ring

end PrimeGap37.PreShared
end
