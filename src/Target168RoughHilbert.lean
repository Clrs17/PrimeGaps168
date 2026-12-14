import Target168RoughInner

/-! The exact two-coordinate Selberg test on the detected integer.
    target168_rough_hilbert.md §3, target168_rough_flag.md §1 and
    target168_uppercost_aux.md §1. The radius here is floor(x^s).
    Only pointwise identities are asserted. -/
noncomputable section
open Finset
namespace PrimeGap37.RoughHilbert

def sieve (W R : ℕ) :=
  ((range (R+1)).filter fun b => Squarefree b ∧ b.Coprime W)
def term (b : ℕ) := ∏ p ∈ b.primeFactors, (1 : ℝ) / (p - (1 : ℝ))
def G (W R : ℕ) := ∑ b ∈ sieve W R, term b
def localTerm (m p : ℕ) : ℝ := (1 - if p ∣ m then (p:ℝ) else 0) / (p - (1:ℝ))
def sel (W R m : ℕ) : ℝ :=
  (∑ b ∈ sieve W R, ∏ p ∈ b.primeFactors, localTerm m p) / G W R
def rough (R m : ℕ) : Prop := ∀ p ∈ m.primeFactors, R < p
def pair (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2
def direction (γ : ℝ) := (Real.sqrt (1-γ), Real.sqrt γ)
def joint (W S R : ℕ) (γ : ℝ) (m : ℕ) : ℝ × ℝ :=
  ((direction γ).1 * sel W S m, (direction γ).2 * sel W R m)
def liftValue (W S R : ℕ) (γ : ℝ) (m : ℕ) (a : ℝ) : ℝ × ℝ :=
  let V := joint W S R γ m
  (a * V.1 / pair V V, a * V.2 / pair V V)
def primeTest (γ : ℝ) (m : ℕ) := if m.Prime then direction γ else (0,0)

variable {W S R m : ℕ} {γ a : ℝ}

theorem G_pos (hR : 1 ≤ R) : 0 < G W R := by
  have h1 : 1 ∈ sieve W R := by
    simp [sieve]
    omega
  have hh (b : ℕ) : 0 < term b := by
    apply prod_pos
    intro p hp
    have ht : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact div_pos one_pos (sub_pos.mpr ht)
  exact sum_pos (fun b _ => hh b) ⟨1,h1⟩

theorem rough_unit (hR : 1 ≤ R) (hm : m ≠ 0) (h : rough R m) : sel W R m = 1 := by
  have he (b : ℕ) (hb : b ∈ sieve W R) : (∏ p ∈ b.primeFactors, localTerm m p) = term b := by
    refine prod_congr rfl fun p hp => ?_
    have hbp := Nat.le_of_mem_primeFactors hp
    have hb' : b ≤ R := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)
    have hn : ¬ p ∣ m := fun hv =>
      (not_lt_of_ge (hbp.trans hb')) (h p (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,hv,hm⟩))
    simp [localTerm,hn]
  rw [sel,sum_congr rfl he]
  exact div_self (G_pos (W:=W) hR).ne'

theorem prime_rough (hm : m.Prime) (hh : R < m) : rough R m := by
  intro p hp
  have h : p = m := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hm).mp
    (Nat.dvd_of_mem_primeFactors hp)
  exact h.symm ▸ hh

theorem direction_unit (hg : 0 < γ) (hg' : γ < 1) : pair (direction γ) (direction γ) = 1 := by
  simp only [pair,direction,←sq, Real.sq_sqrt (sub_nonneg.mpr hg'.le), Real.sq_sqrt hg.le]
  ring

theorem joint_norm (hg : 0 < γ) (hg' : γ < 1) (hR : 1 ≤ R)
    (hm : m ≠ 0) (h : rough R m) :
    pair (joint W S R γ m) (joint W S R γ m) = (1-γ)*(sel W S m)^2 + γ := by
  simp only [pair,joint,direction,rough_unit (W:=W) hR hm h,mul_one,←sq,mul_pow,
    Real.sq_sqrt (sub_nonneg.mpr hg'.le),Real.sq_sqrt hg.le]

theorem joint_pos (hg : 0 < γ) (hg' : γ < 1) (hR : 1 ≤ R)
    (hm : m ≠ 0) (h : rough R m) :
    0 < pair (joint W S R γ m) (joint W S R γ m) := by
  rw [joint_norm hg hg' hR hm h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hg'.le) (sq_nonneg _)) hg

/-- The scalar a is the value on m of the marked sum, not a new error term. -/
theorem restore (hg : 0 < γ) (hg' : γ < 1) (hR : 1 ≤ R)
    (hm : m ≠ 0) (h : a ≠ 0 → rough R m) :
    pair (liftValue W S R γ m a) (joint W S R γ m) = a := by
  by_cases h0 : a = 0
  · simp [h0,pair,liftValue]
  have hh := (joint_pos (W:=W) (S:=S) hg hg' hR hm (h h0)).ne'
  let V := joint W S R γ m
  change (a*V.1/pair V V)*V.1 + (a*V.2/pair V V)*V.2 = a
  change pair V V ≠ 0 at hh
  field_simp
  unfold pair
  ring

theorem lift_square (hg : 0 < γ) (hg' : γ < 1) (hR : 1 ≤ R)
    (hm : m ≠ 0) (h : rough R m) :
    pair (liftValue W S R γ m a) (liftValue W S R γ m a) =
      a^2 / ((1-γ)*(sel W S m)^2 + γ) := by
  rw [←joint_norm (W:=W) hg hg' hR hm h]
  let V := joint W S R γ m
  have hh : pair V V ≠ 0 := (joint_pos hg hg' hR hm h).ne'
  change a*V.1 / pair V V * (a*V.1 / pair V V) +
    a*V.2 / pair V V * (a*V.2 / pair V V) = a^2 / pair V V
  field_simp
  unfold pair
  ring

theorem prime_agree (hg : 0 < γ) (hg' : γ < 1) (hR : 1 ≤ R) (hS : R ≤ S)
    (hm : m.Prime) (hl : S < m) :
    joint W S R γ m = primeTest γ m ∧ liftValue W S R γ m 1 = primeTest γ m := by
  have hv : joint W S R γ m = direction γ := by
    simp [joint,rough_unit (W:=W) (hR.trans hS) hm.ne_zero (prime_rough hm hl),
      rough_unit (W:=W) hR hm.ne_zero (prime_rough hm (hS.trans_lt hl))]
  simp [liftValue,primeTest,hm,hv,direction_unit hg hg']

#print axioms G_pos
#print axioms rough_unit
#print axioms prime_rough
#print axioms direction_unit
#print axioms joint_norm
#print axioms joint_pos
#print axioms restore
#print axioms lift_square
#print axioms prime_agree
end PrimeGap37.RoughHilbert
