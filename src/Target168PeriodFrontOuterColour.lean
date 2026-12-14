import Target168PeriodFrontOuterEntries

/-! target168_periodfront_outer.md §13. A two-colour average on the
actual primes of G. It is independent of the colouring of the shifts. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PeriodFront.Outer

abbrev Palette (G : ℕ) := ↥G.primeFactors → Bool

def tone (t : Entry) (p : ℕ) (b : Bool) : ℂ :=
  if p∣first t then (if b then 2 else 0)
  else if p∣second t then (if b then 0 else 2)
  else 1

def colour {G : ℕ} (χ : Palette G) (t : Entry) :=
  ∏ p : ↥G.primeFactors, tone t p.val (χ p)

def tint {G : ℕ} (χ : Palette G) (p : ℕ) : Bool :=
  if hp : p ∈ G.primeFactors then χ ⟨p,hp⟩ else false

theorem sum_tone (t : Entry) (p : ℕ) : (∑ b : Bool, tone t p b) = 2 := by
  rw [Fintype.sum_bool]
  unfold tone
  split_ifs <;> norm_num <;> contradiction

theorem sum_colour (G : ℕ) (t : Entry) :
    (∑ χ : Palette G, colour χ t) = (2:ℂ)^G.primeFactors.card := by
  unfold colour
  rw [←Fintype.prod_sum (fun p : ↥G.primeFactors => fun b => tone t p.val b)]
  simp only [sum_tone,prod_const,card_univ,Fintype.card_coe]

theorem colour_bound {G : ℕ} (χ : Palette G) {t : Entry}
    (hu : 0<t.1.1) (hv : 0<t.2.1) :
    ‖colour χ t‖ ≤ (2:ℝ)^(first t * second t).primeFactors.card := by
  let T := (univ : Finset ↥G.primeFactors).filter (fun p => p.val ∣ first t * second t)
  have hs : T.card ≤ (first t * second t).primeFactors.card := by
    refine card_le_card_of_injOn Subtype.val (fun p hp => ?_) Subtype.val_injective.injOn
    exact Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp p.property).1,(mem_filter.mp hp).2,
        (Nat.mul_pos (Nat.div_gcd_pos_of_pos_left _ hu)
          (Nat.div_gcd_pos_of_pos_right _ hv)).ne'⟩
  unfold colour
  rw [norm_prod]
  calc
    _ ≤ ∏ p : ↥G.primeFactors, if p.val∣first t*second t then (2:ℝ) else 1 := by
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
      by_cases hu' : p.val∣first t
      · rw [ite_eq_left (dvd_mul_of_dvd_left hu' _),tone,ite_eq_left hu']
        split <;> norm_num
      rw [tone,ite_eq_right hu']
      by_cases hv' : p.val∣second t
      · rw [ite_eq_left (dvd_mul_of_dvd_right hv' _),ite_eq_left hv']
        split <;> norm_num
      rw [ite_eq_right hv',norm_one]
      split <;> norm_num
    _ = (2:ℝ)^T.card := by rw [←prod_filter,prod_const]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hs

variable {G p : ℕ} {t t' : Entry} {χ : Palette G}

theorem disjoint_legs (hu : 0<t.1.1) : (first t).Coprime (second t) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hu)

theorem true_leg (h : colour χ t ≠ 0) (hp : p ∈ G.primeFactors)
    (hd : p∣first t) : tint χ p=true := by
  rw [tint,dite_eq_left hp]
  by_contra hf
  apply h
  apply prod_eq_zero (mem_univ (⟨p,hp⟩ : ↥G.primeFactors))
  exact show tone t p (χ ⟨p,hp⟩)=0 by rw [tone,ite_eq_left hd,ite_eq_right hf]

theorem false_leg (hu : 0<t.1.1) (h : colour χ t ≠ 0)
    (hp : p ∈ G.primeFactors) (hd : p∣second t) : tint χ p=false := by
  have hn : ¬p∣first t := by
    intro hv
    exact (Nat.mem_primeFactors.mp hp).1.not_dvd_one
      ((disjoint_legs hu).gcd_eq_one ▸ Nat.dvd_gcd hv hd)
  rw [tint,dite_eq_left hp]
  apply Bool.eq_false_iff.mpr
  intro hf
  apply h
  apply prod_eq_zero (mem_univ (⟨p,hp⟩ : ↥G.primeFactors))
  exact show tone t p (χ ⟨p,hp⟩)=0 by rw [tone,ite_eq_right hn,ite_eq_left hd,ite_eq_left hf]

theorem cross_coprime (hG : 0<G) (hg : t.1.1 ∣ G) (hu' : 0<t'.1.1)
    (h : colour χ t ≠ 0) (h' : colour χ t' ≠ 0) :
    (first t).Coprime (second t') := by
  apply Nat.coprime_of_dvd
  intro p hp h₁ h₂
  have hd := dvd_trans h₁ (dvd_trans (Nat.div_dvd_of_dvd
    (Nat.gcd_dvd_left t.1.1 t.2.1)) hg)
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hG.ne'⟩
  exact Bool.false_ne_true ((false_leg hu' h' hm h₂).symm.trans (true_leg h hm h₁))

#print axioms sum_tone
#print axioms sum_colour
#print axioms colour_bound
#print axioms disjoint_legs
#print axioms true_leg
#print axioms false_leg
#print axioms cross_coprime
end PrimeGap37.PeriodFront.Outer


