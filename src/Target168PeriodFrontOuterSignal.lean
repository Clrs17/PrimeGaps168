import Target168PeriodFrontOuterKernel

/-! research/dhl37/target168_periodfront_outer.md §21. The active first waves already
impose visibility. Expanding the square keeps their four products and
both members of each cell. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate SchwartzMap
namespace PrimeGap37.PeriodFront.Outer
open Opening Window

def coef {G : ℕ} (χ : Palette G) (z : Member → ℂ) (t : Entry) := colour χ t * legWeight z t

def pairCoef {G : ℕ} (χ : Palette G) (z : Member → ℂ) (t t' : Entry)
    (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (h k : ℤ) :=
  (coef χ z t * conj (coef χ z t')) *
    (sample (period t) M ψ h * conj (sample (period t') M ψ k))

def frequencies (A : ℝ) (o : Label) := (cap A o.1).erase 0

variable {S : Finset Member} {G : ℕ} {V : Member → ℕ}
  {χ : Palette G} {o y : Label} {t : Entry} {dual : Bool} {a i j n : ℕ}
  {M : ℝ} {ψ : 𝓢(ℝ,ℂ)} {ℓ k : ℤ}

theorem lifted_good (hz : lifted G M ψ a i j y t n ℓ k ≠ 0) :
    good t.1.1 t.2.1 y.1 i j (leftRep G n y.1 ℓ) (rightRep G n y.1 ℓ) := by
  by_contra hf
  exact hz (wave_bad hf M ψ a k)

theorem lifted_visible (h : Held V S G) (ht : t ∈ cells S χ dual V o y)
    (hz : lifted G M ψ a i j y t n ℓ k ≠ 0) : visible o y i j n ℓ := by
  obtain ⟨hc,hr,_⟩ := row_nonzero h ht
  have hb : o.1=t.1.1.gcd t.2.1 := (row_facts ht).2.2.1.symm
  have hd := dvd_trans (Nat.gcd_dvd_left t.1.1 t.2.1) (h.first_dvd (row_facts ht).1)
  obtain ⟨ℓ',he,hl⟩ := good_shift (lifted_good hz) hb hc
  have heq := rep_signed h.pos n y.1 ℓ
  have hℓ : ℓ'=ℓ := mul_right_cancel₀ (Int.natCast_ne_zero.mpr hr.ne')
    (add_left_cancel (he.symm.trans heq))
  have hu : leftRep G n y.1 ℓ % o.1 = n%o.1 :=
    shift_congr (show o.1∣G from hb.symm ▸ hd) n y.1 ℓ
  rw [hℓ,hu] at hl
  exact hl

theorem signal_eq (h : Held V S G) (χ : Palette G) (dual : Bool) (o y : Label)
    (z : Member → ℂ) (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j n : ℕ) (ℓ : ℤ) :
    signal S χ dual V o y z A M ψ a i j n ℓ =
      ∑ t ∈ cells S χ dual V o y, ∑ k ∈ frequencies A o,
        coef χ z t * lifted G M ψ a i j y t n ℓ k := by
  unfold signal
  split
  next =>
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨_,_,hc,hr,_⟩ := row_facts ht
    unfold cross at hc
    rw [stripe,shiftedBand,band,hc,hr,←mul_assoc,←mul_sum]
    rfl
  next hv =>
    symm
    refine sum_eq_zero fun t ht => sum_eq_zero fun k _ => ?_
    have hz : lifted G M ψ a i j y t n ℓ k=0 := by
      by_contra hz
      exact hv (lifted_visible h ht hz)
    rw [hz,mul_zero]

theorem signal_gram (h : Held V S G)
    (ha : a.Coprime G) (hi : i.Coprime G) (hj : j.Coprime G)
    (χ : Palette G) (dual : Bool) (o y : Label) (z : Member → ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (n : ℕ) (ℓ : ℤ) :
    (‖signal S χ dual V o y z A M ψ a i j n ℓ‖:ℂ)^2 =
      ∑ t ∈ cells S χ dual V o y, ∑ t' ∈ cells S χ dual V o y,
      ∑ k ∈ frequencies A o, ∑ k' ∈ frequencies A o,
        pairCoef χ z t t' M ψ k k' * physical dual V o y t t' a i j n ℓ k k' := by
  rw [← Complex.mul_conj',signal_eq h]
  simp only [map_sum,sum_mul_sum]
  refine sum_congr rfl fun t ht => sum_congr rfl fun t' ht' =>
    sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
  rw [map_mul,mul_mul_mul_comm,lifted_pair h ha hi hj ht ht',pairCoef]
  exact (mul_assoc _ _ _).symm

#print axioms lifted_good
#print axioms lifted_visible
#print axioms signal_eq
#print axioms signal_gram
end PrimeGap37.PeriodFront.Outer

