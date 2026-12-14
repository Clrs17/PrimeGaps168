import Mathlib

/-! target168_periodfront_gram.md §§1–3.  The first split of Stadlmann
Lemma 6 before either gcd decomposition.  Terms on both single-zero axes
are subtracted before taking the positive form. -/
noncomputable section
open Finset
open scoped FourierTransform ComplexConjugate
namespace PrimeGap37.PeriodFront.Gram

abbrev Term := ℤ × ℤ × ℤ

def y (w z : ℤ) (u : Term) : ℤ := u.2.1*z-u.2.2*w

def row (d : ℕ) (w z : ℤ) (u : Term) : ZMod d :=
  (y w z u:ZMod d)*(u.1:ZMod d)⁻¹

theorem row_iff {d : ℕ} {u : Term} (hu : IsUnit (u.1:ZMod d))
    (w z : ℤ) (γ : ZMod d) :
    row d w z u = γ ↔ (y w z u:ZMod d) = γ*u.1 := by
  unfold row
  constructor
  · intro h
    rw [← h,mul_assoc,ZMod.inv_mul_of_unit _ hu,mul_one]
  · intro h
    rw [h,mul_assoc,ZMod.mul_inv_of_unit _ hu,mul_one]

theorem zero_iff {d : ℕ} {u : Term} {w z : ℤ}
    (hu : IsUnit (u.1:ZMod d)) (hs : (y w z u).natAbs < d) :
    row d w z u = 0 ↔ y w z u = 0 := by
  rw [row_iff hu,zero_mul,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun ht => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht (by simpa using hs),
    fun h => by rw [h]; exact dvd_zero _⟩

theorem zero_axis (d : ℕ) (w z j : ℤ) :
    row d w z (j,0,0) = 0 := by simp [row,y]

theorem det_zero_iff {u : Term} {w z : ℤ} (hc : IsCoprime w z) (hw : w ≠ 0) :
    y w z u = 0 ↔ ∃ k, u.2.1 = w*k ∧ u.2.2 = z*k := by
  unfold y
  constructor
  · intro h
    have hd : w ∣ u.2.1*z := by rw [sub_eq_zero.mp h]; exact dvd_mul_left _ _
    obtain ⟨k,hk⟩ := hc.dvd_of_dvd_mul_right hd
    refine ⟨k,hk,mul_right_cancel₀ hw ?_⟩
    rw [← sub_eq_zero.mp h,hk]
    ring
  · rintro ⟨k,hk,hl⟩
    rw [hk,hl]
    ring

/-- The three original masks after putting v₁=gw, v₂=gz.
The two inequalities for h are imposed through the finite product box. -/
def admissible (d r₁ c u₁ g w z q₂ ℓ b₁ b₂ j : ℤ) : Prop :=
  IsCoprime j (d*r₁*c*u₁*(g*w)*(g*z)) ∧
  IsCoprime (j+ℓ*d*r₁) (c*q₂) ∧
  b₁*(j+ℓ*d*r₁) ≡ b₂*j [ZMOD c]

theorem unit_of_admissible {d : ℕ} {r₁ c u₁ g w z q₂ ℓ b₁ b₂ j : ℤ}
    (h : admissible d r₁ c u₁ g w z q₂ ℓ b₁ b₂ j) :
    IsUnit (j : ZMod d) := by
  obtain ⟨s,t,ht⟩ := h.1
  suffices hz : (j:ZMod d)*s=1 from ⟨⟨j,s,hz,(mul_comm _ _).trans hz⟩,rfl⟩
  have hs : (j:ZMod d)*s=((1:ℤ):ZMod d) := by
    rw [← ht]
    push_cast
    simp [mul_comm]
  simpa using hs

/-- The original two Fourier weights on the long variable, with the
frequency scales M/(r c u₁ vᵢ q₂), and the short smooth weight. -/
def physical {m : ℕ} [NeZero m] (A B : ZMod m) (d : ℕ) (w z : ℤ)
    (F : ℝ → ℂ) (χ : ℝ → ℝ) (ρ₁ ρ₂ N : ℝ) (u : Term) : ℂ :=
  (χ (u.1/N):ℂ) * 𝓕 F (ρ₁*u.2.1) * conj (𝓕 F (ρ₂*u.2.2)) *
  ZMod.stdAddChar (A*(y w z u:ZMod m)*(d:ZMod m)⁻¹*((u.1:ZMod m)+B*d)⁻¹)

def scalar {d : ℕ} [NeZero d] (a : ZMod d) (m : ℕ) (γ : ZMod d) : ℂ :=
  ZMod.stdAddChar (a*γ*(m:ZMod d)⁻¹)

theorem phase {d : ℕ} [NeZero d] (a : ZMod d) (m : ℕ) (w z : ℤ) (u : Term) :
    ZMod.stdAddChar (a*(y w z u:ZMod d)*(u.1:ZMod d)⁻¹*(m:ZMod d)⁻¹) =
      scalar a m (row d w z u) := by
  unfold scalar row
  rw [← mul_assoc]

def off (w z : ℤ) (S : Finset Term) := S.filter fun u => y w z u ≠ 0
def core (w z : ℤ) (S : Finset Term) :=
  (off w z S).filter fun u => u.2.1 ≠ 0 ∧ u.2.2 ≠ 0
def axis₁ (w z : ℤ) (S : Finset Term) :=
  (off w z S).filter fun u => u.2.1 ≠ 0 ∧ u.2.2 = 0
def axis₂ (w z : ℤ) (S : Finset Term) :=
  (off w z S).filter fun u => u.2.1 = 0 ∧ u.2.2 ≠ 0

/-- The finite identity is linear in the original physical coefficient.
It holds before taking absolute values, including a possibly nonzero
weight on the omitted pair (0,0). -/
theorem axes (w z : ℤ) (S : Finset Term) (W : Term → ℂ) :
    (∑ u ∈ core w z S, W u) + (∑ u ∈ axis₁ w z S, W u) +
      (∑ u ∈ axis₂ w z S, W u) = ∑ u ∈ off w z S, W u := by
  unfold core axis₁ axis₂
  simp only [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have hy := (mem_filter.mp hu).2
  by_cases h₁ : u.2.1 = 0 <;> by_cases h₂ : u.2.2 = 0
  · exact (hy (by simp [y,h₁,h₂])).elim
  all_goals simp [h₁,h₂]

def line {d : ℕ} (w z : ℤ) (S : Finset Term) (W : Term → ℂ) (γ : ZMod d) : ℂ :=
  ∑ u ∈ S with (y w z u:ZMod d) = γ*u.1, W u

theorem grouping {d : ℕ} [NeZero d] (a : ZMod d) (m : ℕ) (w z : ℤ)
    (S : Finset Term) (W : Term → ℂ)
    (hu : ∀ u ∈ S, IsUnit (u.1:ZMod d)) (hs : ∀ u ∈ S, (y w z u).natAbs < d) :
    (∑ u ∈ off w z S, scalar a m (row d w z u) * W u) =
     ∑ γ ∈ univ.erase (0:ZMod d), scalar a m γ * line w z S W γ := by
  let J := univ.erase (0:ZMod d)
  have hm : ∀ u ∈ off w z S, row d w z u ∈ J := by
    intro u h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨mt (zero_iff (hu u h₁) (hs u h₁)).mp h₂,mem_univ _⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun γ hγ => ?_
  have hn := (mem_erase.mp hγ).1
  unfold line
  rw [mul_sum]
  refine sum_congr ?_ ?_
  · ext u
    simp only [off,mem_filter]
    constructor
    · rintro ⟨⟨h,_⟩,hr⟩
      exact ⟨h,(row_iff (hu u h) w z γ).mp hr⟩
    · rintro ⟨h,hr⟩
      have he := (row_iff (hu u h) w z γ).mpr hr
      exact ⟨⟨h,fun h0 => hn (he.symm.trans ((zero_iff (hu u h) (hs u h)).mpr h0))⟩,he⟩
  · intro u h
    rw [(row_iff (hu u (mem_filter.mp h).1) w z γ).mpr (mem_filter.mp h).2]

theorem positive {d : ℕ} [NeZero d] (a : ZMod d) (m : ℕ) (w z : ℤ)
    (S : Finset Term) (W : Term → ℂ)
    (hu : ∀ u ∈ S, IsUnit (u.1:ZMod d)) (hs : ∀ u ∈ S, (y w z u).natAbs < d) :
    ‖∑ u ∈ off w z S, scalar a m (row d w z u) * W u‖ ^ 2 ≤
    ((univ.erase (0:ZMod d)).card:ℝ) *
      ∑ γ ∈ univ.erase (0:ZMod d), ‖line w z S W γ‖ ^ 2 := by
  rw [grouping a m w z S W hu hs]
  let J := univ.erase (0:ZMod d)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J _) 2).trans ?_
  simp only [norm_mul,scalar,AddChar.norm_apply,one_mul]
  simpa [J] using sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ))
    (fun γ => ‖line w z S W γ‖)

theorem axis_powers {T γ σ : ℝ}
    (h : (T ≤ 0.534400 ∧ 0.411690 ≤ γ ∧ σ ≤ 0.00955) ∨
         (T ≤ 0.536680 ∧ 0.420570 ≤ γ ∧ σ ≤ 0.01387))
    (hu : γ ≤ 0.5) :
    let r := γ-σ
    let h₀ := 2*T-1+σ
    h₀+(2*T-r)/2-γ ≤ -0.000010 ∧ h₀-(2*T-r)/2 ≤ -0.206 := by
  dsimp
  rcases h with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> constructor <;> linarith

#print axioms row_iff
#print axioms zero_iff
#print axioms zero_axis
#print axioms det_zero_iff
#print axioms unit_of_admissible
#print axioms phase
#print axioms axes
#print axioms grouping
#print axioms positive
#print axioms axis_powers
end PrimeGap37.PeriodFront.Gram

