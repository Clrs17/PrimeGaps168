import Target168PeriodFrontOuterShift

/-! target168_periodfront_outer.md §12. Nonnegative representatives of
the same signed CRT shift after removing the short coefficients. -/
noncomputable section
open Finset
open scoped SchwartzMap
namespace PrimeGap37.PeriodFront.Outer
open Opening

variable {u v r n m i j a G : ℕ} {ℓ : ℤ}

def bump (G r : ℕ) (ℓ : ℤ) := (ℓ*(r:ℤ)).natAbs * G
def leftRep (G n r : ℕ) (ℓ : ℤ) := n+bump G r ℓ
def rightRep (G n r : ℕ) (ℓ : ℤ) := shifted (leftRep G n r ℓ) r ℓ

theorem rep_signed (hG : 0<G) (n r : ℕ) (ℓ : ℤ) :
    (rightRep G n r ℓ:ℤ)=(leftRep G n r ℓ:ℤ)+ℓ*r := by
  have h : -(ℓ*(r:ℤ)) ≤ (bump G r ℓ:ℤ) := by
    rw [bump,Nat.cast_mul,Int.natCast_natAbs]
    exact (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hG))
  apply Int.toNat_of_nonneg
  rw [leftRep,Nat.cast_add]
  linarith [Int.natCast_nonneg n]

theorem rep_right (hG : 0<G) (he : 0≤(n:ℤ)+ℓ*r) :
    rightRep G n r ℓ = shifted n r ℓ + bump G r ℓ := by
  have h : (shifted n r ℓ:ℤ)=(n:ℤ)+ℓ*r := Int.toNat_of_nonneg he
  apply Int.ofNat_inj.mp
  rw [rep_signed hG,Nat.cast_add,h,leftRep,Nat.cast_add]
  ring

theorem shift_congr {k : ℕ} (hk : k∣G) (n r : ℕ) (ℓ : ℤ) :
    Nat.ModEq k (n+bump G r ℓ) n := by
  apply Nat.ModEq.of_dvd hk
  rw [bump,Nat.add_mul_modulus_modEq_iff]

theorem mod_shift_iff {x y s t q : ℕ} (hx : Nat.ModEq q x s) (hy : Nat.ModEq q y t) :
    Nat.ModEq q x y ↔ Nat.ModEq q s t :=
  ⟨fun h => hx.symm.trans (h.trans hy),fun h => hx.trans (h.trans hy.symm)⟩

theorem shift_good (hu : u*r∣G) (hv : v*r∣G) (n m i j : ℕ) (ℓ : ℤ) :
    good u v r i j (n+bump G r ℓ) (m+bump G r ℓ) ↔ good u v r i j n m := by
  have h₁ := shift_congr hu n r ℓ
  have h₂ := shift_congr hv m r ℓ
  have hr := dvd_trans (dvd_mul_left r u) hu
  have hc := dvd_trans (Nat.gcd_dvd_left u v) (dvd_trans (dvd_mul_right u r) hu)
  rw [good,good,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
      Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,h₁.gcd_eq,h₂.gcd_eq,
      mod_shift_iff (shift_congr hr n r ℓ) (shift_congr hr m r ℓ),
      mod_shift_iff ((shift_congr hc m r ℓ).mul_left i) ((shift_congr hc n r ℓ).mul_left j)]

theorem shift_solves (hu : u*r∣G) (hv : v*r∣G) (n m a i j : ℕ) (ℓ : ℤ) :
    solves u v r a i j (n+bump G r ℓ) (m+bump G r ℓ) = solves u v r a i j n m := by
  have hr := dvd_trans (dvd_mul_left r u) hu
  have hu' := dvd_trans (dvd_mul_right u r) hu
  have hv' := dvd_trans (dvd_mul_right v r) hv
  funext y
  apply propext
  rw [solves,solves,
    mod_shift_iff ((shift_congr hr n r ℓ).mul_left y) (Nat.ModEq.refl a),
    mod_shift_iff ((shift_congr hu' n r ℓ).mul_left y) (Nat.ModEq.refl i),
    mod_shift_iff ((shift_congr hr m r ℓ).mul_left y) (Nat.ModEq.refl a),
    mod_shift_iff ((shift_congr hv' m r ℓ).mul_left y) (Nat.ModEq.refl j)]

theorem shift_root (hu : u*r∣G) (hv : v*r∣G) (n m a i j : ℕ) (ℓ : ℤ) :
    root u v r a i j (n+bump G r ℓ) (m+bump G r ℓ) = root u v r a i j n m := by
  let pick (p : ℕ → Prop) : ℕ := by
    classical
    exact if h : ∃ y, p y then h.choose else 0
  exact congrArg pick (shift_solves hu hv n m a i j ℓ)

theorem shift_band (hu : u*r∣G) (hv : v*r∣G)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j n m : ℕ) (ℓ : ℤ) :
    band A M ψ a i j u v r (n+bump G r ℓ) (m+bump G r ℓ) =
      band A M ψ a i j u v r n m := by
  unfold band
  refine sum_congr rfl fun h _ => ?_
  by_cases hp : r * u.lcm v = 0
  · rw [firstWave,firstWave,dite_eq_right (not_not.mpr hp),dite_eq_right (not_not.mpr hp)]
  rw [firstWave,firstWave,dite_eq_left hp,dite_eq_left hp,shift_root hu hv n m a i j ℓ]
  by_cases hg : good u v r i j n m
  · rw [ite_eq_left ((shift_good hu hv n m i j ℓ).mpr hg),ite_eq_left hg]
  · rw [ite_eq_right (mt (shift_good hu hv n m i j ℓ).mp hg),ite_eq_right hg]

def shiftedBand (G : ℕ) (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j u v r n : ℕ) (ℓ : ℤ) :=
  band A M ψ a i j u v r (leftRep G n r ℓ) (rightRep G n r ℓ)

theorem rep_term (hG : 0<G) (hu : u*r∣G) (hv : v*r∣G) (β : ℕ →₀ ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j n : ℕ) (ℓ : ℤ) :
    pair β n r ℓ * band A M ψ a i j u v r n (shifted n r ℓ) =
      pair β n r ℓ * shiftedBand G A M ψ a i j u v r n ℓ := by
  by_cases he : 0≤(n:ℤ)+ℓ*r
  · rw [shiftedBand,rep_right hG he,leftRep,shift_band hu hv]
  · rw [pair,ite_eq_right he,zero_mul,zero_mul]

#print axioms rep_signed
#print axioms rep_right
#print axioms shift_congr
#print axioms shift_good
#print axioms shift_solves
#print axioms shift_root
#print axioms shift_band
#print axioms rep_term
end PrimeGap37.PeriodFront.Outer
