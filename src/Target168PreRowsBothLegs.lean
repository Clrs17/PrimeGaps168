import Target168PreRowsActualLeg
/-! Retain the full signed two-label kernel, the entire conjugate second
leg at −c and the factor v√(UV). -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreSecond
open PreDiv PreShared PreMoving PreCenter
set_option maxHeartbeats 3200000

variable {X a v : ℕ} {H u s l M : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {r : ℕ × ℕ} {ψ : ℤ → ℝ} {φ : ℝ → ℂ}

variable {g e : ℕ}

def single (z : PreRows.Sample g e) (b : ℕ) (j : Coherent) (α : ℕ → ℂ) (m n : ℕ) :=
  shortLeg z b j α m * star (shortLeg (reverse z) b j α n) *
    (if m.Coprime (z.s.val*g) ∧ n.Coprime (z.s.val*g) then
      ∏ p ∈ (z.s.val*g).primeFactors, PreShared.original z j m n p else 0)

theorem no_shared (z : PreRows.Sample g e) (b : ℕ) (j : Coherent) (α : ℕ → ℂ)
    (m : ℕ) (h : ¬m.Coprime (z.s.val*g)) :
    shortLeg z b j α m = 0 := by
  have h' : ¬m.Coprime (b*(z.s.val*g)) :=
    fun hh => h (hh.coprime_dvd_right (dvd_mul_left _ _))
  rw [shortLeg,ite_eq_right h',zero_mul]

theorem shared_full (z : PreRows.Sample g e) (b : ℕ) (j : Coherent) (α : ℕ → ℂ)
    (m n : ℕ) :
    single z b j α m n = shortLeg z b j α m * star (shortLeg (reverse z) b j α n) *
      localC j z.u.val z.v.val (z.s.val*g) m n ((e:ℤ)*z.c₀) := by
  rw [single,shared_eq]
  by_cases h : m.Coprime (z.s.val*g)
  · by_cases h' : n.Coprime (z.s.val*g)
    · rw [ite_eq_left ⟨h,h'⟩]
    rw [no_shared (reverse z) b j α n h',star_zero,mul_zero,zero_mul,zero_mul]
  rw [no_shared z b j α m h,zero_mul,zero_mul,zero_mul]

theorem double_leg (z : PreRows.Sample g e) (j : Coherent) (t : Triple) (m n : ℕ)
    (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) :
    (β (g*z.u.val) z.s.val * star (β (g*z.v.val) z.s.val)) *
      single z (b t) j α m n =
    (masked t z.s.val (g*z.u.val) m β α * star (masked t z.s.val (g*z.v.val) n β α)) *
      (localT j z.u.val z.v.val (z.s.val*g) m ((e:ℤ)*z.c₀) *
       star (localT j z.v.val z.u.val (z.s.val*g) n (-((e:ℤ)*z.c₀))) *
       localC j z.u.val z.v.val (z.s.val*g) m n ((e:ℤ)*z.c₀)) := by
  have h := leg_eq (reverse z) j t n α β
  rw [reversed_frequency] at h
  change β (g*z.v.val) z.s.val * shortLeg (reverse z) (b t) j α n =
      masked t z.s.val (g*z.v.val) n β α *
        localT j z.v.val z.u.val (z.s.val*g) n (-((e:ℤ)*z.c₀)) at h
  rw [shared_full,← mul_assoc, mul_mul_mul_comm,← star_mul, mul_comm (shortLeg (reverse z) _ _ _ _),
      h,leg_eq,star_mul]
  ring

end PrimeGap37.PreSecond
end
