import Target168PreRowsSquare
import Target168PreHighSquare
/-! Opening the physical square exactly, before any absolute-value bound.
The two factors carry their own q = b · v · r short-label mask.
182 finite_exceptional_type_iii.tex 607–626. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreSecond
open PreDiv PreShared PreMoving PreCenter
set_option maxHeartbeats 3200000

variable {X a v : ℕ} {H u s l M : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {r : ℕ × ℕ} {ψ : ℤ → ℝ} {φ : ℝ → ℂ}

def masked (t : Triple) (v r m : ℕ) (β : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  if m.Coprime (b t*v*r) then β r v * α m else 0

def wave (t : Triple) (a v r m : ℕ) (ℓ : ℤ) : ℂ :=
  if ℓ.natAbs.Coprime (v*r) then kl t a (v*r) m ℓ else 0

def weight (t : Triple) (v : ℕ) (r p : ℕ × ℕ) (β : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  (v:ℂ)*(masked t v r.1 p.1 β α * star (masked t v r.2 p.2 β α))

def G (t : Triple) (a v : ℕ) (r p : ℕ × ℕ) (ℓ : ℤ) : ℂ :=
  if ℓ.natAbs.Coprime ((reduce r).1*(reduce r).2*(v*common r)) then
    kl t a (v*r.1) p.1 ℓ * star (kl t a (v*r.2) p.2 ℓ)
  else 0

def physical (t : Triple) (a v : ℕ) (r p : ℕ × ℕ) (ψ : ℤ → ℝ) : ℂ :=
  ∑' ℓ : ℤ, (ψ ℓ : ℂ) * G t a v r p ℓ

theorem primitive (v : ℕ) (r : ℕ × ℕ) (k : ℕ) :
    k.Coprime ((reduce r).1*(reduce r).2*(v*common r)) ↔
      k.Coprime (v*r.1) ∧ k.Coprime (v*r.2) := by
  have h₁ : common r*(reduce r).1 = r.1 := congrArg Prod.fst (PreCenter.recover r)
  have h₂ : common r*(reduce r).2 = r.2 := congrArg Prod.snd (PreCenter.recover r)
  conv_rhs => rw [← h₁,← h₂]
  simp only [Nat.coprime_mul_iff_right]
  tauto

theorem wave_pair (t : Triple) (a v : ℕ) (r p : ℕ × ℕ) (ℓ : ℤ) :
    wave t a v r.1 p.1 ℓ * star (wave t a v r.2 p.2 ℓ) = G t a v r p ℓ := by
  unfold G wave
  simp only [primitive]
  split_ifs <;> first | rfl | solve | tauto | simp only [star_zero,mul_zero,zero_mul]

theorem open_line (t : Triple) (a v r : ℕ) (I : Finset ℕ)
    (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) (ℓ : ℤ) :
    β r v * line t a I α r v ℓ =
      ∑ m ∈ I, masked t v r m β α * wave t a v r m ℓ := by
  unfold line wave
  split
  next h =>
    rw [mul_sum]
    refine sum_congr rfl (fun m _ => ?_)
    unfold masked
    split <;> simp [mul_assoc]
  next => simp

theorem open_square (t : Triple) (a v : ℕ) (J I : Finset ℕ)
    (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ) (ψ : ℤ → ℝ) (ℓ : ℤ) :
    ((v:ℝ) * (ψ ℓ * ‖∑ r ∈ J, β r v * line t a I α r v ℓ‖^2) : ℝ) =
    (∑ r ∈ J ×ˢ J, ∑ p ∈ I ×ˢ I, weight t v r p β α * (ψ ℓ * G t a v r p ℓ) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.sq_norm,← Complex.mul_conj,starRingEnd_apply,star_sum,sum_mul_sum,
    sum_product,mul_sum,mul_sum]
  apply sum_congr rfl
  intro r _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro r' _
  rw [open_line,open_line,star_sum,sum_mul_sum,sum_product,mul_sum,mul_sum]
  apply sum_congr rfl
  intro m _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro n _
  rw [weight,← wave_pair,star_mul]
  dsimp only
  ring

theorem expansion (t : Triple) (a : ℕ) (S : Finset ℕ) (R : ℕ → Finset ℕ)
    (I : Finset ℕ) (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ)
    (hψ : ∃ L : Finset ℤ, ∀ ℓ ∉ L, ψ ℓ = 0) :
    (T2 t a S R I α β ψ : ℂ) = ∑ v ∈ S, ∑ r ∈ R v ×ˢ R v, ∑ p ∈ I ×ˢ I,
      weight t v r p β α * physical t a v r p ψ := by
  obtain ⟨L,hL⟩ := hψ
  rw [T2,Complex.ofReal_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [tsum_eq_sum (s:=L) (fun ℓ h => by rw [hL ℓ h,zero_mul]),
    mul_sum,Complex.ofReal_sum]
  simp_rw [open_square]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [physical,tsum_eq_sum (s:=L) (fun ℓ h => by rw [hL ℓ h,Complex.ofReal_zero,zero_mul]),mul_sum]

end PrimeGap37.PreSecond
end
