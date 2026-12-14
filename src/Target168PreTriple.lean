import Target168PreAxis

/-! target168_rough_initial §§1–2 and SY 3.32. For the fixed short unit m
the target A is a/m. All three axes use the original additive character.
No triangle inequality is taken before the integer zero modes disappear. -/
open Finset
open scoped Classical FourierTransform
noncomputable section
namespace PrimeGap37.PrePoisson
open RoughInitial ExtV
variable {q : ℕ} [NeZero q]

def raw (A : Root q) (X Y Z : Root q → ℂ) : ℂ :=
  ∑ u, ∑ v, X u * Y v * Z (A / (u*v))
def dev (A : Root q) (X Y Z : Root q → ℂ) : ℂ :=
  raw A X Y Z - (∑ B, raw B X Y Z) / (q.totient : ℂ)

def mode (q : ℕ) [NeZero q] (ψ : ℝ → ℂ) (N : ℝ) (h : ℤ) : ℂ :=
  (N : ℂ) / q * axisWeight ψ N q h

def partialAxis (ψ : ℝ → ℂ) (N : ℝ) (S : Finset ℤ) (u : Root q) : ℂ :=
  ∑ h ∈ S, mode q ψ N h * phase ZMod.stdAddChar (h : ZMod q) u

theorem raw_modes (A : Root q) (ψ χ ρ : ℝ → ℂ) (X Y Z : ℝ)
    (S T U : Finset ℤ) :
    raw A (partialAxis ψ X S) (partialAxis χ Y T) (partialAxis ρ Z U) =
    ∑ h ∈ S, ∑ k ∈ T, ∑ l ∈ U,
      mode q ψ X h * mode q χ Y k * mode q ρ Z l *
      complete ZMod.stdAddChar A (h : ZMod q) (k : ZMod q) (l : ZMod q) := by
  unfold raw partialAxis complete
  have expand (a b c : ℤ → ℂ) :
      (∑ h ∈ S, a h) * (∑ k ∈ T, b k) * (∑ l ∈ U, c l) =
      ∑ h ∈ S, ∑ k ∈ T, ∑ l ∈ U, a h * b k * c l := by
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun h _ => ?_
    rw [show a h * (∑ k ∈ T, b k) = ∑ k ∈ T, a h * b k from mul_sum .., sum_mul]
    exact sum_congr rfl fun k _ => mul_sum ..
  simp_rw [expand, mul_sum]
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext v
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  conv_lhs =>
    arg 2; ext v
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_lhs =>
    arg 2; ext v
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

theorem dev_modes (A : Root q) (ψ χ ρ : ℝ → ℂ) (X Y Z : ℝ)
    (S T U : Finset ℤ) :
    dev A (partialAxis ψ X S) (partialAxis χ Y T) (partialAxis ρ Z U) =
    ∑ h ∈ S, ∑ k ∈ T, ∑ l ∈ U,
      mode q ψ X h * mode q χ Y k * mode q ρ Z l *
      centered ZMod.stdAddChar A (h : ZMod q) (k : ZMod q) (l : ZMod q) := by
  unfold dev
  simp_rw [raw_modes]
  conv_lhs => rhs; lhs; rw [sum_comm]
  rw [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  conv_lhs => rhs; lhs; rw [sum_comm]
  rw [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  conv_lhs => rhs; lhs; rw [sum_comm]
  rw [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [centered, ← mul_sum, mul_sub, mul_div_assoc]

def low (ψ : ℝ → ℂ) (N L : ℝ) (u : Root q) :=
  partialAxis ψ N (insert 0 (freqBox L)) u

def truePiece (A : Root q) (ψ χ ρ : ℝ → ℂ) (X Y Z L M P : ℝ) : ℂ :=
  ∑ h ∈ freqBox L, ∑ k ∈ freqBox M, ∑ l ∈ freqBox P,
    mode q ψ X h * mode q χ Y k * mode q ρ Z l *
    complete ZMod.stdAddChar A (h : ZMod q) (k : ZMod q) (l : ZMod q)

theorem truncated_identity (A : Root q) (ψ χ ρ : ℝ → ℂ) (X Y Z L M P : ℝ) :
    dev A (low ψ X L) (low χ Y M) (low ρ Z P) =
    truePiece A ψ χ ρ X Y Z L M P - meanPiece q ψ χ ρ X Y Z L M P (X*Y*Z) := by
  have hn (K : ℝ) : (0 : ℤ) ∉ freqBox K := by simp [mem_freqBox]
  have h0 (h k : ℤ) := zero_coord_int ZMod.stdAddChar A 0 h k (Or.inl rfl)
  have k0 (h k : ℤ) := zero_coord_int ZMod.stdAddChar A h 0 k (Or.inr (Or.inl rfl))
  have l0 (h k : ℤ) := zero_coord_int ZMod.stdAddChar A h k 0 (Or.inr (Or.inr rfl))
  unfold low truePiece meanPiece
  rw [dev_modes]
  simp only [sum_insert (hn _),h0,k0,l0,mul_zero,sum_const_zero,zero_add]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [actual_mean]
  unfold mode
  push_cast
  ring

#print axioms raw_modes
#print axioms dev_modes
#print axioms truncated_identity
end PrimeGap37.PrePoisson
end
