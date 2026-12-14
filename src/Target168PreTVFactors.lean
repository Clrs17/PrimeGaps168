import Target168ExtTSixth
import Target168ExtVThreeSmooth

/-! Song--Yue 10_preli.tex:1005--1020 and target168_rough_initial.md:34--44.
The three removed factors are full prime-power parts of the integer frequencies.
The roots used by T count each prime only once. -/
open Finset
noncomputable section
namespace PrimeGap37.PreTV
open ExtT MissingMacro

def partFactors (q n : ℕ) := n.factorization.filter (· ∈ q.primeFactors)
def part (q n : ℕ) : ℕ := (partFactors q n).prod (· ^ ·)
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem partFactors_le (q n : ℕ) : partFactors q n ≤ n.factorization := by
  intro p
  simp only [partFactors, Finsupp.filter_apply]
  split <;> simp

theorem part_dvd (q n : ℕ) : part q n ∣ n :=
  Nat.prod_pow_dvd_of_le_factorization (partFactors_le q n)

theorem part_pos (q : ℕ) {n : ℕ} (hn : 0 < n) : 0 < part q n :=
  Nat.pos_of_dvd_of_pos (part_dvd q n) hn

theorem part_valuation (q n p : ℕ) :
    (part q n).factorization p = if p ∈ q.primeFactors then n.factorization p else 0 := by
  rw [part, Nat.factorization_prod_pow_eq_self_of_le_factorization (partFactors_le q n)]
  exact Finsupp.filter_apply _ _ _

theorem part_support (q n : ℕ) : (part q n).primeFactors ⊆ q.primeFactors := by
  rw [← Nat.support_factorization, part,
    Nat.factorization_prod_pow_eq_self_of_le_factorization (partFactors_le q n),
    partFactors, Finsupp.support_filter]
  exact fun _ hp => (mem_filter.mp hp).2

theorem remainder_unit {q n : ℕ} (hq : q ≠ 0) (hn : 0 < n) :
    Nat.Coprime (n / part q n) q := by
  have hd := part_dvd q n
  have hpos := Nat.div_pos (Nat.le_of_dvd hn hd) (part_pos q hn)
  apply (Nat.disjoint_primeFactors hpos.ne' hq).mp
  rw [disjoint_left, ← Nat.support_factorization (n / part q n)]
  intro p hp hpq
  apply (Finsupp.mem_support_iff.mp hp)
  rw [Nat.factorization_div hd, Finsupp.tsub_apply, part_valuation, ite_eq_left hpq,
    tsub_self]

theorem rad_pos (n : ℕ) : 0 < rad n :=
  prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem rad_mono {n m : ℕ} (h : n ∣ m) (hm : 0 < m) : rad n ∣ rad m :=
  prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hm.ne')

theorem index_nonneg (M : Physical) {n : ℕ} (hn : 0 < n) : 0 ≤ M.index n :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) M.log_x_pos.le

theorem index_mono (M : Physical) {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    M.index n ≤ M.index m :=
  div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)) M.log_x_pos.le

theorem index_mul (M : Physical) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    M.index (a*b) = M.index a + M.index b := by
  simp only [Physical.index, Nat.cast_mul, Real.log_mul
    (show (a : ℝ) ≠ 0 by positivity) (show (b : ℝ) ≠ 0 by positivity), add_div]

theorem index_dvd (M : Physical) {a b : ℕ} (hd : a ∣ b) (hb : 0 < b) :
    M.index a ≤ M.index b :=
  index_mono M (Nat.pos_of_dvd_of_pos hd hb) (Nat.le_of_dvd hb hd)

/-- The three nonzero integer coordinates after the exact zero-coordinate cancellation.
Signs are not discarded from the index. Only the removed factors use absolute values. -/
structure Fourier where
  h₁ : ℤ
  h₂ : ℤ
  h₃ : ℤ
  nz₁ : h₁ ≠ 0
  nz₂ : h₂ ≠ 0
  nz₃ : h₃ ≠ 0

namespace Fourier
variable (h : Fourier) (M : Physical)
def b₁ := part M.Q h.h₁.natAbs
def b₂ := part M.Q h.h₂.natAbs
def b₃ := part M.Q h.h₃.natAbs
def P := h.b₁ M * h.b₂ M * h.b₃ M
def A := rad (h.b₁ M) * rad (h.b₂ M) * rad (h.b₃ M)
def b := rad (h.P M)
def removed : Root := (h.P M).primeFactors.image M.index

theorem b₁_pos : 0 < h.b₁ M := part_pos _ (Int.natAbs_pos.mpr h.nz₁)
theorem b₂_pos : 0 < h.b₂ M := part_pos _ (Int.natAbs_pos.mpr h.nz₂)
theorem b₃_pos : 0 < h.b₃ M := part_pos _ (Int.natAbs_pos.mpr h.nz₃)
theorem P_pos : 0 < h.P M := Nat.mul_pos (Nat.mul_pos (h.b₁_pos M) (h.b₂_pos M)) (h.b₃_pos M)
theorem b_pos : 0 < h.b M := rad_pos _
theorem A_pos : 0 < h.A M := Nat.mul_pos (Nat.mul_pos (rad_pos _) (rad_pos _)) (rad_pos _)
theorem A_dvd : h.A M ∣ h.P M :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.prod_primeFactors_dvd _) (Nat.prod_primeFactors_dvd _))
    (Nat.prod_primeFactors_dvd _)

theorem A_dvd_cube : h.A M ∣ h.b M ^ 3 := by
  have h₁ : h.b₁ M ∣ h.P M := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h₂ : h.b₂ M ∣ h.P M := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h₃ : h.b₃ M ∣ h.P M := dvd_mul_left _ _
  rw [pow_succ, sq]
  exact Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (rad_mono h₁ (h.P_pos M)) (rad_mono h₂ (h.P_pos M)))
    (rad_mono h₃ (h.P_pos M))

theorem A_index : M.index (h.A M) ≤ 3 * M.index (h.b M) ∧
    M.index (h.A M) ≤ M.index (h.P M) := by
  refine ⟨?_, index_dvd M (h.A_dvd M) (h.P_pos M)⟩
  have hc := index_dvd M (h.A_dvd_cube M) (pow_pos (h.b_pos M) 3)
  unfold Physical.index at *
  rw [Nat.cast_pow, Real.log_pow] at hc
  norm_num at hc
  rwa [← mul_div_assoc]

theorem P_support : (h.P M).primeFactors ⊆ M.Q.primeFactors := by
  rw [P, Nat.primeFactors_mul (Nat.mul_pos (h.b₁_pos M) (h.b₂_pos M)).ne' (h.b₃_pos M).ne',
    Nat.primeFactors_mul (h.b₁_pos M).ne' (h.b₂_pos M).ne']
  exact union_subset (union_subset (part_support _ _) (part_support _ _)) (part_support _ _)

theorem removed_sub : h.removed M ⊆ M.root :=
  image_mono M.index (h.P_support M)

theorem removed_support : M.support (h.removed M) = (h.P M).primeFactors := by
  ext p
  rw [Physical.support, mem_filter, removed, mem_image]
  constructor
  · rintro ⟨hp, r, hr, he⟩
    exact (M.index_injOn (h.P_support M hr) hp he) ▸ hr
  · exact fun hp => ⟨h.P_support M hp, p, hp, rfl⟩

theorem removed_divisor : M.divisor (h.removed M) = h.b M := by
  rw [Physical.divisor, h.removed_support]
  rfl

theorem removed_mass : mass (h.removed M) = M.index (h.b M) := by
  rw [M.mass_of_subset (h.removed_sub M), h.removed_divisor]
  rfl

theorem b_dvd : h.b M ∣ M.Q := h.removed_divisor M ▸ M.divisor_dvd (h.removed M)
end Fourier
end PrimeGap37.PreTV
end
