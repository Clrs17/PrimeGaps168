import Target168PreTVPeeled

/-! The exact source indices are retained, even when several ordered triples
have the same logarithmic readings. A single choice of T is made for the original
modulus before quantifying over the samples. See target168_rough_inverse.md §8
and target168_rough_continuous.md §2. -/
open Finset
noncomputable section
namespace PrimeGap37.PreTV
open ExtT ExtV MissingMacro

theorem base_gt_one (M : Physical) : (1 : ℝ) < M.x := by exact_mod_cast M.hx
theorem base_pos (M : Physical) : (0 : ℝ) < M.x := zero_lt_one.trans (base_gt_one M)

theorem index_rpow (M : Physical) {a : ℕ} (ha : 0 < a) :
    (M.x : ℝ) ^ (M.index a) = a := by
  rw [Real.rpow_def_of_pos (base_pos M), Physical.index, mul_div_cancel₀ _ M.log_x_ne,
    Real.exp_log (by exact_mod_cast ha : (0 : ℝ) < a)]

theorem second_nonneg {H l : ℝ} (hg : MicroGap H l) (u s m : ℝ) :
    0 ≤ sixthE H u s l m := by
  apply le_trans _ (sixthE0_le H u s l m)
  apply le_trans _ (le_max_left _ _)
  have hh := hg.nonneg
  have hp := micro_pos
  linarith only [hh, hp]

theorem selected_cost {M : Physical} {H u s l m d : ℝ}
    (S : SixthSelection M H u s l m d) (h : Fourier) (r₂ : ℕ+) (c : ℤ)
    (hd : 0 ≤ sixthE H u s l m) :
    let D : ℝ := Leg.selected S h r₂ c
    D⁻¹ + (D / (M.x : ℝ)^m)^6 ≤
      2 * (Leg.bgf S h r₂ c : ℝ) * (M.x : ℝ)^(sixthE H u s l m - 6*m/7) := by
  have hD : 0 < Leg.selected S h r₂ c := M.divisor_pos _
  have hP := Nat.pos_of_dvd_of_pos (Leg.bgf_dvd S h r₂ c) (Nat.pos_of_ne_zero M.squarefree.ne_zero)
  have hs := Leg.selected_size S h r₂ c
  have he : M.index (Leg.bgf S h r₂ c) =
      M.index (h.b M) + M.index (Leg.g S h r₂) + M.index (Leg.f S h r₂ c) := by
    rw [Leg.bgf, index_mul M (Nat.mul_pos (h.b_pos M) (Leg.g_pos S h r₂))
      (Leg.f_pos S h r₂ c), index_mul M (h.b_pos M) (Leg.g_pos S h r₂)]
  have hx := base_pos M
  have h₁ := (base_gt_one M).le
  have hn := index_nonneg M hP
  dsimp only
  rw [← index_rpow M hD, ← index_rpow M hP, ← Real.rpow_neg hx.le,
    ← Real.rpow_sub hx, ← Real.rpow_mul_natCast hx.le, mul_assoc, ← Real.rpow_add hx, two_mul]
  apply add_le_add
  · exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [he, hs.1])
  · exact Real.rpow_le_rpow_of_exponent_le h₁ (by push_cast; linarith only [hd, hn, hs.2])

/-- The packet keeps the ordered, signed original frequencies. At c = 0 the
central exponent is independent of C. At a nonzero frequency C is its dyadic
shell scale, and no inequality below requires a restriction on its size. -/
structure Packet where
  h : Fourier
  partner : ℕ+
  c : ℤ
  C : ℝ
  Cpos : 0 < C

variable {M : Physical} {H u s l m : ℝ}
  (S : SixthSelection M H u s l m (lossD H l))

def datum (a : Packet) : Peeled := Leg.peeled S a.h a.partner a.c a.C
def exponent (t : Term) (a : Packet) : ℝ :=
  termExp M.q m (Leg.v S a.h) (sixthE H u s l m) s t (datum S a)

section
variable (hg : MicroGap H l) (hq : M.q ≤ l+0.000004) (hm : m ≤ u+micro)
    (hw : RoughContinuous.Shape H u s)
include hg hq hm hw

theorem pointwise (t : Term) (a : Packet) :
    exponent S t a ≤ -saving - paidOf t (datum S a) :=
  Leg.actual_term a.h a.partner a.c S hg hq hm hw a.C t

/-- With scale 2 this is the squared monomial at the stage preceding the last
square root. Scale 1 is the post-root monomial. There is no Finset.image and
the clipped v in the LHS can be different on every summand. -/
theorem indexed_sum {ι : Type*} (I : Finset ι) (a : ι → Packet) (t : Term)
    {scale : ℝ} (hs : 0 ≤ scale) :
    ∑ i ∈ I, (M.x : ℝ) ^ (scale * exponent S t (a i)) ≤
      (M.x : ℝ) ^ (-(scale * saving)) *
        ∑ i ∈ I, (M.x : ℝ) ^ (-(scale * paidOf t (datum S (a i)))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Real.rpow_add (base_pos M)]
  apply Real.rpow_le_rpow_of_exponent_le (base_gt_one M).le
  have he := mul_le_mul_of_nonneg_left (pointwise S hg hq hm hw t (a i)) hs
  linarith only [he]

theorem before_sqrt {ι : Type*} (I : Finset ι) (a : ι → Packet)
    (j : RoughPeel.Row) (r : Bool) :
    ∑ i ∈ I, (M.x : ℝ) ^ (2 * exponent S (.density j r) (a i)) ≤
      (M.x : ℝ) ^ (-(2 * saving)) *
        ∑ i ∈ I, (M.x : ℝ) ^ (-(2 * paidOf (.density j r) (datum S (a i)))) :=
  indexed_sum S hg hq hm hw I a (.density j r) (by norm_num)

end

/-- The order is one selection on the physical modulus, then all packets.
The gate is obtained via the existing actual_gate theorem from the two usable
supports, the surviving subset, and the wheel. -/
theorem actual_rows (M : Physical) (row : RoughSchedule.Row)
    (hr : row ∈ RoughSchedule.grid) (h14 : row.1 ≤ 534000)
    {A l m : ℝ} {D E Q W : Root}
    (hD : RoughGates.usable D) (hE : RoughGates.usable E) (hroot : M.root = Q ∪ W)
    (hde : mass D + mass E ≤ RoughSchedule.read row.1)
    (hQ : Q ⊆ D ∪ E) (hW : ∀ w ∈ W, w ≤ 0.000003)
    (hg : MicroGap (RoughSchedule.read row.1) l) (hl : 0.499986 ≤ l)
    (hql : l ≤ M.q) (hq : M.q ≤ l+0.000004)
    (hA : A ≤ RoughSchedule.read row.2.2.2.2 + 0.14999) (hcut : A ≤ 0.423)
    (hm : 0 ≤ m) (hmu : m ≤ RoughSchedule.read row.2.2.1 + micro) :
    ∃ T : SixthSelection M (RoughSchedule.read row.1) (RoughSchedule.read row.2.2.1)
        (RoughSchedule.read row.2.2.2.2) l m (lossD (RoughSchedule.read row.1) l),
      ∀ (a : Packet), PeeledOK (datum T a) ∧
        (∀ t : Term, exponent T t a ≤ -saving - paidOf t (datum T a)) ∧
        Leg.selected T a.h a.partner a.c ∣ Leg.U T a.h a.partner / Leg.f T a.h a.partner a.c := by
  have hH : 0.52496 ≤ RoughSchedule.read row.1 := by
    have hh := (RoughSchedule.valid_grid row hr).1
    norm_num at hh ⊢
    exact hh
  have gate : GateAudit.Reserved.Gate M.root (RoughSchedule.read row.1) A 0.000003 := by
    rw [hroot]
    exact RoughGates.actual_gate hD hE hH hde hQ hW
  obtain ⟨T⟩ := sixth_row_selection M row hr h14 hg hl hql hA hcut hm hmu gate
  refine ⟨T, fun a => ⟨Leg.peeled_ok T a.h a.partner a.c a.C (lossD_nonneg _ _ hg),
    fun t => pointwise T hg hq hmu (RoughSchedule.sixth_shape row hr h14) t a,
    Leg.selected_dvd T a.h a.partner a.c⟩⟩

end PrimeGap37.PreTV
end
