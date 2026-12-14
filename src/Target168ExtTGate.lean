import Target168ExtTPhysical
import Target168RoughSchedule

noncomputable section
open Finset
namespace PrimeGap37.ExtT
open MissingMacro
open MissingMacro.GateAudit.Reserved

def micro : ℝ := 0.000001

def lossD (H l : ℝ) : ℝ :=
  micro * ((Int.ceil ((H-l)/(3*micro)) : ℤ) + 3)
def lossE (H l : ℝ) : ℝ :=
  micro * ((Int.ceil ((H-l)/(2*micro)) : ℤ) + 3)
def lossF (H l : ℝ) : ℝ := H-l+3*micro

def MicroGap (H l : ℝ) : Prop := ∃ k : ℕ, H-l = k*micro

lemma micro_pos : 0 < micro := by norm_num [micro]
lemma micro_ne : micro ≠ 0 := ne_of_gt micro_pos

lemma MicroGap.nonneg {H l : ℝ} (h : MicroGap H l) : 0 ≤ H-l := by
  obtain ⟨k, hk⟩ := h
  rw [hk]
  exact mul_nonneg (Nat.cast_nonneg k) micro_pos.le

lemma three_micro_le_lossD (H l : ℝ) (h : MicroGap H l) : 3*micro ≤ lossD H l := by
  have hz : (0:ℝ) ≤ (Int.ceil ((H-l)/(3*micro)) : ℤ) :=
    (div_nonneg h.nonneg (mul_pos (by norm_num) micro_pos).le).trans (Int.le_ceil _)
  have hp : 0 ≤ micro * (Int.ceil ((H-l)/(3*micro)) : ℤ) :=
    mul_nonneg micro_pos.le hz
  unfold lossD
  linarith

lemma lossD_nonneg (H l : ℝ) (h : MicroGap H l) : 0 ≤ lossD H l :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) micro_pos.le).trans (three_micro_le_lossD H l h)

lemma gap_le_three_lossD (H l : ℝ) : H-l ≤ 3*lossD H l := by
  have hz := Int.le_ceil ((H-l)/(3*micro))
  have hm : 0 ≤ 3*micro := mul_nonneg (by norm_num) micro_pos.le
  have hu := mul_le_mul_of_nonneg_left hz hm
  calc
    H-l = (3*micro)*((H-l)/(3*micro)) := by field_simp [micro_ne]
    _ ≤ (3*micro)*(Int.ceil ((H-l)/(3*micro)) : ℤ) := hu
    _ ≤ 3*lossD H l := by
      unfold lossD
      nlinarith [micro_pos]

lemma lossD_upper (H l : ℝ) : lossD H l ≤ (H-l)/3+4*micro := by
  have hz := (Int.ceil_lt_add_one ((H-l)/(3*micro))).le
  have hu := mul_le_mul_of_nonneg_left hz micro_pos.le
  have hid : micro*((H-l)/(3*micro)) = (H-l)/3 := by
    field_simp [micro_ne]
  calc
    lossD H l = micro*(Int.ceil ((H-l)/(3*micro)) : ℤ)+3*micro := by
      unfold lossD
      ring
    _ ≤ micro*((H-l)/(3*micro)+1)+3*micro := by linarith [hu]
    _ = (H-l)/3+4*micro := by rw [mul_add, hid]; ring

lemma gap_le_two_lossE (H l : ℝ) : H-l ≤ 2*lossE H l := by
  have hz := Int.le_ceil ((H-l)/(2*micro))
  have hm : 0 ≤ 2*micro := mul_nonneg (by norm_num) micro_pos.le
  have hu := mul_le_mul_of_nonneg_left hz hm
  calc
    H-l = (2*micro)*((H-l)/(2*micro)) := by field_simp [micro_ne]
    _ ≤ (2*micro)*(Int.ceil ((H-l)/(2*micro)) : ℤ) := hu
    _ ≤ 2*lossE H l := by
      unfold lossE
      nlinarith [micro_pos]

lemma lossE_upper (H l : ℝ) : lossE H l ≤ (H-l)/2+4*micro := by
  have hz := (Int.ceil_lt_add_one ((H-l)/(2*micro))).le
  have hu := mul_le_mul_of_nonneg_left hz micro_pos.le
  have hid : micro*((H-l)/(2*micro)) = (H-l)/2 := by
    field_simp [micro_ne]
  calc
    lossE H l = micro*(Int.ceil ((H-l)/(2*micro)) : ℤ)+3*micro := by
      unfold lossE
      ring
    _ ≤ micro*((H-l)/(2*micro)+1)+3*micro := by linarith [hu]
    _ = (H-l)/2+4*micro := by rw [mul_add, hid]; ring

lemma lossD_le_lossE (H l : ℝ) (h : MicroGap H l) : lossD H l ≤ lossE H l := by
  have hz : (H-l)/(3*micro) ≤ (H-l)/(2*micro) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) micro_pos) (mul_pos (by norm_num) micro_pos)]
    nlinarith [mul_nonneg h.nonneg micro_pos.le]
  have hc := Int.ceil_mono hz
  have hcR : (Int.ceil ((H-l)/(3*micro)) : ℝ) ≤
      (Int.ceil ((H-l)/(2*micro)) : ℝ) := by exact_mod_cast hc
  have hu := mul_le_mul_of_nonneg_left hcR micro_pos.le
  unfold lossD lossE
  linarith

lemma lossE_le_lossF (H l : ℝ) (h : MicroGap H l) : lossE H l ≤ lossF H l := by
  obtain ⟨k, hk⟩ := h
  rcases k with _ | k
  · have hg : H-l = 0 := by simpa using hk
    norm_num [lossE, lossF, micro, hg]
  · rcases k with _ | k
    · have hg : H-l = micro := by simpa using hk
      norm_num [lossE, lossF, micro, hg]
    · have hk2 : (2:ℝ) ≤ (Nat.succ (Nat.succ k) : ℕ) := by exact_mod_cast (Nat.le_add_left 2 k)
      have hg : 2*micro ≤ H-l := by
        rw [hk]
        push_cast at hk2 ⊢
        nlinarith [micro_pos]
      have he := lossE_upper H l
      unfold lossF
      linarith

lemma gate_relax {Q : Root} {H A d e : ℝ}
    (hg : Gate Q H A d) (hde : d ≤ e) : Gate Q H A e := by
  intro p hp hpe
  exact hg p hp (hde.trans_lt hpe)

theorem window_of_gate (M : Physical) {H A l : ℝ}
    (hg : MicroGap H l) (hlow : 0.499986 ≤ l) (hql : l ≤ M.q)
    (hH : 0.524960 ≤ H) (hA : A ≤ 0.423)
    (hGate : Gate M.root H A 0.000003) :
    Window M.root H A (lossD H l) (lossE H l) := by
  have hq : l ≤ mass M.root := by rwa [Physical.mass_root]
  refine ⟨gate_relax hGate ((by norm_num [micro] : (0.000003:ℝ) ≤ 3*micro).trans
      (three_micro_le_lossD H l hg)),
    M.root_nonneg, hlow.trans hq, hH, hA, ?_, ?_, lossD_nonneg H l hg, lossD_le_lossE H l hg⟩
  · linarith [gap_le_three_lossD H l]
  · linarith [gap_le_two_lossE H l]

structure BVRetreat (l q : ℝ) : Prop where
  low : l < 0.499986
  qlow : q < 0.499990
  margin : 0.000010 < 0.5-q
  eta : (0:ℝ) < 1/8

theorem bv_retreat {l q : ℝ} (hl : l < 0.499986) (hqu : q ≤ l+4*micro) :
    BVRetreat l q := by
  refine ⟨hl, ?_, ?_, by norm_num⟩ <;> norm_num [micro] at * <;> linarith

end PrimeGap37.ExtT
