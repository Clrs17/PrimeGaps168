import Target168PreRowsBox
/-! Song--Yue 80:1638. Algebraic form of the disjoint-triangle argument:
the determinant divided by the two scaled radii is the projective separation.
Use one sign of the numerator at a time and a positive denominator. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
variable {ι : Type*} {H B : ℝ} {m : ℕ}
set_option maxHeartbeats 2000000

def proj (H B : ℝ) (m n d : ℕ) :=
  4*H*B/m * (B*n/(B*n + H*d))

theorem proj_upper (hH : 0 < H) (hB : 0 < B) {n d : ℕ} (hd : 0 < d) :
    proj H B m n d ≤ 4*H*B/m := by
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem proj_gap (hH : 0 < H) (hB : 0 < B) (hm : 0 < m)
    {n d n' d' : ℕ} (hd : 0 < d) (hd' : 0 < d')
    (hnH : (n:ℝ) ≤ H) (hnH' : (n':ℝ) ≤ H)
    (hdB : (d:ℝ) ≤ B) (hdB' : (d':ℝ) ≤ B)
    (hc : Nat.ModEq m (n*d') (n'*d)) (hlt : n*d' < n'*d) :
    proj H B m n d + 1 ≤ proj H B m n' d' := by
  have h1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp hc)
  have h2 : (m:ℝ) + n*d' ≤ (n':ℝ)*d := by
    exact_mod_cast (show m + n*d' ≤ n'*d by omega)
  have h3 : B*n + H*d ≤ 2*(H*B) := by
    calc
      _ ≤ B*H + H*B := by gcongr
      _ = _ := by ring
  have h4 : B*n' + H*d' ≤ 2*(H*B) := by
    calc
      _ ≤ B*H + H*B := by gcongr
      _ = _ := by ring
  have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
  unfold proj
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(H*B)^2 by positivity),
    mul_le_mul_of_nonneg_left h5 (show 0 ≤ (m:ℝ) by positivity)]

theorem direction_card (I : Finset ι) (n d : ι → ℕ)
    (hH : 0 < H) (hB : 0 < B) (hm : 0 < m)
    (hd : ∀ i ∈ I, 0 < d i) (hnH : ∀ i ∈ I, (n i:ℝ) ≤ H)
    (hdB : ∀ i ∈ I, (d i:ℝ) ≤ B)
    (hc : ∀ i ∈ I, ∀ j ∈ I, Nat.ModEq m (n i*d j) (n j*d i))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, n i*d j = n j*d i → i = j) :
    (I.card:ℝ) ≤ 1 + 4*H*B/m := by
  let code := fun i => ⌊proj H B m (n i) (d i)⌋₊
  have mono : ∀ i ∈ I, ∀ j ∈ I, n i*d j < n j*d i → code i < code j := by
    intro i hi j hj hij
    have hu := proj_gap hH hB hm (hd i hi) (hd j hj) (hnH i hi) (hnH j hj)
      (hdB i hi) (hdB j hj) (hc i hi j hj) hij
    have hp : 0 ≤ proj H B m (n i) (d i) := by unfold proj; positivity
    have hf := Nat.floor_mono hu
    rw [Nat.floor_add_one hp] at hf
    exact hf
  have h : I.card ≤ (Iic ⌊4*H*B/m⌋₊).card := by
    apply card_le_card_of_injOn code
    · intro i hi
      exact mem_Iic.mpr (Nat.floor_mono (proj_upper hH hB (hd i hi)))
    · intro i hi j hj hcode
      rcases lt_trichotomy (n i*d j) (n j*d i) with hl | he | hg
      · exact ((mono i hi j hj hl).ne hcode).elim
      · exact hsep i hi j hj he
      · exact ((mono j hj i hi hg).ne hcode.symm).elim
  rw [Nat.card_Iic] at h
  calc
    (I.card:ℝ) ≤ (⌊4*H*B/m⌋₊:ℝ)+1 := by exact_mod_cast h
    _ ≤ _ := by rw [add_comm]; exact add_le_add_right (Nat.floor_le (by positivity)) _

end PrimeGap37.PreRegular
end

