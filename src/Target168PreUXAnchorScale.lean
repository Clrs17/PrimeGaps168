import Target168PreUXAnchors
import Target168PreUXEdges

/-! target168_last_solution.md §§1–3. Integer consequences of the
actual lower representatives. The ratio bounds absorb the coarse
cells before testing a fine-grid backfill. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open SwitchStopping
variable {x R P u v w d : ℕ} {a : ℝ}

theorem rep_rel (hR : 4 ≤ R) (hu : u ∈ Icc 1 (2*x)) :
    (u:ℝ) ≤ 2*rep R x u := by
  have he := (bin_rel hR (rep_bounds R hu).2.2.symm).2
  have h4 : (4:ℝ) ≤ R := by exact_mod_cast hR
  have ht := div_le_one_of_le₀ (by linarith : (2:ℝ) ≤ R) (Nat.cast_nonneg R)
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

theorem rep_product (hR : 4 ≤ R) (hu : u ∈ Icc 1 (2*x)) (hv : v ∈ Icc 1 (2*x)) :
    (u:ℝ)*v ≤ 4*((rep R x u:ℝ)*rep R x v) := by
  refine (mul_le_mul (rep_rel hR hu) (rep_rel hR hv) (Nat.cast_nonneg _)
    (by positivity)).trans_eq ?_
  ring

theorem anchor_rel (hR : 4 ≤ R) (hp : P ∈ Icc 1 (2*x)) (hv : v ∈ Icc 1 (2*x)) (w : ℕ) :
    (P:ℝ)*v ≤ 4*anchor R x P v w := by
  refine (rep_product hR hp hv).trans ?_
  rw [anchor]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (Nat.cast_nonneg _)) (by norm_num)

theorem complete_pair (hx : 0 < x) (hm : x ≤ P*(u*v*w)) (hw : (P:ℝ)*w < (x:ℝ)^a) :
    (x:ℝ)^(1-a) < (u:ℝ)*v := by
  have hx0 : (0:ℝ) < x := by exact_mod_cast hx
  have h1 : (x:ℝ) ≤ (P:ℝ)*(u*v*w) := by exact_mod_cast hm
  have h2 : (x:ℝ) ≤ (u:ℝ)*v*((P:ℝ)*w) := h1.trans_eq (by ring)
  have hu : (0:ℝ) < (u:ℝ)*v := lt_of_not_ge fun he =>
    (hx0.trans_le h2).not_ge (mul_nonpos_of_nonpos_of_nonneg he (by positivity))
  rw [Real.rpow_sub hx0,Real.rpow_one,div_lt_iff₀ (by positivity)]
  exact h2.trans_lt (mul_lt_mul_of_pos_left hw hu)

theorem free_length (hx : 0 < x) (hR : 4 ≤ R) (hp : P ∈ Icc 1 (2*x))
    (hv : v ∈ Icc 1 (2*x)) (hw : w ∈ Icc 1 (2*x))
    (hm : x ≤ P*(u*v*w)) (hv' : (P:ℝ)*v < (x:ℝ)^a) (hw' : (P:ℝ)*w < (x:ℝ)^a)
    (hd : d ∣ u) (hd' : (d:ℝ) < (x:ℝ)^a/anchor R x P v w) :
    (x:ℝ)^(1-2*a)/4 < ((u/d:ℕ):ℝ) := by
  have hx0 : (0:ℝ) < x := by exact_mod_cast hx
  have hJ := (anchor_range R hp hv hw hv' hw').1
  have hP : (1:ℝ) ≤ P := by exact_mod_cast (mem_Icc.mp hp).1
  have hpair := complete_pair hx hm hw'
  have hl := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) v) hP
  have h1 : (d:ℝ)*v ≤ 4*(x:ℝ)^a := calc
    _ ≤ (d:ℝ)*(4*anchor R x P v w) :=
      mul_le_mul_of_nonneg_left (hl.trans (anchor_rel hR hp hv w)) (Nat.cast_nonneg _)
    _ = 4*((d:ℝ)*anchor R x P v w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hJ).mp hd').le (by norm_num)
  have h2 : (x:ℝ)^(1-a) < ((u/d:ℕ):ℝ)*(4*(x:ℝ)^a) := by
    refine hpair.trans_le ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (u/d)))
    rw [←mul_assoc,←Nat.cast_mul (u/d) d,Nat.div_mul_cancel hd]
  rw [show 1-2*a = (1-a)-a by ring,Real.rpow_sub hx0,div_div]
  rw [mul_comm ((x:ℝ)^a) 4]
  exact (div_lt_iff₀ (by positivity)).mpr h2

theorem axis_cap {U : ℕ} (h : U ∈ Icc 1 (2*x)) {d : ℕ} (hd : d ∣ U) :
    U/d ∈ Icc 1 (2*x) := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp h
  exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hd) (Nat.pos_of_dvd_of_pos hd h1),
    (Nat.div_le_self U d).trans h2⟩

#print axioms rep_product
#print axioms anchor_rel
#print axioms complete_pair
#print axioms free_length
end PrimeGap37.PreUX
