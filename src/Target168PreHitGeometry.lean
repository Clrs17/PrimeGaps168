import Target168PreHitUnit
import Target168PreUXTriGrid
/-! Tricolour first crossings, last_solution §§1,5. The scalar
coefficient at 1 selects the unmodified stopping identity of UX.
The whole remaining colour is retained on its original side. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree SwitchStopping
open ExtQ (factorProduct)
set_option maxHeartbeats 1600000
variable {x w d p m R : ℕ} {a l J B Z : ℝ}

open PreX (exceptional)
open GateAuditCenter (Test)
open Helmert.Box (Owner)
variable {A u v : ℕ} {T : Test} {i : Owner} {s : TriKey}

theorem strong_connected (A x b : ℕ) :
    Set.OrdConnected (strongSlab A x b : Set ℕ) := by
  constructor
  intro m hm n hn d hd
  exact mem_filter.mpr ⟨slab_between (mem_filter.mp hm).1 (mem_filter.mp hn).1 hd.1 hd.2,
    (mem_filter.mp hm).2.trans_le hd.1⟩

theorem strong_free {P b t : ℕ} (hx : 1 < x) (hA : 4 ≤ A) (ha : a ≤ 0.44858)
    (hx8 : (8:ℝ) ≤ (x:ℝ)^(0.05:ℝ))
    (hp : P ∈ Icc 1 (2*x)) (hv : v ∈ Icc 1 (2*x)) (hw : w ∈ Icc 1 (2*x))
    (hu : u ∈ strongSlab A x b) (hm : x ≤ P*(u*v*w))
    (hv' : (P:ℝ)*v < (x:ℝ)^a) (hw' : (P:ℝ)*w < (x:ℝ)^a)
    (ht : t ∈ strongSlab A x b)
    (hd : d ∈ parts x a l (anchor A x P v w) t) :
    (x:ℝ)^(0.05:ℝ) ≤ ((t/d:ℕ):ℝ) := by
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  have hJ := (anchor_range A hp hv hw hv' hw').1
  have hP : (1:ℝ) ≤ P := by exact_mod_cast (mem_Icc.mp hp).1
  have hdt := (mem_filter.mp hd).2
  have hd' := (mem_filter.mp (mem_filter.mp hd).1).2
  have h1 : (d:ℝ)*v ≤ 4*(x:ℝ)^a := calc
    _ ≤ (d:ℝ)*(4*anchor A x P v w) :=
      mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (Nat.cast_nonneg _) hP).trans
        (anchor_rel hA hp hv w)) (Nat.cast_nonneg _)
    _ = 4*((d:ℝ)*anchor A x P v w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hJ).mp hd').le (by norm_num)
  have h2 : (u:ℝ) ≤ 2*t := by
    have hbin := bin_rel hA ((mem_filter.mp (mem_filter.mp hu).1).2.trans
      (mem_filter.mp (mem_filter.mp ht).1).2.symm)
    have h4 : (4:ℝ) ≤ A := by exact_mod_cast hA
    have h2 : 2/(A:ℝ) ≤ 1 := (div_le_one (by linarith : (0:ℝ) < A)).mpr (by linarith)
    linarith [hbin.2,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) t)]
  have h3 : (x:ℝ)^(1-a) < ((t/d:ℕ):ℝ)*(8*(x:ℝ)^a) := by
    refine (complete_pair (by omega) hm hw').trans_le
      ((mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg v)).trans ?_)
    have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) (t/d))
    rw [←mul_assoc,←Nat.cast_mul (t/d) d,Nat.div_mul_cancel hdt] at h4
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 8*(x:ℝ)^a)
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hx8 (by positivity : 0 ≤ (x:ℝ)^a)) (by positivity)) ?_
  rw [←Real.rpow_add hx0,←Real.rpow_add hx0]
  exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : 0.05+(0.05+a) ≤ 1-a)).trans h3.le

#print axioms strong_connected
#print axioms strong_free
end PrimeGap37.PreHit
end
