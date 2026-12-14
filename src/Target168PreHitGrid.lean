import Target168PreHitTriple
import Target168PreUXMass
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

variable {j k t y z : ℕ} {V : Finset ℕ}

def pairs (x R : ℕ) (V : Finset ℕ) : Finset (ℕ × ℕ) :=
  (range (cap R x) ×ˢ range (cap R x)).filter fun c =>
    ∃ d ∈ slab R x c.1, ∃ t ∈ slab R x c.2, d*t ∈ V

def near (_x R : ℕ) (V : Finset ℕ) (n : ℕ) : Prop :=
  n ∉ V ∧ ∃ v ∈ V, (v:ℝ) ≤ (1+44/(R:ℝ))*n ∧ (n:ℝ) ≤ (1+44/(R:ℝ))*v

def spread (x R : ℕ) (V : Finset ℕ) (Z B : ℝ) (m : ℕ) :=
  ∑ p ∈ cells Z R, ∑ c ∈ pairs x R V,
    PreUX.box R x (frozenHead start Z B R p) (frozenAfter Z R p) c m

theorem self_pair (hy : y ∈ Icc 1 (2*x)) (hz : z ∈ Icc 1 (2*x)) (h : y*z ∈ V) :
    (bin R y,bin R z) ∈ pairs x R V :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_cap R hy,mem_cap R hz⟩,
    y,mem_filter.mpr ⟨hy,rfl⟩,z,mem_filter.mpr ⟨hz,rfl⟩,h⟩

theorem pair_witness (hR : 4 ≤ R)
    (h : (bin R y,bin R z) ∈ pairs x R V) (ho : y*z ∉ V) : near x R V (y*z) := by
  obtain ⟨d,hd,t,ht,hv⟩ := (mem_filter.mp h).2
  have h1 : bin R d = bin R y := (mem_filter.mp hd).2
  have h2 : bin R t = bin R z := (mem_filter.mp ht).2
  have h3 := product_rel hR h1 h2 (show y*z ≤ 2*(y*z) by omega)
  have h4 := product_rel hR h1.symm h2.symm (show d*t ≤ 2*(d*t) by omega)
  have h5 : 12/(R:ℝ) ≤ 44/R := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  exact ⟨ho,d*t,hv,by linarith [(abs_le.mp h3).2,
    mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α:=ℝ) (y*z))],
    by linarith [(abs_le.mp h4).2,mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α:=ℝ) (d*t))]⟩

theorem spread_exact (hR : 4 ≤ R) (hm : m ∈ Icc 1 (2*x)) (hc : ¬near x R V m) :
    spread x R V ((x:ℝ)^l) ((x:ℝ)^a/J) m =
      if m ∈ V then hit x R a l J m else 0 := by
  simp only [spread,hit,PreUX.box,conv]
  split
  next h =>
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    have h₁ := mem_Icc.mp hm
    have h₂ : d ∈ Icc 1 (2*x) := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd h₁.1 (Nat.mem_divisors.mp hd).1).trans h₁.2⟩
    have h₃ := axis_cap hm (Nat.mem_divisors.mp hd).1
    rw [own_sum h₂ h₃]
    exact ite_eq_left (self_pair h₂ h₃ (by rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]))
  next h =>
    refine sum_eq_zero fun p _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun d hd => ?_
    have h₁ := mem_Icc.mp hm
    have h₂ : d ∈ Icc 1 (2*x) := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd h₁.1 (Nat.mem_divisors.mp hd).1).trans h₁.2⟩
    have h₃ := axis_cap hm (Nat.mem_divisors.mp hd).1
    rw [own_sum h₂ h₃]
    refine ite_eq_right fun hp => hc ?_
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    exact he ▸ pair_witness hR hp (by rwa [he])

#print axioms self_pair
#print axioms pair_witness
#print axioms spread_exact
end PrimeGap37.PreHit
end
