import Target168PreUXCost

/-! Non-smooth bilinear boxes of target168_rough_inverse.md §§4–6.
Use only cells meeting the original shifted interval, including both
endpoints. The cell selection and each integer coefficient precede
the colour and the modulus. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert ExtY
open Helmert.Box (Owner)
variable {R x m y z b c : ℕ} {i : Owner} {F G : ℕ → ℝ}

def cap (R x : ℕ) : ℕ := R+2+⌊(R:ℝ)*Real.log (2*(x:ℝ))⌋₊
def slab (R x b : ℕ) : Finset ℕ :=
  (Icc 1 (2*x)).filter fun n => bin R n = b
def axis (F : ℕ → ℝ) (R x b d : ℕ) : ℝ :=
  if d ∈ slab R x b then F d else 0
def side (F : ℕ → ℝ) (R x b : ℕ) : ℕ →₀ ℂ :=
  Finsupp.onFinset (slab R x b) (fun d => (axis F R x b d:ℂ))
    (fun n hn => by by_contra h; simp [axis,h] at hn)
def activeCell (i : Owner) (R x : ℕ) (F : ℕ → ℝ) (u : ℕ × ℕ) : Prop :=
  ∃ y ∈ slab R x u.1, ∃ z ∈ slab R x u.2, y*z ∈ interval i x ∧ F y ≠ 0
def boxes (i : Owner) (R x : ℕ) (F : ℕ → ℝ) : Finset (ℕ × ℕ) :=
  ((range (cap R x)) ×ˢ (range (cap R x))).filter (activeCell i R x F)
def box (R x : ℕ) (F G : ℕ → ℝ) (u : ℕ × ℕ) : ℕ → ℝ :=
  conv (axis F R x u.1) (axis G R x u.2)

theorem box_count (i : Owner) (R x : ℕ) (F : ℕ → ℝ) :
    (boxes i R x F).card ≤ cap R x ^ 2 := by
  exact (card_le_card (filter_subset _ _)).trans_eq (by rw [card_product,card_range,sq])

theorem mem_cap (R : ℕ) (h : m ∈ Icc 1 (2*x)) : bin R m ∈ range (cap R x) := by
  obtain ⟨hm,hh⟩ := mem_Icc.mp h
  have hL : Real.log m ≤ Real.log (2*(x:ℝ)) :=
    Real.log_le_log (by exact_mod_cast hm : (0:ℝ) < m) (by exact_mod_cast hh)
  have hu := Nat.floor_mono (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg R))
  rw [mem_range,bin,cap]
  split <;> omega

theorem side_val (F : ℕ → ℝ) (R x b d : ℕ) :
    side F R x b d = (axis F R x b d : ℂ) := Finsupp.onFinset_apply

theorem side_support (h : y ∈ (side F R x b).support) : y ∈ slab R x b :=
  Finsupp.support_onFinset_subset h

theorem box_conv (F G : ℕ → ℝ) (R x : ℕ) (u : ℕ × ℕ) (hm : 0 < m) :
    finiteConvolution (side F R x u.1) (side G R x u.2) m = (box R x F G u m:ℂ) := by
  rw [finite_apply _ _ hm,box,conv,Complex.ofReal_sum]
  exact sum_congr rfl fun d _ => by rw [side_val,side_val,Complex.ofReal_mul]

theorem own_sum {U : Finset (ℕ × ℕ)} (hy : y ∈ Icc 1 (2*x)) (hz : z ∈ Icc 1 (2*x)) :
    (∑ u ∈ U, axis F R x u.1 y * axis G R x u.2 z) =
      if (bin R y,bin R z) ∈ U then F y*G z else 0 := by
  have he (u : ℕ × ℕ) :
      axis F R x u.1 y * axis G R x u.2 z =
        if (bin R y,bin R z) = u then F y * G z else 0 := by
    rcases u with ⟨b,c⟩
    by_cases h1 : bin R y = b <;> by_cases h2 : bin R z = c <;>
      simp [axis,slab,hy,hz,h1,h2]
  simp_rw [he]
  rw [sum_ite_eq]

theorem window_bounds (hm : m ∈ interval i x) (hx : 168 ≤ x) :
    x ≤ m ∧ m ≤ 2*x := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  have ht := Local.shift_bound i
  omega

theorem box_sum_inside (F G : ℕ → ℝ) (R : ℕ) (hx : 168 ≤ x) (hm : m ∈ interval i x) :
    (∑ u ∈ boxes i R x F, box R x F G u m) = conv F G m := by
  obtain ⟨hl,hh⟩ := window_bounds hm hx
  have hm0 : 0 < m := by omega
  unfold box conv
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have h1 := Nat.pos_of_mem_divisors hd
  have h2 := Nat.le_of_dvd hm0 (Nat.mem_divisors.mp hd).1
  have hm' := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hd' := Nat.div_pos h2 h1
  have hy := mem_Icc.mpr (show 1 ≤ d ∧ d ≤ 2*x from ⟨h1,h2.trans hh⟩)
  have hz := mem_Icc.mpr (show 1 ≤ m/d ∧ m/d ≤ 2*x from
    ⟨hd',(Nat.div_le_self _ _).trans hh⟩)
  rw [own_sum hy hz]
  by_cases hn : F d = 0
  · simp [hn]
  apply ite_eq_left
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_cap R hy,mem_cap R hz⟩,
    d,mem_filter.mpr ⟨hy,rfl⟩,m/d,mem_filter.mpr ⟨hz,rfl⟩,by rwa [hm'],hn⟩

#print axioms box_count
#print axioms box_conv
#print axioms box_sum_inside
end PrimeGap37.PreUX
