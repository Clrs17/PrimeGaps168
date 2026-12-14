import Target168PeriodFrontOuterSort

/-! target168_periodfront_outer.md §14. Two exact row disintegrations
of the actual positive square. The short coefficients never enter
the second vector. -/
noncomputable section
open Finset
open scoped SchwartzMap Classical
namespace PrimeGap37.PeriodFront.Outer
open Opening

abbrev Label := ℕ × ℕ × ℕ

def panel (S : Finset Member) {G : ℕ} (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (d : Label) :=
  (entries S).filter (fun t => outside dual V t = d ∧ colour χ t ≠ 0)

def rows (S : Finset Member) {G : ℕ} (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (d : Label) :=
  (panel S χ dual V d).image (row dual V)

def cells (S : Finset Member) {G : ℕ} (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (d y : Label) :=
  (panel S χ dual V d).filter (fun t => row dual V t=y)

def visible (d y : Label) (i j n : ℕ) (ℓ : ℤ) :=
  n%d.1 ∈ lines d.1 y.1 i j ℓ

def vector (β : ℕ →₀ ℂ) (d y : Label) (i j n : ℕ) (ℓ : ℤ) :=
  if visible d y i j n ℓ then pair β n y.1 ℓ else 0

def signal (S : Finset Member) {G : ℕ} (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (d y : Label) (z : Member → ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j n : ℕ) (ℓ : ℤ) :=
  if visible d y i j n ℓ then
    ∑ t ∈ cells S χ dual V d y, colour χ t *
      (legWeight z t * stripe G A M ψ a i j t n ℓ)
  else 0

def front (S : Finset Member) {G : ℕ} (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (d : Label) (β : ℕ →₀ ℂ) (z : Member → ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) (ℓ : ℤ) :=
  ∑ y ∈ rows S χ dual V d, ∑ n ∈ β.support, vector β d y i j n ℓ *
    signal S χ dual V d y z A M ψ a i j n ℓ

variable {G : ℕ} {S : Finset Member} {χ : Palette G}
  {dual : Bool} {V : Member → ℕ} {d y : Label} {t : Entry}

theorem mem_cells :
    t ∈ cells S χ dual V d y ↔ t ∈ entries S ∧
      outside dual V t=d ∧ colour χ t≠0 ∧ row dual V t=y := by
  simp only [cells,panel,mem_filter,and_assoc]

theorem cells_inj (h : Held V S G) :
    Set.InjOn (column dual V) (cells S χ dual V d y : Set Entry) := by
  intro t ht u hu he
  obtain ⟨ht₁,ht₂,ht₃,ht₄⟩ := mem_cells.mp ht
  obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := mem_cells.mp hu
  exact h.distinct ht₁ hu₁ ht₃ hu₃ (ht₂.trans hu₂.symm) (ht₄.trans hu₄.symm) he

theorem front_eq (S : Finset Member) (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (d : Label) (β : ℕ →₀ ℂ) (z : Member → ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) (ℓ : ℤ) :
    front S χ dual V d β z A M ψ a i j ℓ =
      ∑ t ∈ panel S χ dual V d, colour χ t * moved G β z A M ψ a i j t ℓ := by
  have h : ∀ t ∈ panel S χ dual V d, row dual V t ∈ rows S χ dual V d :=
    fun _ ht => mem_image_of_mem _ ht
  rw [front,←sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun y _ => ?_
  change _ = ∑ t ∈ cells S χ dual V d y, _
  simp only [moved,mul_sum]
  rw [sum_comm (s:=cells S χ dual V d y)]
  refine sum_congr rfl fun n _ => ?_
  have eq (t : Entry) (ht : t ∈ cells S χ dual V d y) :
      cross t = d.1 ∧ t.1.2 = y.1 := by
    obtain ⟨_,hd,_,hy⟩ := mem_cells.mp ht
    exact ⟨congrArg Prod.fst hd,congrArg Prod.fst hy⟩
  unfold signal vector visible
  split
  next hv =>
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [(eq t ht).1,(eq t ht).2,ite_eq_left hv,mul_left_comm]
  next hv =>
    rw [zero_mul]
    symm
    refine sum_eq_zero fun t ht => ?_
    rw [(eq t ht).1,(eq t ht).2,ite_eq_right hv,mul_zero]

theorem panels_eq (S : Finset Member) (χ : Palette G)
    (dual : Bool) (V : Member → ℕ) (β : ℕ →₀ ℂ) (z : Member → ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) (ℓ : ℤ) :
    (∑ d ∈ (entries S).image (outside dual V), front S χ dual V d β z A M ψ a i j ℓ) =
      ∑ t ∈ entries S, colour χ t * moved G β z A M ψ a i j t ℓ := by
  have h : ∀ t ∈ entries S, outside dual V t ∈ (entries S).image (outside dual V) :=
    fun _ ht => mem_image_of_mem _ ht
  rw [←sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun d _ => ?_
  rw [front_eq]
  refine sum_subset (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,
    (mem_filter.mp ht).2.1⟩) ?_
  intro t ht hs
  have hz : colour χ t=0 := by
    by_contra hu
    exact hs (mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,hu⟩)
  rw [hz,zero_mul]

#print axioms mem_cells
#print axioms cells_inj
#print axioms front_eq
#print axioms panels_eq
end PrimeGap37.PeriodFront.Outer
