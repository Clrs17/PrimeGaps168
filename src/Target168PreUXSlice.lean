import Target168PreUXMarkJoint
import Target168PreUXSW

/-! A literal prime window for each cofactor. In particular this
works for a marked prime without imposing coprimality with its quotient. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreU (primeInterval HasWindows)
variable {x R c n p q u : ℕ} {V : Finset ℕ}

def portion (V : Finset ℕ) (x R c n : ℕ) := V.filter fun p => n*p ∈ slab R x c
def portions (V : Finset ℕ) (x R c : ℕ) :=
  (Icc 1 (2*x)).filter fun n => (portion V x R c n).Nonempty

theorem slab_between (h : p ∈ slab R x c) (g : q ∈ slab R x c)
    (ha : p ≤ u) (hb : u ≤ q) : u ∈ slab R x c := by
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  obtain ⟨g1,g2⟩ := mem_filter.mp g
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h1).1.trans ha,
    hb.trans (mem_Icc.mp g1).2⟩,le_antisymm ((bin_mono R hb).trans_eq g2)
      (h2.ge.trans (bin_mono R ha))⟩

theorem portion_ends (hV : Set.OrdConnected (V : Set ℕ))
    (h : n ∈ portions V x R c) :
    lo (portion V x R c n) ∈ portion V x R c n ∧
    hi (portion V x R c n) ∈ portion V x R c n ∧
    Icc (lo (portion V x R c n)) (hi (portion V x R c n)) = portion V x R c n := by
  have hn := (mem_filter.mp h).2
  rw [lo,hi,dite_eq_left hn,dite_eq_left hn]
  have hl := min'_mem _ hn
  have hu := max'_mem _ hn
  obtain ⟨a,b⟩ := mem_filter.mp hl
  obtain ⟨d,e⟩ := mem_filter.mp hu
  refine ⟨hl,hu,Subset.antisymm ?_ (fun p hp => mem_Icc.mpr
    ⟨min'_le _ _ hp,le_max' _ _ hp⟩)⟩
  intro p hp
  obtain ⟨hp1,hp2⟩ := mem_Icc.mp hp
  exact mem_filter.mpr ⟨hV.out a d ⟨hp1,hp2⟩,slab_between b e (Nat.mul_le_mul_left n hp1)
    (Nat.mul_le_mul_left n hp2)⟩

theorem attach_windows_sum (hV : Set.OrdConnected (V : Set ℕ))
    (hp : ∀ p ∈ V, 0 < p) (W : ℕ → ℝ) (x R c : ℕ) :
    side (attachP (V.filter Nat.Prime) W) R x c =
      ∑ n ∈ portions V x R c, primeInterval n
        (lo (portion V x R c n)) (hi (portion V x R c n)) (W n) := by
  have hr :
      (∑ n ∈ portions V x R c, primeInterval n
        (lo (portion V x R c n)) (hi (portion V x R c n)) (W n)) =
      ∑ n ∈ Icc 1 (2*x), ∑ p ∈ V,
        if n*p ∈ slab R x c then
          Finsupp.single (n*p) (if p.Prime then (W n:ℂ) else 0) else 0 := by
    rw [portions,sum_filter]
    refine sum_congr rfl fun n hn => ?_
    rw [←sum_filter]
    split
    next he =>
      rw [primeInterval,(portion_ends hV (mem_filter.mpr ⟨hn,he⟩)).2.2]
      rfl
    next he =>
      change 0 = ∑ p ∈ portion V x R c n,
        Finsupp.single (n*p) (if p.Prime then (W n:ℂ) else 0)
      rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
  rw [hr,sum_comm]
  ext z
  simp only [Finsupp.finsetSum_apply,side_val,axis,attachP,sum_filter,Complex.ofReal_sum,
    apply_ite,Complex.ofReal_zero]
  by_cases hz : z ∈ slab R x c
  · rw [ite_eq_left hz]
    refine sum_congr rfl fun p hp' => ?_
    have hp0 := hp p hp'
    have hz' := mem_Icc.mp (mem_filter.mp hz).1
    by_cases hd : p ∣ z
    · have hu : z/p ∈ Icc 1 (2*x) := mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hz'.1 hd) hp0,(Nat.div_le_self z p).trans hz'.2⟩
      rw [sum_eq_single_of_mem _ hu]
      · by_cases hpr : p.Prime <;> simp [Nat.div_mul_cancel hd,hz,hd,hpr]
      intro n _ hn
      have hh : n*p ≠ z := fun h => hn (by rw [←h,Nat.mul_div_cancel _ hp0])
      by_cases ht : n*p ∈ slab R x c <;> by_cases hpr : p.Prime <;>
        simp [ht,hpr ,hh]
    have hh (n : ℕ) : n*p ≠ z := fun h => hd (h ▸ dvd_mul_left _ _)
    simp only [hd,↓reduceIte,ite_self]
    symm
    refine sum_eq_zero fun n _ => ?_
    by_cases ht : n*p ∈ slab R x c <;> by_cases hpr : p.Prime <;>
      simp [ht,hpr ,hh]
  rw [ite_eq_right hz]
  symm
  refine sum_eq_zero fun p _ => sum_eq_zero fun n _ => ?_
  by_cases ht : n*p ∈ slab R x c
  · have he : n*p ≠ z := fun he => hz (he ▸ ht)
    by_cases hpr : p.Prime <;> simp [ht,hpr ,he]
  simp [ht]

#print axioms portion_ends
#print axioms attach_windows_sum
end PrimeGap37.PreUX
