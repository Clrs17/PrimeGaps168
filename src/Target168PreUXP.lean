import Target168PreUXDivisors

/-! target168_rough_inverse.md §2. Collect the full marked product into
one integer divisor. Reinsert the second marked prime by erasing it from
that divisor, with the same signed difference. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open GateAuditCenter (Test)
open ExtP
open ExtQ (factorProduct cofactor)
variable {x m p : ℕ} {D : Finset ℕ}

def pPhi (x b : ℕ) : ℝ := if Phi x b then 1 else 0

def fineOnly (x : ℕ) (D : Finset ℕ) : Prop :=
  ∀ p ∈ D, (0.089:ℝ) < wt x p ∧ wt x p < 0.2

def pOne (T : Test) (x d : ℕ) : ℝ :=
  if Squarefree d ∧ fineOnly x d.primeFactors ∧ mass x d.primeFactors < 0.4 then
    weight T x d.primeFactors else 0

def eligible (x : ℕ) (D : Finset ℕ) (p : ℕ) : Prop :=
  fineOnly x (D.erase p) ∧ (0.2:ℝ) ≤ wt x p ∧ wt x p + mass x (D.erase p) < 0.4

def pTwo (T : Test) (x d : ℕ) : ℝ :=
  if Squarefree d then ∑ p ∈ d.primeFactors,
    if eligible x d.primeFactors p then
      weight T x d.primeFactors - weight T x (d.primeFactors.erase p) else 0
    else 0

theorem disjoint_two (h : (D,p) ∈ twoMarks x m) : p ∉ D := by
  obtain ⟨_,⟨_,hf⟩,hp,_⟩ := mem_filter.mp h
  exact fun hh => (hf p hh).2.not_ge hp

theorem two_iff (hD : D ⊆ m.primeFactors) (hp : p ∈ D) :
    (D.erase p,p) ∈ twoMarks x m ↔ eligible x D p ∧ Phi x (cofactor m D) := by
  have hs : D.erase p ⊆ m.primeFactors := (erase_subset _ _).trans hD
  constructor
  · intro hh
    obtain ⟨_,⟨_,hf⟩,h1,h2,h3⟩ := mem_filter.mp hh
    refine ⟨⟨hf,h1,h2⟩,?_⟩
    change Phi x (m / labelProd (insert p (D.erase p))) at h3
    rw [insert_erase hp] at h3
    exact h3
  · rintro ⟨⟨hf,h1,h2⟩,h3⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hs,hD hp⟩,
      ⟨hs,hf⟩,h1,h2,?_⟩
    change Phi x (m / labelProd (insert p (D.erase p)))
    rw [insert_erase hp]
    exact h3

def marked (x m : ℕ) (D : Finset ℕ) :=
  D.filter fun p => (D.erase p,p) ∈ twoMarks x m

theorem collect_two (T : Test) (x m : ℕ) :
    (∑ z ∈ twoMarks x m, (weight T x (insert z.2 z.1) - weight T x z.1)) =
      ∑ D ∈ m.primeFactors.powerset, ∑ p ∈ marked x m D,
        (weight T x D - weight T x (D.erase p)) := by
  rw [sum_sigma' m.primeFactors.powerset (marked x m)
    (fun D p => weight T x D - weight T x (D.erase p))]
  symm
  refine sum_bij (fun z _ => (z.1.erase z.2,z.2)) ?_ ?_ ?_ ?_
  · exact fun _ h => (mem_filter.mp (mem_sigma.mp h).2).2
  · rintro ⟨D,p⟩ hd ⟨E,q⟩ he hs
    obtain ⟨h,rfl⟩ := Prod.mk.inj hs
    have hp : p ∈ D := (mem_filter.mp (mem_sigma.mp hd).2).1
    have hq : p ∈ E := (mem_filter.mp (mem_sigma.mp he).2).1
    have e : D=E := by
      rw [←insert_erase hp,h,insert_erase hq]
    subst E
    rfl
  · rintro ⟨D,p⟩ h
    have hn := disjoint_two h
    obtain ⟨hd,hp⟩ := mem_product.mp (mem_filter.mp h).1
    refine ⟨⟨insert p D,p⟩,mem_sigma.mpr ⟨mem_powerset.mpr (insert_subset hp (mem_powerset.mp hd)),
      mem_filter.mpr ⟨mem_insert_self _ _,?_⟩⟩,?_⟩ <;>
      simp only [erase_insert hn,h]
  · rintro ⟨D,p⟩ h
    have hp : p ∈ D := (mem_filter.mp (mem_sigma.mp h).2).1
    simp only [insert_erase hp]

theorem one_conv (T : Test) (hs : Squarefree m) :
    conv (pOne T x) (pPhi x) m = ∑ D ∈ oneMarks x m, weight T x D := by
  rw [conv_subsets hs,oneMarks,sum_filter]
  refine sum_congr rfl fun D hD => ?_
  have h := mem_powerset.mp hD
  have hs' := sq_div hs (ExtQ.factorProduct_dvd hs h)
  rw [pOne,ExtQ.factorProduct_primeFactors h,pPhi]
  have he : fineLabels x m D ↔ fineOnly x D := ⟨And.right,fun ht => ⟨h,ht⟩⟩
  have hE : cofactor m D = m / labelProd D := rfl
  simp only [hs',true_and,he,hE]
  by_cases ha : fineOnly x D <;> by_cases hb : mass x D < 0.4 <;>
    by_cases hc : Phi x (m / labelProd D) <;> simp [ha,hb,hc]

theorem two_conv (T : Test) (hs : Squarefree m) :
    conv (pTwo T x) (pPhi x) m =
    ∑ z ∈ twoMarks x m, (weight T x (insert z.2 z.1) - weight T x z.1) := by
  rw [conv_subsets hs,collect_two]
  refine sum_congr rfl fun D hD => ?_
  have h := mem_powerset.mp hD
  have hs' := sq_div hs (ExtQ.factorProduct_dvd hs h)
  rw [pTwo,ite_eq_left hs',ExtQ.factorProduct_primeFactors h,marked,sum_filter,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  simp only [two_iff h hp,pPhi]
  by_cases he : eligible x D p <;> by_cases hb : Phi x (cofactor m D) <;> simp [he,hb]

theorem one_admissible (hx : 1 < x) (hs : Squarefree m) (h : D ∈ oneMarks x m) :
    admissible x m := by
  obtain ⟨hD,⟨_,hf⟩,_,hq⟩ := mem_filter.mp h
  have hh := mem_powerset.mp hD
  refine ⟨hs,(strict_rough_iff hx).mpr ?_⟩
  intro p hp
  by_cases hd : p ∈ D
  · exact (hf p hd).1
  have h' := hq p (by rw [quotient_factors hs hh]; exact mem_sdiff.mpr ⟨hp,hd⟩)
  linarith

theorem two_admissible (hx : 1 < x) (hs : Squarefree m) (h : (D,p) ∈ twoMarks x m) :
    admissible x m := by
  obtain ⟨hm,⟨_,hf⟩,hp,_,hq⟩ := mem_filter.mp h
  obtain ⟨hD,hp'⟩ := mem_product.mp hm
  have hh := insert_subset hp' (mem_powerset.mp hD)
  refine ⟨hs,(strict_rough_iff hx).mpr ?_⟩
  intro q hq'
  by_cases hd : q ∈ insert p D
  · rcases mem_insert.mp hd with rfl|h'
    · exact lt_of_lt_of_le (by norm_num : (0.089:ℝ)<0.2) hp
    exact (hf q h').1
  have h' := hq q (by rw [quotient_factors hs hh]; exact mem_sdiff.mpr ⟨hq',hd⟩)
  linarith

def pMain (T : Test) (x m : ℕ) : ℝ :=
  conv (pOne T x) (pPhi x) m + conv (pTwo T x) (pPhi x) m

theorem p_columns (T : Test) (hx : 1 < x) (hs : Squarefree m) :
    u1R T x m + u2R T x m = pMain T x m := by
  rw [u1R,u2R,pMain,one_conv T hs,two_conv T hs]
  by_cases ha : admissible x m
  · rw [ite_eq_left ha,ite_eq_left ha,u1_marked T hx ha,u2_marked T hx ha]
  have h1 : oneMarks x m = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
    ha (one_admissible hx hs h)
  have h2 : twoMarks x m = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro ⟨D,p⟩ h
    exact ha (two_admissible hx hs h)
  simp [ha,h1,h2]

#print axioms collect_two
#print axioms one_conv
#print axioms two_conv
#print axioms p_columns
end PrimeGap37.PreUX
