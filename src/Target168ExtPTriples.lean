import Target168ExtPFactors

/-! target168_rough_inverse.md §2 and target168_gateaudit_labels.md §2.
The original variables X are unrestricted integers before the Phi, size
and product tests. Primality below is a consequence on the original
squarefree support, never a filter on expanded inclusion-exclusion terms. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtP
open RoughInner GateAuditCenter GateAuditLabels

abbrev Three := Fin 3 → ℕ

def Original (x m : ℕ) (S : Finset ℕ) (X : Three) : Prop :=
  fineLabels x m S ∧ labelProd S * (∏ j, X j) = m ∧
    ∀ j, 1 < X j ∧ Phi x (X j) ∧ wt x (X j) + mass x S < 0.4

/-- Icc is just a finite enumeration. The upper bound follows from
the original product equation for a positive m. -/
def originals (x m : ℕ) : Finset (Finset ℕ × Three) :=
  (m.primeFactors.powerset ×ˢ
    Fintype.piFinset (fun _ : Fin 3 => Icc 2 m)).filter fun z => Original x m z.1 z.2

def TripleSupport (x m : ℕ) : Prop :=
  (coarse x m).card = 3 ∧ ∀ p ∈ coarse x m, wt x p + mass x (fine x m) < 0.4

variable {x m y : ℕ} {S : Finset ℕ} {X : Three}

theorem Original.dvd (h : Original x m S X) (j : Fin 3) : X j ∣ m :=
  (dvd_prod_of_mem X (mem_univ j)).trans ((dvd_mul_left _ (labelProd S)).trans
    (dvd_of_eq h.2.1))

theorem originals_iff (hm : 0 < m) :
    (S,X) ∈ originals x m ↔ Original x m S X := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr h.1.1,?_⟩,h⟩
    exact Fintype.mem_piFinset.mpr fun j =>
      mem_Icc.mpr ⟨(h.2.2 j).1,Nat.le_of_dvd hm (h.dvd j)⟩

/-- The lower cutoff is weak and the upper cutoff is strict, so two
prime factors already cost too much. Squarefreeness rules out powers. -/
theorem prime_of_phi (hs : Squarefree y) (hy : 1 < y) (h : Phi x y)
    (hu : wt x y < 0.4) : y.Prime := by
  have hb := cardinal_low (x:=(x:ℝ)) (m:=y) (η:=0.2) h (Subset.refl _)
  rw [actual_mass hs] at hb
  change (y.primeFactors.card:ℝ) * 0.2 ≤ wt x y at hb
  have hl : y.primeFactors.card < 2 := by
    by_contra! hc
    have ht : (2:ℝ) ≤ y.primeFactors.card := by exact_mod_cast hc
    linarith
  have hp := Nat.prod_primeFactors_of_squarefree hs
  have hn : y.primeFactors.card ≠ 0 := by
    intro hz
    rw [card_eq_zero.mp hz,prod_empty] at hp
    exact (ne_of_lt hy) hp
  obtain ⟨p,hpF⟩ := card_eq_one.mp (show y.primeFactors.card = 1 by omega)
  have hprime := Nat.prime_of_mem_primeFactors (show p ∈ y.primeFactors by rw [hpF]; simp)
  rw [hpF,prod_singleton] at hp
  exact hp ▸ hprime

theorem Original.prime (h : Original x m S X) (hx : 1 < x) (hs : Squarefree m)
    (j : Fin 3) : (X j).Prime := by
  obtain ⟨hl,hphi,hu⟩ := h.2.2 j
  have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
  have hn : 0 ≤ mass x S := sum_nonneg fun _ hp => (wt_pos hx' (h.1.1 hp)).le
  exact prime_of_phi (hs.squarefree_of_dvd (h.dvd j)) hl hphi (by linarith)

/-- A repeated colour would give a nonunit square divisor of m. -/
theorem Original.injective (h : Original x m S X) (hs : Squarefree m) :
    Function.Injective X := by
  intro j k he
  by_contra hne
  have hd : X j ∣ ∏ i ∈ (univ : Finset (Fin 3)).erase k, X i :=
    dvd_prod_of_mem X (mem_erase.mpr ⟨hne,mem_univ j⟩)
  rw [he] at hd
  have hd' : X k * X k ∣ ∏ i, X i := by
    rw [← mul_prod_erase univ X (mem_univ k)]
    exact mul_dvd_mul_left _ hd
  have hu := hs (X k) (hd'.trans ((dvd_mul_left _ (labelProd S)).trans (dvd_of_eq h.2.1)))
  exact (ne_of_gt (h.2.2 k).1) (Nat.isUnit_iff.mp hu)

/-- Both the indicated fine set and the unordered colour set are forced. -/
theorem Original.factors (h : Original x m S X) (hx : 1 < x) (hs : Squarefree m) :
    S = fine x m ∧ univ.image X = coarse x m := by
  have hp : ∀ p ∈ univ.image X, Nat.Prime p := by
    intro p hmem
    obtain ⟨j,_,rfl⟩ := mem_image.mp hmem
    exact h.prime hx hs j
  have hf := Nat.primeFactors_prod hp
  rw [prod_image (h.injective hs).injOn,
    (quotient_unique hs h.1.1).mp h.2.1, quotient_factors hs h.1.1] at hf
  have hphi : Phi x (m / labelProd S) := by
    rw [Phi, quotient_factors hs h.1.1, hf]
    intro p hmem
    obtain ⟨j,_,rfl⟩ := mem_image.mp hmem
    apply (h.2.2 j).2.1
    rw [(h.prime hx hs j).primeFactors]
    exact mem_singleton_self _
  have ht := Subset.antisymm h.1.subset ((quotient_phi_iff hs h.1.1).mp hphi)
  exact ⟨ht,by rw [← hf,ht]; rfl⟩

theorem Original.support (h : Original x m S X) (hx : 1 < x) (hs : Squarefree m) :
    TripleSupport x m := by
  obtain ⟨ht,hk⟩ := h.factors hx hs
  constructor
  · rw [← hk,card_image_of_injective _ (h.injective hs),card_univ,Fintype.card_fin]
  · intro p hp
    rw [← hk] at hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    rw [← ht]
    exact (h.2.2 j).2.2

theorem Original.no_middle (h : Original x m S X) (hx : 1 < x) (hs : Squarefree m) :
    ¬middle x m :=
  not_middle_of_triple (by exact_mod_cast hx) (h.support hx hs).1 (h.support hx hs).2

end PrimeGap37.ExtP
end
