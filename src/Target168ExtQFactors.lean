import Target168ExtQFinite

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtQ

open RoughInner (wt mass)
open RoughLabel (a lam small inversion mark colour three full)

/-- The multiplicative roughness indicator used on the actual cofactor. -/
def phi (k x n : ℕ) : ℝ :=
  if ∀ p ∈ n.primeFactors, lam k ≤ wt x p then 1 else 0

def cofactor (m : ℕ) (D : Finset ℕ) : ℕ := m / factorProduct D

def inversionFactorTerm (k x m : ℕ) (D : Finset ℕ) : ℝ :=
  phi k x (cofactor m D) * (if small k x D then inversion k x D else 0)

def markFactorTerm (k x m : ℕ) (D : Finset ℕ) : ℝ :=
  phi k x (cofactor m D) * (if small k x D then 0 else mark k x D)

def colourFactorTerm (k x : ℕ) (F U V : Finset ℕ) : ℝ :=
  phi k x (factorProduct U) * phi k x (factorProduct V) *
    phi k x (factorProduct ((F \ U) \ V)) * colour k x U V ((F \ U) \ V)

variable {k x m : ℕ} {D F U V : Finset ℕ}

theorem factorProduct_all (hs : Squarefree m) : factorProduct m.primeFactors = m := by
  exact Nat.prod_primeFactors_of_squarefree hs

theorem factorProduct_dvd (hs : Squarefree m) (hD : D ⊆ m.primeFactors) :
    factorProduct D ∣ m := by
  rw [←factorProduct_all hs]
  exact prod_dvd_prod_of_subset D m.primeFactors id hD

theorem factor_reconstruction (hs : Squarefree m) (hD : D ⊆ m.primeFactors) :
    factorProduct D * cofactor m D = m := by
  exact Nat.mul_div_cancel' (factorProduct_dvd hs hD)

theorem cofactor_product (hs : Squarefree m) (hD : D ⊆ m.primeFactors) :
    factorProduct (m.primeFactors \ D) = cofactor m D := by
  exact Nat.prod_primeFactors_sdiff_of_squarefree hs hD

theorem cofactor_primeFactors (hs : Squarefree m) (hD : D ⊆ m.primeFactors) :
    (cofactor m D).primeFactors = m.primeFactors \ D := by
  rw [←cofactor_product hs hD, factorProduct_primeFactors sdiff_subset]

theorem phi_eq_one (hr : rough k x m) : phi k x m = 1 := by
  rw [phi, ite_eq_left (show ∀ p ∈ m.primeFactors, lam k ≤ wt x p from hr)]

theorem phi_cofactor (hs : Squarefree m) (hD : D ⊆ m.primeFactors)
    (hr : rough k x m) : phi k x (cofactor m D) = 1 := by
  rw [phi, ite_eq_left]
  intro p hp
  rw [cofactor_primeFactors hs hD, mem_sdiff] at hp
  exact hr p hp.1

theorem phi_factorProduct (hD : D ⊆ m.primeFactors) (hr : rough k x m) :
    phi k x (factorProduct D) = 1 := by
  rw [phi, ite_eq_left]
  intro p hp
  rw [factorProduct_primeFactors hD] at hp
  exact hr p (hD hp)

theorem inversionFactorTerm_eq (hs : Squarefree m) (hD : D ⊆ m.primeFactors)
    (hr : rough k x m) :
    inversionFactorTerm k x m D = if small k x D then inversion k x D else 0 := by
  rw [inversionFactorTerm, phi_cofactor hs hD hr, one_mul]

theorem markFactorTerm_eq (hs : Squarefree m) (hD : D ⊆ m.primeFactors)
    (hr : rough k x m) :
    markFactorTerm k x m D = if small k x D then 0 else mark k x D := by
  rw [markFactorTerm, phi_cofactor hs hD hr, one_mul]

theorem inversionFactorColumn (hs : Squarefree m) (hr : rough k x m) :
    (∑ D ∈ m.primeFactors.powerset, inversionFactorTerm k x m D) =
      inversionColumn k x m.primeFactors := by
  apply sum_congr rfl
  intro D hD
  exact inversionFactorTerm_eq hs (mem_powerset.mp hD) hr

theorem markFactorColumn (hs : Squarefree m) (hr : rough k x m) :
    (∑ D ∈ m.primeFactors.powerset, markFactorTerm k x m D) =
      markColumn k x m.primeFactors := by
  apply sum_congr rfl
  intro D hD
  exact markFactorTerm_eq hs (mem_powerset.mp hD) hr

theorem colourFactorTerm_eq (hU : U ⊆ m.primeFactors) (hV : V ⊆ m.primeFactors \ U)
    (hr : rough k x m) :
    colourFactorTerm k x m.primeFactors U V = colour k x U V ((m.primeFactors \ U) \ V) := by
  rw [colourFactorTerm, phi_factorProduct hU hr,
    phi_factorProduct (hV.trans sdiff_subset) hr,
    phi_factorProduct (sdiff_subset.trans sdiff_subset) hr]
  ring

/-- The original ordered set sum and the actual product-of-primes column are
pointwise identical.  The two first colours are ordered; the third is the
true complement. -/
theorem full_factor_columns (hs : Squarefree m) (hr : rough k x m) :
    full k x m.primeFactors =
      (∑ D ∈ m.primeFactors.powerset, inversionFactorTerm k x m D) +
      (∑ D ∈ m.primeFactors.powerset, markFactorTerm k x m D) +
      ∑ U ∈ m.primeFactors.powerset, ∑ V ∈ (m.primeFactors \ U).powerset,
        colourFactorTerm k x m.primeFactors U V := by
  rw [full_split, inversionFactorColumn hs hr, markFactorColumn hs hr, three]
  congr 1
  apply sum_congr rfl
  intro U hU
  apply sum_congr rfl
  intro V hV
  exact (colourFactorTerm_eq (mem_powerset.mp hU) (mem_powerset.mp hV) hr).symm

theorem colourFactor_nonempty (hs : Squarefree m) (hU : U ⊆ m.primeFactors) (hV : V ⊆ m.primeFactors \ U)
    (hUn : U.Nonempty) (hVn : V.Nonempty) (hZn : ((m.primeFactors \ U) \ V).Nonempty) :
    1 < factorProduct U ∧ 1 < factorProduct V ∧ 1 < factorProduct ((m.primeFactors \ U) \ V) ∧
      factorProduct U * factorProduct V * factorProduct ((m.primeFactors \ U) \ V) = m := by
  refine ⟨factorProduct_one_lt hU hUn, factorProduct_one_lt (hV.trans sdiff_subset) hVn,
    factorProduct_one_lt (sdiff_subset.trans sdiff_subset) hZn, ?_⟩
  obtain ⟨_, _, _, hprod, _⟩ := colour_product_spec (x := 0) U V hU hV
  exact hprod.symm.trans (factorProduct_all hs)

theorem orderedSlots_card (D : Finset ℕ) :
    (D.sort (· ≤ ·)).permutations.length = Nat.factorial D.card := by
  rw [List.length_permutations, Finset.length_sort]

theorem three_factorial : Nat.factorial 3 = 6 := by norm_num [Nat.factorial]

#print axioms factorProduct_all
#print axioms factorProduct_dvd
#print axioms factor_reconstruction
#print axioms cofactor_product
#print axioms cofactor_primeFactors
#print axioms phi_eq_one
#print axioms phi_cofactor
#print axioms phi_factorProduct
#print axioms inversionFactorTerm_eq
#print axioms markFactorTerm_eq
#print axioms inversionFactorColumn
#print axioms markFactorColumn
#print axioms colourFactorTerm_eq
#print axioms full_factor_columns
#print axioms colourFactor_nonempty
#print axioms orderedSlots_card
#print axioms three_factorial

end PrimeGap37.ExtQ
end
