import Target168ExtPTriples

/-! The original, ordered, nonempty three colours in
target168_rough_inverse.md §2, including both directions and the 3! factor. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtP
open RoughInner GateAuditCenter

variable {x m : ℕ} {S : Finset ℕ} {X : Three}

abbrev Orderings (x m : ℕ) := Fin 3 ≃ ↥(coarse x m)

def arrangement (x m : ℕ) (e : Orderings x m) : Finset ℕ × Three :=
  (fine x m, fun j => (e j).val)

theorem arrangement_injective (x m : ℕ) : Function.Injective (arrangement x m) := by
  intro e f h
  exact Equiv.ext fun j => Subtype.ext (congrFun (congrArg Prod.snd h) j)

/-- An original tuple determines the bijection, with no extra choice
of a coarse label. -/
theorem Original.ordering (h : Original x m S X) (hx : 1 < x) (hs : Squarefree m) :
    ∃ e : Orderings x m, arrangement x m e = (S,X) := by
  obtain ⟨ht,hk⟩ := h.factors hx hs
  have hz : ∀ j, X j ∈ coarse x m := fun j =>
    hk ▸ (show X j ∈ univ.image X from mem_image_of_mem X (mem_univ j))
  let f : Fin 3 → ↥(coarse x m) := fun j => ⟨X j,hz j⟩
  have hi : Function.Injective f := fun _ _ he => h.injective hs (congrArg Subtype.val he)
  have ho : Function.Surjective f := by
    rintro ⟨p,hp⟩
    rw [← hk] at hp
    obtain ⟨j,_,he⟩ := mem_image.mp hp
    exact ⟨j,Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨hi,ho⟩,Prod.ext ht.symm rfl⟩

/-- Conversely every ordering works, starting with the exact product
of the fine factors and the three positive original integer variables. -/
theorem arrangement_original (hx : 1 < x) (hm : admissible x m)
    (ht : TripleSupport x m) (e : Orderings x m) :
    Original x m (fine x m) (fun j => (e j).val) := by
  have hp : ∀ j, (e j).val.Prime := fun j =>
    Nat.prime_of_mem_primeFactors (coarse_subset x m (e j).property)
  refine ⟨true_fine hx hm,?_,?_⟩
  · have he : (∏ j, (e j).val) = labelProd (coarse x m) := by
      calc
        _ = ∏ p : ↥(coarse x m), p.val := e.prod_comp (fun p => p.val)
        _ = _ := (Finset.prod_subtype (coarse x m) (p := fun p => p ∈ coarse x m)
          (fun _ => Iff.rfl) (fun p => p)).symm
    rw [he]
    exact labelProd_complement hm.1 (fine_subset x m)
  · intro j
    refine ⟨(hp j).one_lt,?_,ht.2 _ (e j).property⟩
    intro p hp'
    rw [(hp j).primeFactors, mem_singleton] at hp'
    rw [hp']
    exact (mem_coarse_iff.mp (e j).property).2

theorem originals_image (hx : 1 < x) (hm : admissible x m) (ht : TripleSupport x m) :
    originals x m = univ.image (arrangement x m) := by
  ext ⟨S,X⟩
  rw [originals_iff (Nat.pos_of_ne_zero hm.1.ne_zero),mem_image]
  constructor
  · intro h
    obtain ⟨e,he⟩ := h.ordering hx hm.1
    exact ⟨e,mem_univ _,he⟩
  · rintro ⟨e,_,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact arrangement_original hx hm ht e

theorem originals_empty (hx : 1 < x) (hs : Squarefree m) (ht : ¬TripleSupport x m) :
    originals x m = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨S,X⟩ h
  exact ht (((originals_iff (Nat.pos_of_ne_zero hs.ne_zero)).mp h).support hx hs)

theorem originals_card (hx : 1 < x) (hm : admissible x m) :
    (originals x m).card = if TripleSupport x m then Nat.factorial 3 else 0 := by
  split_ifs with ht
  · have hcard : Fintype.card (Fin 3) = Fintype.card ↥(coarse x m) := by
      rw [Fintype.card_coe, Fintype.card_fin, ht.1]
    rw [originals_image hx hm ht,card_image_of_injective _ (arrangement_injective x m),
      card_univ, Fintype.card_equiv (Fintype.equivOfCardEq hcard), Fintype.card_fin]
  · rw [originals_empty hx hm.1 ht,card_empty]

/-- The sign and coefficient of each of the three marked terms are
retained, before any colour is expanded. -/
def colourValue (q : Test) (x m : ℕ) (z : Finset ℕ × Three) : ℝ :=
  label q x m + 2 * weight q x z.1 -
    ∑ j : Fin 3, weight q x (insert (z.2 j) z.1)

def orderedR3 (q : Test) (x m : ℕ) : ℝ :=
  (∑ z ∈ originals x m, colourValue q x m z) / (Nat.factorial 3 : ℝ)

theorem Original.value (h : Original x m S X) (q : Test) (hx : 1 < x)
    (hs : Squarefree m) :
    colourValue q x m (S,X) = label q x m + 2 * weight q x (fine x m) -
      ∑ p ∈ coarse x m, weight q x (insert p (fine x m)) := by
  obtain ⟨ht,hk⟩ := h.factors hx hs
  rw [← hk, sum_image (h.injective hs).injOn, colourValue]
  simp only [ht]

theorem r3_ordered (q : Test) (hx : 1 < x) (hm : admissible x m) :
    r3 q x m = orderedR3 q x m := by
  have he : (∑ z ∈ originals x m, colourValue q x m z) =
      ∑ _z ∈ originals x m, (label q x m + 2 * weight q x (fine x m) -
        ∑ p ∈ coarse x m, weight q x (insert p (fine x m))) := by
    apply sum_congr rfl
    rintro ⟨S,X⟩ h
    exact ((originals_iff (Nat.pos_of_ne_zero hm.1.ne_zero)).mp h).value q hx hm.1
  rw [orderedR3,he,sum_const,nsmul_eq_mul,originals_card hx hm]
  by_cases ht : TripleSupport x m
  · rw [ite_eq_left ht,r3]
    unfold TripleSupport at ht
    rw [ite_eq_left ht]
    norm_num [Nat.factorial]
  · rw [ite_eq_right ht,r3]
    unfold TripleSupport at ht
    rw [ite_eq_right ht,Nat.cast_zero,zero_mul,zero_div]

end PrimeGap37.ExtP
end
