import Target168ExtPIdentity

/-!
target168_rough_inverse.md §2, the paragraph after (2).
The labelled divisors are finite subsets of the actual prime factors.
The quotient is an integer and carries only the weak Phi cutoff.
-/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtP
open RoughInner GateAuditCenter GateAuditLabels

variable {x m p y : ℕ} {S : Finset ℕ}

def labelProd (S : Finset ℕ) := ∏ p ∈ S, p

def Phi (x y : ℕ) : Prop := ∀ p ∈ y.primeFactors, (0.2:ℝ) ≤ wt x p

def fineLabels (x m : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ m.primeFactors ∧ ∀ p ∈ S, (0.089:ℝ) < wt x p ∧ wt x p < 0.2

/-- The small arm cutoff is strict, in contrast to the unmarked quotient. -/
theorem strict_rough_iff (hx : 1 < x) :
    RoughHilbert.rough (GateAuditOrdinary.cut x .small) m ↔
      ∀ p ∈ m.primeFactors, (0.089:ℝ) < wt x p := by
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  unfold RoughHilbert.rough
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  have hp' : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [GateAuditOrdinary.cut, Nat.floor_lt (by positivity),
    ← Real.log_lt_log_iff (by positivity) hp',
    Real.log_rpow (zero_lt_one.trans hx'), wt, lt_div_iff₀ (Real.log_pos hx')]
  rfl

theorem phi_iff (hx : 1 < x) :
    Phi x y ↔ ∀ p ∈ y.primeFactors, (x:ℝ) ^ (0.2:ℝ) ≤ p := by
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  unfold Phi
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  have hp' : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [wt,le_div_iff₀ (Real.log_pos hx'),
    ← Real.log_le_log_iff (by positivity) hp', Real.log_rpow (zero_lt_one.trans hx')]

theorem labelProd_pos (hS : S ⊆ m.primeFactors) : 0 < labelProd S :=
  Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors (hS h)).pos

theorem labelProd_factors (hS : S ⊆ m.primeFactors) : (labelProd S).primeFactors = S :=
  Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors (hS h)

theorem labelProd_complement (hs : Squarefree m) (hS : S ⊆ m.primeFactors) :
    labelProd S * labelProd (m.primeFactors \ S) = m := by
  rw [mul_comm]
  exact (prod_sdiff (f := fun p : ℕ => p) hS).trans (Nat.prod_primeFactors_of_squarefree hs)

theorem quotient_eq (hs : Squarefree m) (hS : S ⊆ m.primeFactors) :
    m / labelProd S = labelProd (m.primeFactors \ S) := by
  calc
    _ = labelProd S * labelProd (m.primeFactors \ S) / labelProd S :=
      congrArg (fun n => n / labelProd S) (labelProd_complement hs hS).symm
    _ = _ := Nat.mul_div_cancel_left _ (labelProd_pos hS)

theorem quotient_factors (hs : Squarefree m) (hS : S ⊆ m.primeFactors) :
    (m / labelProd S).primeFactors = m.primeFactors \ S := by
  rw [quotient_eq hs hS]
  exact labelProd_factors (m:=m) sdiff_subset

/-- Existence and uniqueness of the actual complementary factor. -/
theorem quotient_unique (hs : Squarefree m) (hS : S ⊆ m.primeFactors) :
    labelProd S * y = m ↔ y = m / labelProd S := by
  rw [quotient_eq hs hS]
  exact ⟨fun h => Nat.mul_left_cancel (labelProd_pos hS)
    (h.trans (labelProd_complement hs hS).symm),
    fun h => by rw [h, labelProd_complement hs hS]⟩

theorem quotient_phi_iff (hs : Squarefree m) (hS : S ⊆ m.primeFactors) :
    Phi x (m / labelProd S) ↔ fine x m ⊆ S := by
  rw [Phi, quotient_factors hs hS]
  constructor
  · intro h p hp
    obtain ⟨hF,hlt⟩ := mem_filter.mp hp
    exact Classical.byContradiction fun hn => (not_lt.mpr (h p (mem_sdiff.mpr ⟨hF,hn⟩))) hlt
  · intro h p hp
    obtain ⟨hF,hnot⟩ := mem_sdiff.mp hp
    exact le_of_not_gt fun hlt => hnot (h (mem_filter.mpr ⟨hF,hlt⟩))

theorem true_fine (hx : 1 < x) (hm : admissible x m) :
    fineLabels x m (fine x m) := by
  refine ⟨fine_subset x m, ?_⟩
  intro p hp
  obtain ⟨hF,hlt⟩ := mem_filter.mp hp
  exact ⟨(strict_rough_iff hx).mp hm.2 p hF,hlt⟩

theorem fineLabels.subset (h : fineLabels x m S) : S ⊆ fine x m :=
  fun p hp => mem_filter.mpr ⟨h.1 hp,(h.2 p hp).2⟩

/-- No primality test on m / prod S. -/
def oneMarks (x m : ℕ) : Finset (Finset ℕ) :=
  m.primeFactors.powerset.filter fun S =>
    fineLabels x m S ∧ mass x S < 0.4 ∧ Phi x (m / labelProd S)

/-- The second marked prime p is not a fine label. The quotient can
have any factorization consistent with the single weak Phi test. -/
def twoMarks (x m : ℕ) : Finset (Finset ℕ × ℕ) :=
  (m.primeFactors.powerset ×ˢ m.primeFactors).filter fun z =>
    fineLabels x m z.1 ∧ (0.2:ℝ) ≤ wt x z.2 ∧ wt x z.2 + mass x z.1 < 0.4 ∧
      Phi x (m / labelProd (insert z.2 z.1))

theorem oneMarks_iff (hx : 1 < x) (hm : admissible x m) :
    S ∈ oneMarks x m ↔ S = fine x m ∧ mass x (fine x m) < 0.4 := by
  rw [oneMarks,mem_filter,mem_powerset]
  constructor
  · rintro ⟨hS,hf,hlt,hq⟩
    have he := Subset.antisymm hf.subset ((quotient_phi_iff hm.1 hS).mp hq)
    exact ⟨he,he ▸ hlt⟩
  · rintro ⟨rfl,hlt⟩
    exact ⟨fine_subset x m,true_fine hx hm,hlt,
      (quotient_phi_iff hm.1 (fine_subset x m)).mpr (Subset.refl _)⟩

theorem twoMarks_iff (hx : 1 < x) (hm : admissible x m) :
    (S,p) ∈ twoMarks x m ↔ S = fine x m ∧ p ∈ innerMarks x m := by
  simp only [twoMarks, mem_filter, mem_product, mem_powerset, innerMarks]
  constructor
  · rintro ⟨⟨hS,hp⟩,hf,hge,hlt,hq⟩
    have hc : p ∈ coarse x m := mem_coarse_iff.mpr ⟨hp,hge⟩
    have hu := (quotient_phi_iff hm.1 (insert_subset hp hS)).mp hq
    have hb : fine x m ⊆ S := by
      intro q hq'
      rcases mem_insert.mp (hu hq') with rfl|h
      · exact ((mem_sdiff.mp hc).2 hq').elim
      · exact h
    have he := Subset.antisymm hf.subset hb
    exact ⟨he,hc,he ▸ hlt⟩
  · rintro ⟨rfl,hc,hlt⟩
    obtain ⟨hp,hge⟩ := mem_coarse_iff.mp hc
    exact ⟨⟨fine_subset x m,hp⟩,true_fine hx hm,hge,hlt,
      (quotient_phi_iff hm.1 (insert_subset hp (fine_subset x m))).mpr
        (fun _ h => mem_insert_of_mem h)⟩

theorem twoMarks_image (hx : 1 < x) (hm : admissible x m) :
    twoMarks x m = (innerMarks x m).image (fun p => (fine x m,p)) := by
  ext ⟨S,p⟩
  rw [twoMarks_iff hx hm,mem_image]
  constructor
  · rintro ⟨rfl,hp⟩
    exact ⟨p,hp,rfl⟩
  · rintro ⟨q,hq,he⟩
    cases he
    exact ⟨rfl,hq⟩

theorem u1_marked (q : Test) (hx : 1 < x) (hm : admissible x m) :
    u1 q x m = ∑ S ∈ oneMarks x m, weight q x S := by
  unfold u1
  split_ifs with h
  · have he : oneMarks x m = {fine x m} := by
      ext S
      rw [oneMarks_iff hx hm, mem_singleton, and_iff_left h]
    rw [he,sum_singleton]
  · have he : oneMarks x m = ∅ := by
      ext S
      simp [oneMarks_iff hx hm,h]
    rw [he,sum_empty]

theorem u2_marked (q : Test) (hx : 1 < x) (hm : admissible x m) :
    u2 q x m =
      ∑ z ∈ twoMarks x m, (weight q x (insert z.2 z.1) - weight q x z.1) := by
  have hi : Function.Injective (fun p : ℕ => (fine x m,p)) :=
    fun _ _ e => congrArg Prod.snd e
  rw [twoMarks_image hx hm, sum_image hi.injOn]
  rfl

end PrimeGap37.ExtP
end
