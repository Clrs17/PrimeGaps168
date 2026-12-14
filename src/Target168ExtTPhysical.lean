import Target168RoughGates

noncomputable section
open Finset
namespace PrimeGap37.ExtT
open MissingMacro

structure Physical where
  x : ℕ
  Q : ℕ
  hx : 1 < x
  squarefree : Squarefree Q

namespace Physical

variable (M : Physical)

def index (p : ℕ) : ℝ := Real.log p / Real.log M.x
def q : ℝ := Real.log M.Q / Real.log M.x
def root : Root := M.Q.primeFactors.image M.index
def support (S : Root) : Finset ℕ := M.Q.primeFactors.filter (fun p => M.index p ∈ S)
def divisor (S : Root) : ℕ := ∏ p ∈ M.support S, p

lemma log_x_pos : 0 < Real.log M.x := Real.log_pos (by exact_mod_cast M.hx)
lemma log_x_ne : Real.log M.x ≠ 0 := ne_of_gt M.log_x_pos

lemma prime_of_mem {p : ℕ} (hp : p ∈ M.Q.primeFactors) : Nat.Prime p :=
  Nat.prime_of_mem_primeFactors hp

lemma index_injOn : Set.InjOn M.index M.Q.primeFactors := by
  intro p hp r hr hpr
  have hlogs : Real.log (p : ℝ) = Real.log (r : ℝ) :=
    (div_left_inj' M.log_x_ne).mp hpr
  have hcast : (p : ℝ) = (r : ℝ) := Real.log_injOn_pos
    (by simp only [Set.mem_Ioi]; exact_mod_cast (M.prime_of_mem hp).pos)
    (by simp only [Set.mem_Ioi]; exact_mod_cast (M.prime_of_mem hr).pos) hlogs
  exact_mod_cast hcast

lemma index_nonneg {p : ℕ} (hp : p ∈ M.Q.primeFactors) : 0 ≤ M.index p := by
  apply div_nonneg _ M.log_x_pos.le
  exact Real.log_nonneg (by exact_mod_cast (M.prime_of_mem hp).one_le)

lemma root_nonneg : ∀ p ∈ M.root, 0 ≤ p := by
  intro p hp
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
  exact M.index_nonneg hr

lemma support_subset (S : Root) : M.support S ⊆ M.Q.primeFactors := filter_subset _ _

lemma image_support {S : Root} (hS : S ⊆ M.root) : (M.support S).image M.index = S := by
  ext y
  constructor
  · intro hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hp).2
  · intro hy
    obtain ⟨p, hp, hpy⟩ := mem_image.mp (hS hy)
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hpy ▸ hy⟩, hpy⟩

lemma support_root : M.support M.root = M.Q.primeFactors := by
  ext p
  simp only [support, mem_filter, root, mem_image]
  constructor
  · exact fun hp => hp.1
  · intro hp
    exact ⟨hp, p, hp, rfl⟩

lemma mass_of_subset {S : Root} (hS : S ⊆ M.root) :
    mass S = Real.log (M.divisor S) / Real.log M.x := by
  calc
    mass S = mass ((M.support S).image M.index) := congrArg mass (M.image_support hS).symm
    _ = ∑ p ∈ M.support S, M.index p := by
      unfold mass
      rw [sum_image]
      intro p hp r hr hpr
      exact M.index_injOn (M.support_subset S hp) (M.support_subset S hr) hpr
    _ = (∑ p ∈ M.support S, Real.log (p : ℝ)) / Real.log M.x := by
      simp only [index, sum_div]
    _ = Real.log (∏ p ∈ M.support S, (p : ℝ)) / Real.log M.x := by
      rw [Real.log_prod]
      intro p hp
      exact_mod_cast (M.prime_of_mem (M.support_subset S hp)).ne_zero
    _ = Real.log (M.divisor S) / Real.log M.x := by
      rw [divisor, Nat.cast_prod]

lemma mass_root : mass M.root = M.q := by
  rw [M.mass_of_subset Subset.rfl, divisor, support_root,
    Nat.prod_primeFactors_of_squarefree M.squarefree, q]

lemma divisor_pos (S : Root) : 0 < M.divisor S := by
  apply prod_pos
  intro p hp
  exact (M.prime_of_mem (M.support_subset S hp)).pos

lemma divisor_dvd (S : Root) : M.divisor S ∣ M.Q := by
  rw [← Nat.prod_primeFactors_of_squarefree M.squarefree]
  exact prod_dvd_prod_of_subset _ _ _ (M.support_subset S)

lemma support_disjoint {S T : Root} (h : Disjoint S T) :
    Disjoint (M.support S) (M.support T) := by
  rw [disjoint_left]
  intro p hpS hpT
  exact disjoint_left.mp h (mem_filter.mp hpS).2 (mem_filter.mp hpT).2

lemma coprime_divisor {S T : Root} (h : Disjoint S T) :
    Nat.Coprime (M.divisor S) (M.divisor T) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro r hr
  apply (Nat.coprime_primes (M.prime_of_mem (M.support_subset S hp))
    (M.prime_of_mem (M.support_subset T hr))).mpr
  intro he
  subst r
  exact disjoint_left.mp (M.support_disjoint h) hp hr

lemma support_union (S T : Root) : M.support (S ∪ T) = M.support S ∪ M.support T := by
  ext p
  simp only [support, mem_filter, mem_union]
  tauto

lemma divisor_union {S T : Root} (h : Disjoint S T) :
    M.divisor (S ∪ T) = M.divisor S * M.divisor T := by
  rw [divisor, support_union, prod_union (M.support_disjoint h)]
  rfl

lemma divisor_root : M.divisor M.root = M.Q := by
  rw [divisor, support_root, Nat.prod_primeFactors_of_squarefree M.squarefree]

lemma divisor_compl {S : Root} (hS : S ⊆ M.root) :
    M.divisor S * M.divisor (M.root \ S) = M.Q := by
  have hdis : Disjoint S (M.root \ S) := by
    rw [disjoint_left]
    intro y hyS hyR
    exact (mem_sdiff.mp hyR).2 hyS
  have hu : S ∪ (M.root \ S) = M.root := by
    ext y
    simp only [mem_union, mem_sdiff]
    constructor
    · intro hy
      exact hy.elim (fun h => hS h) (fun h => h.1)
    · intro hy
      by_cases h : y ∈ S
      · exact Or.inl h
      · exact Or.inr ⟨hy, h⟩
  rw [← M.divisor_union hdis, hu, divisor_root]

lemma divisor_two_compl {V B : Root} (hV : V ⊆ M.root) (hB : B ⊆ M.root)
    (hdis : Disjoint V B) :
    M.divisor V * M.divisor B * M.divisor (M.root \ (V ∪ B)) = M.Q := by
  rw [← M.divisor_union hdis]
  exact M.divisor_compl (union_subset hV hB)

lemma divisor_three_compl {V B C : Root} (hV : V ⊆ M.root) (hB : B ⊆ M.root)
    (hC : C ⊆ M.root) (hVB : Disjoint V B) (hVC : Disjoint V C) (hBC : Disjoint B C) :
    M.divisor V * M.divisor B * M.divisor C *
      M.divisor (M.root \ (V ∪ (B ∪ C))) = M.Q := by
  have hVBC : Disjoint V (B ∪ C) := by
    rw [disjoint_left]
    intro y hyV hy
    exact (mem_union.mp hy).elim (fun h => disjoint_left.mp hVB hyV h)
      (fun h => disjoint_left.mp hVC hyV h)
  calc
    M.divisor V * M.divisor B * M.divisor C *
        M.divisor (M.root \ (V ∪ (B ∪ C))) =
      M.divisor V * (M.divisor B * M.divisor C) *
        M.divisor (M.root \ (V ∪ (B ∪ C))) := by ring
    _ = M.divisor V * M.divisor (B ∪ C) * M.divisor (M.root \ (V ∪ (B ∪ C))) := by
      rw [M.divisor_union hBC]
    _ = M.divisor (V ∪ (B ∪ C)) * M.divisor (M.root \ (V ∪ (B ∪ C))) := by
      rw [M.divisor_union hVBC]
    _ = M.Q := M.divisor_compl (union_subset hV (union_subset hB hC))

end Physical
end PrimeGap37.ExtT
