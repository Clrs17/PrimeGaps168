import Mathlib

/-! research/dhl38/target168_rough_hilbert.md §§1–2.
The finite support test is on prime factors of one squarefree detected
integer m. Neither an unconditioned split nor an asymptotic is assumed. -/
open Finset
noncomputable section
namespace PrimeGap37.RoughInner

def wt (x : ℝ) (p : ℕ) := Real.log p / Real.log x
def mass (x : ℝ) (s : Finset ℕ) := ∑ p ∈ s, wt x p
def fine (x : ℝ) (m : ℕ) := m.primeFactors.filter (fun p => wt x p < 0.2)
def coarse (x : ℝ) (m : ℕ) := m.primeFactors \ fine x m
def gap (x : ℝ) (m : ℕ) :=
  ∀ s ⊆ m.primeFactors, mass x s < 0.4 ∨ 0.6 < mass x s

variable {x : ℝ} {m p q : ℕ}

theorem wt_pos (hx : 1 < x) (hp : p ∈ m.primeFactors) : 0 < wt x p := by
  have h : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact div_pos (Real.log_pos h) (Real.log_pos hx)

theorem actual_mass (hs : Squarefree m) :
    mass x m.primeFactors = Real.log m / Real.log x := by
  have ht : ∀ p ∈ m.primeFactors, (p : ℝ) ≠ 0 := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [mass]
  have hprod : ∏ p ∈ m.primeFactors, (p:ℝ) = m := by
    have h := congrArg (fun a : ℕ => (a:ℝ)) (Nat.prod_primeFactors_of_squarefree hs)
    simpa using h
  simp only [wt, ← sum_div, ← Real.log_prod ht, hprod]

theorem window (hx : 1024 ≤ x) (hs : Squarefree m)
    (h₁ : x ≤ m) (h₂ : (m:ℝ) ≤ 2*x) :
    1 ≤ mass x m.primeFactors ∧ mass x m.primeFactors < 1.2 := by
  rw [actual_mass hs]
  have hp : 0 < x := by linarith
  have hd := Real.log_pos (show 1 < x by linarith)
  have hs' := Real.log_le_log hp h₁
  have hr := Real.log_le_log (hp.trans_le h₁) h₂
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne'] at hr
  have hh : 10 * Real.log 2 ≤ Real.log x := by
    have hv : (2:ℝ)^10 ≤ x := by norm_num; exact hx
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity : (0:ℝ) < 2^10) hv
  exact ⟨(le_div_iff₀ hd).mpr (by linarith),(div_lt_iff₀ hd).mpr (by linarith)⟩

theorem insert_fine (hg : gap x m) {A : Finset ℕ}
    (ha : A ⊆ m.primeFactors) (hs : mass x A < 0.4)
    {B : Finset ℕ} (hb : B ⊆ fine x m) : mass x (A ∪ B) < 0.4 := by
  induction B using Finset.induction_on with
  | empty => simpa using hs
  | @insert a B h ih =>
    have he := mem_filter.mp (show a ∈ fine x m from hb (mem_insert_self a B))
    have hb' : B ⊆ fine x m := (subset_insert _ _).trans hb
    have hs' := ih hb'
    rw [union_insert]
    by_cases hue : a ∈ A ∪ B
    · rwa [insert_eq_of_mem hue]
    have hh := hg (insert a (A ∪ B))
      (insert_subset he.1 (union_subset ha (hb'.trans (filter_subset _ _))))
    rcases hh with yes|no
    · exact yes
    · have hn : mass x (insert a (A ∪ B)) = wt x a + mass x (A ∪ B) :=
        sum_insert hue
      linarith [he.2]

theorem small_fine (hg : gap x m) : mass x (fine x m) < 0.4 := by
  simpa using insert_fine hg (empty_subset _) (by norm_num [mass])
    (Subset.refl (fine x m))

theorem small_one (hg : gap x m) (hp : p ∈ coarse x m) (hs : wt x p < 0.4) :
    wt x p + mass x (fine x m) < 0.4 := by
  have h := mem_sdiff.mp hp
  have hh := insert_fine hg (singleton_subset_iff.mpr h.1)
    (by simpa [mass] using hs) (Subset.refl (fine x m))
  simpa [mass, singleton_union, sum_insert h.2] using hh

theorem outside (hp : p ∈ coarse x m) : 0.2 ≤ wt x p := by
  have h := mem_sdiff.mp hp
  exact le_of_not_gt (fun c => h.2 (mem_filter.mpr ⟨h.1,c⟩))

theorem large_pair (hg : gap x m) (hp : p ∈ coarse x m)
    (hq : q ∈ coarse x m) (hne : p ≠ q) : 0.6 < wt x p + wt x q := by
  have hh := hg {p,q} (insert_subset (mem_sdiff.mp hp).1
    (singleton_subset_iff.mpr (mem_sdiff.mp hq).1))
  simp only [mass, sum_insert (show p ∉ ({q} : Finset ℕ) by simpa),sum_singleton] at hh
  exact hh.resolve_left (by linarith [outside hp,outside hq])

theorem mono (hx : 1 < x) {A : Finset ℕ} (ha : A ⊆ m.primeFactors) :
    mass x A ≤ mass x m.primeFactors :=
  sum_le_sum_of_subset_of_nonneg ha (fun _ hp _ => (wt_pos hx hp).le)

theorem at_most_three (hx : 1 < x) (hg : gap x m)
    (ht : mass x m.primeFactors < 1.2) : (coarse x m).card ≤ 3 := by
  by_contra! bad
  obtain ⟨i,j,k,l,hi,hj,hk,hl,hij,hik,hil,hjk,hjl,hkl⟩ := three_lt_card_iff.mp bad
  have h : ({i,j,k,l}:Finset ℕ) ⊆ m.primeFactors :=
    insert_subset (mem_sdiff.mp hi).1 (insert_subset (mem_sdiff.mp hj).1
      (insert_subset (mem_sdiff.mp hk).1 (singleton_subset_iff.mpr (mem_sdiff.mp hl).1)))
  have sum := (mono hx h).trans_lt ht
  simp [mass,hij,hik,hil,hjk,hjl,hkl] at sum
  linarith [large_pair hg hi hj hij,large_pair hg hk hl hkl]

theorem split : mass x (coarse x m) + mass x (fine x m) = mass x m.primeFactors :=
  sum_sdiff (filter_subset _ _)

theorem no_large (hx : 1 < x) (hg : gap x m)
    (ht : 1 ≤ mass x m.primeFactors) (hu : mass x m.primeFactors < 1.2)
    (hn : ∀ p ∈ coarse x m, wt x p < 0.4) :
    (coarse x m).card = 3 ∧ mass x (fine x m) < 0.1 := by
  have he : 1 ≤ mass x (coarse x m) + mass x (fine x m) := by rwa [split]
  have ht' : ∑ p ∈ coarse x m, (wt x p + mass x (fine x m)) ≤
      ∑ _p ∈ coarse x m, (0.4:ℝ) :=
    sum_le_sum fun p hp => (small_one hg hp (hn p hp)).le
  rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at ht'
  change mass x (coarse x m) + _ ≤ _ at ht'
  have hz : (coarse x m).card ≠ 0 := by
    intro h
    rw [card_eq_zero.mp h, show mass x ∅ = 0 by simp [mass]] at he
    linarith [small_fine hg]
  have hp : 0 ≤ mass x (fine x m) :=
    sum_nonneg fun p hp => (wt_pos hx (mem_filter.mp hp).1).le
  have hc : (coarse x m).card = 3 := by
    have h := at_most_three hx hg hu
    by_contra c
    have e : (coarse x m).card = 1 ∨ (coarse x m).card = 2 := by omega
    rcases e with e|e <;> rw [e] at ht' <;> norm_num at ht' <;> linarith
  refine ⟨hc,?_⟩
  have hlt : ∑ p ∈ coarse x m, (wt x p + mass x (fine x m)) <
      ∑ _p ∈ coarse x m, (0.4:ℝ) := by
    obtain ⟨p,hp'⟩ := card_pos.mp (show 0 < (coarse x m).card by omega)
    exact sum_lt_sum (fun p h => (small_one hg h (hn p h)).le)
      ⟨p,hp',small_one hg hp' (hn p hp')⟩
  rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hc] at hlt
  change mass x (coarse x m) + _ < _ at hlt
  norm_num at hlt
  linarith

theorem one_large (hx : 1 < x) (hg : gap x m) (hu : mass x m.primeFactors < 1.2)
    (hp : p ∈ m.primeFactors) (hh : 0.6 < wt x p) :
    mass x (m.primeFactors.erase p) < 0.4 ∧ ((coarse x m).erase p).card ≤ 1 := by
  have h := hg (m.primeFactors.erase p) (erase_subset _ _)
  have he : wt x p + mass x (m.primeFactors.erase p) = mass x m.primeFactors :=
    add_sum_erase _ _ hp
  have hr := h.resolve_right (by linarith)
  refine ⟨hr,?_⟩
  by_contra! bad
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp bad
  obtain ⟨hip,hi'⟩ := mem_erase.mp hi
  obtain ⟨hjp,hj'⟩ := mem_erase.mp hj
  have ha : ({i,j,p}:Finset ℕ) ⊆ m.primeFactors :=
    insert_subset (mem_sdiff.mp hi').1 (insert_subset (mem_sdiff.mp hj').1
      (singleton_subset_iff.mpr hp))
  have hlow := (mono hx ha).trans_lt hu
  simp [mass, hip,hjp,hij] at hlow
  linarith [large_pair hg hi' hj' hij]

theorem classification (hx : 1024 ≤ x) (hs : Squarefree m)
    (h₁ : x ≤ m) (h₂ : (m:ℝ) ≤ 2*x) (hg : gap x m) :
    ((coarse x m).card = 3 ∧ mass x (fine x m) < 0.1 ∧
     ∀ p ∈ coarse x m, wt x p + mass x (fine x m) < 0.4) ∨
    ∃ p ∈ m.primeFactors, 0.6 < wt x p ∧ mass x (m.primeFactors.erase p) < 0.4 ∧
      ((coarse x m).erase p).card ≤ 1 := by
  have h := window hx hs h₁ h₂
  have hx' : 1 < x := by linarith
  by_cases hn : ∀ p ∈ coarse x m, wt x p < 0.4
  · have hh := no_large hx' hg h.1 h.2 hn
    exact Or.inl ⟨hh.1,hh.2,fun p hp => small_one hg hp (hn p hp)⟩
  push Not at hn
  obtain ⟨p,hp,hw⟩ := hn
  have hd := (mem_sdiff.mp hp).1
  have hz := hg {p} (singleton_subset_iff.mpr hd)
  simp only [mass, sum_singleton] at hz
  have hb := hz.resolve_left (not_lt.mpr hw)
  exact Or.inr ⟨p,hd,hb,one_large hx' hg h.2 hd hb⟩

#print axioms wt_pos
#print axioms actual_mass
#print axioms window
#print axioms insert_fine
#print axioms small_fine
#print axioms small_one
#print axioms outside
#print axioms large_pair
#print axioms mono
#print axioms at_most_three
#print axioms split
#print axioms no_large
#print axioms one_large
#print axioms classification
end PrimeGap37.RoughInner
