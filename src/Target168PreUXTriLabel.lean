import Target168PreUXTriSource
import Target168PreUXBackfill
import Target168PreUXMiddleMass

/-! Deterministic S-tuples on the original tricolour support.
No ordering cost is extracted from the three original variables. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open SwitchStopping.Backfill (orderedFactors prod_orderedFactors mem_orderedFactors)
open ExtP (Three labelProd)
open RoughInner (wt mass)
variable {x R m p : ℕ} {z : TripleTag} {l : List ℕ} {X : Three}

def fineWord (R : ℕ) (S : Finset ℕ) := (orderedFactors S).map (bin R)
abbrev TriKey := Slot × (Fin 3 → ℕ)

def triKey (R : ℕ) (z : TripleTag) : TriKey :=
  ((⟨z.1.card,fineWord R z.1⟩,bin R (labelProd z.1)),bin R ∘ z.2)

def triKeys (x R : ℕ) : Finset TriKey :=
  slots x R ×ˢ Fintype.piFinset (fun _ : Fin 3 => range (cap R x))

theorem letters_word (h : ∀ p ∈ l, p ∈ letters x R (bin R p)) :
    l.map (bin R) ∈ words (cap R x) l.length := by
  induction l with
  | nil => simp [words]
  | cons p l ih =>
    have hh := h p List.mem_cons_self
    have hp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hh).1).1).1
    rw [List.length_cons,words]
    exact mem_image.mpr ⟨(bin R p,l.map (bin R)),mem_product.mpr
      ⟨mem_cap R hp,ih fun _ hq => h _ (List.mem_cons_of_mem _ hq)⟩,rfl⟩

theorem letters_run (h : ∀ p ∈ l, p ∈ letters x R (bin R p)) :
    0 < rundown x R (l.map (bin R)) l.prod := by
  induction l with
  | nil => simp [rundown]
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    rw [List.map_cons,List.prod_cons,rundown,attachP,←sum_filter]
    refine sum_pos' (fun _ _ => run_pos _ _ _ _) ⟨p,mem_filter.mpr
      ⟨hp,dvd_mul_right _ _⟩,?_⟩
    rw [Nat.mul_div_cancel_left _ (letter_pos hp)]
    exact ih fun _ hq => h _ (List.mem_cons_of_mem _ hq)

theorem words_nonzero (h : ∀ p ∈ l, p ∈ letters x R (bin R p)) :
    normRun x R (l.map (bin R)) l.prod ≠ 0 := by
  rw [normRun]
  exact div_ne_zero (letters_run h).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem mark_letters (hu : m ≤ 2*x) (hz : z ∈ triDomain x m) :
    ∀ p ∈ orderedFactors z.1, p ∈ letters x R (bin R p) := by
  obtain ⟨hs,_,_⟩ := tri_domain hz
  intro p hp
  have hh := mem_orderedFactors.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨prime_range hu (hs.1 hh),rfl⟩,(hs.2 p hh).1⟩,Nat.prime_of_mem_primeFactors (hs.1 hh)⟩

theorem fine_run (R : ℕ) (hu : m ≤ 2*x) (hz : z ∈ triDomain x m) :
    normRun x R (fineWord R z.1) (labelProd z.1) ≠ 0 := by
  rw [fineWord,labelProd,←prod_orderedFactors]
  exact words_nonzero (mark_letters hu hz)

theorem tri_key (R : ℕ) (h : m.primeFactors.card ≤ 11) (hm : 0 < m)
    (hu : m ≤ 2*x) (hz : z ∈ triDomain x m) : triKey R z ∈ triKeys x R := by
  obtain ⟨hs,hp,hX⟩ := tri_domain hz
  have hw := letters_word (mark_letters (R:=R) hu hz)
  rw [orderedFactors,length_sort] at hw
  have hP : labelProd z.1 ∣ m := hp ▸ dvd_mul_right _ _
  refine mem_product.mpr ⟨mem_product.mpr ⟨mem_sigma.mpr
    ⟨mem_range.mpr (lt_of_le_of_lt ((card_le_card hs.1).trans h) (by norm_num)),hw⟩,
    mem_cap R (mem_Icc.mpr
      ⟨ExtP.labelProd_pos hs.1,(Nat.le_of_dvd hm hP).trans hu⟩)⟩,?_⟩
  exact Fintype.mem_piFinset.mpr fun b => mem_cap R
    (mem_Icc.mpr ⟨(show 1 ≤ 2 by decide).trans (mem_Icc.mp (hX b)).1,
      (mem_Icc.mp (hX b)).2.trans hu⟩)

theorem tri_keys_count (x R : ℕ) :
    (triKeys x R).card ≤ 12*(cap R x)^15 := by
  have h1 : 1 ≤ cap R x := by unfold cap; omega
  rw [triKeys,slots,card_product,card_product,card_sigma,card_range,Fintype.card_piFinset]
  simp only [words_card,card_range,prod_const,card_univ,Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sum_le_sum (s:=range 12)
    (f:=fun s => cap R x ^ s) (g:=fun _ => cap R x ^ 11)
    (fun s h => Nat.pow_le_pow_right h1 (by have := mem_range.mp h; omega))))).trans ?_
  simp only [sum_const,card_range,smul_eq_mul]
  exact le_of_eq (by ring)

#print axioms letters_run
#print axioms fine_run
#print axioms tri_key
#print axioms tri_keys_count
end PrimeGap37.PreUX
