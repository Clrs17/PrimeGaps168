import Target168PreUXBoxes
import Target168PreUSW

/-! Song–Yue 10_preli.tex:1261–1269. The frozen quotient carries
unit weights and no squarefree test. Its largest prime can divide
the cofactor. This gives two literal intervals for each cofactor. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
variable {x R b c m n p q : ℕ} {Z : ℝ} {i : ℕ × Bool}

def Ycut (x : ℕ) := Real.exp (Real.sqrt (Real.log x))
def large (x n : ℕ) : Prop := ∃ p ∈ n.primeFactors, Ycut x < p
def permit (Z : ℝ) (R b n : ℕ) : Prop :=
  ∀ q, q.Prime → q ∣ n → ¬(b < bin R q ∧ (q:ℝ) < Z)
def part (Z : ℝ) (R b : ℕ) (t : Bool) (p : ℕ) : Prop :=
  if t then b < bin R p ∧ Z ≤ p else bin R p ≤ b
def strip (x R b c : ℕ) (Z : ℝ) (i : ℕ × Bool) : Finset ℕ :=
  (Icc 1 (2*x)).filter fun p => Ycut x < p ∧ part Z R b i.2 p ∧
    i.1*p ∈ slab R x c ∧ permit Z R b i.1 ∧
    ∀ q, q.Prime → q ∣ i.1 → q ≤ p

theorem unique_part (hp : ¬(b < bin R p ∧ (p:ℝ) < Z)) :
    ∃! t, part Z R b t p := by
  by_cases h : b < bin R p
  · refine ⟨true,⟨h,le_of_not_gt (fun hh => hp ⟨h,hh⟩)⟩,?_⟩
    intro t ht
    cases t
    · exact (h.not_ge ht).elim
    rfl
  refine ⟨false,le_of_not_gt h,?_⟩
  intro t ht
  cases t
  · rfl
  exact (h (show b < bin R p ∧ Z ≤ p from ht).1).elim

theorem part_forbid {t : Bool} (h : part Z R b t p) : ¬(b < bin R p ∧ (p:ℝ) < Z) := by
  cases t
  · exact fun hh => hh.1.not_ge h
  exact fun hh => hh.2.not_ge (show b < bin R p ∧ Z ≤ p from h).2

theorem part_between {t : Bool} (h : part Z R b t p) (g : part Z R b t q)
    (ha : p ≤ n) (hd : n ≤ q) : part Z R b t n := by
  cases t <;> simp only [part,Bool.false_eq_true,↓reduceIte] at *
  · exact (bin_mono R hd).trans g
  exact ⟨h.1.trans_le (bin_mono R ha),h.2.trans (Nat.cast_le.mpr ha)⟩

theorem strip_between (h : p ∈ strip x R b c Z i) (g : q ∈ strip x R b c Z i)
    (ha : p ≤ n) (hd : n ≤ q) : n ∈ strip x R b c Z i := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := mem_filter.mp h
  obtain ⟨g0,_,g2,g3,_⟩ := mem_filter.mp g
  have h6 := Nat.mul_le_mul_left i.1 ha
  have g6 := Nat.mul_le_mul_left i.1 hd
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h0).1.trans ha,
    hd.trans (mem_Icc.mp g0).2⟩,h1.trans_le (Nat.cast_le.mpr ha),
    part_between h2 g2 ha hd,?_,h4,fun r hr hr' => (h5 r hr hr').trans ha⟩
  obtain ⟨u,v⟩ := mem_filter.mp h3
  obtain ⟨w,z⟩ := mem_filter.mp g3
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp u).1.trans h6,
    g6.trans (mem_Icc.mp w).2⟩,le_antisymm ((bin_mono R g6).trans_eq z)
      (v.ge.trans (bin_mono R h6))⟩

theorem largest (hn : 0 < n) (hl : large x n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Ycut x < p ∧
    ∀ q, q.Prime → q ∣ n → q ≤ p := by
  obtain ⟨q,hq,hq'⟩ := hl
  obtain ⟨p,hp,he⟩ := exists_max_image n.primeFactors id ⟨q,hq⟩
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨p,h1,h2,hq'.trans_le (Nat.cast_le.mpr (he q hq)),
    fun _ hr hr' => he _ (Nat.mem_primeFactors.mpr ⟨hr,hr',hn.ne'⟩)⟩

theorem strip_exists (hn : n ∈ slab R x c) (ha : permit Z R b n) (hl : large x n) :
    ∃ i : ℕ × Bool, i.1 ∈ Icc 1 (2*x) ∧ ∃ p ∈ strip x R b c Z i, p.Prime ∧ i.1*p=n := by
  obtain ⟨h0,h2⟩ := mem_Icc.mp (mem_filter.mp hn).1
  obtain ⟨p,hp,hd,hy,he⟩ := largest h0 hl
  have hd' := Nat.div_dvd_of_dvd hd
  obtain ⟨t,ht,_⟩ := unique_part (ha p hp hd)
  refine ⟨(n/p,t),mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h0 hd) hp.pos,
    (Nat.div_le_self n p).trans h2⟩,p,?_,hp,Nat.div_mul_cancel hd⟩
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd h0 hd).trans h2⟩,hy,ht,?_,
    fun q hq hh => ha q hq (dvd_trans hh hd'),fun q hq hh => he q hq (dvd_trans hh hd')⟩
  exact (Nat.div_mul_cancel hd).symm ▸ hn

theorem strip_good (h : p ∈ strip x R b c Z i) (hp : p.Prime) :
    i.1*p ∈ slab R x c ∧ permit Z R b (i.1*p) ∧ large x (i.1*p) ∧
    (∀ q, q.Prime → q ∣ i.1*p → q ≤ p) := by
  obtain ⟨_,hy,ht,hs,ha,he⟩ := mem_filter.mp h
  have h0 : 0 < i.1*p := (mem_Icc.mp (mem_filter.mp hs).1).1
  refine ⟨hs,?_,⟨p,Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_left _ _,h0.ne'⟩,hy⟩,?_⟩
  · intro q hq hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · exact ha q hq hd
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
    exact part_forbid ht
  intro q hq hd
  rcases hq.dvd_mul.mp hd with hd|hd
  · exact he q hq hd
  exact Nat.le_of_dvd hp.pos hd

theorem strip_unique {j : ℕ × Bool} (h : p ∈ strip x R b c Z i) (hp : p.Prime)
    (g : q ∈ strip x R b c Z j) (hq : q.Prime) (he : i.1*p=j.1*q) :
    i=j ∧ p=q := by
  have h1 := strip_good h hp
  have h2 := strip_good g hq
  have h3 : p=q := le_antisymm (h2.2.2.2 _ hp (he ▸ dvd_mul_left p i.1))
    (h1.2.2.2 _ hq (he.symm ▸ dvd_mul_left q j.1))
  subst q
  have hu := unique_part (h1.2.1 p hp (dvd_mul_left _ _))
  exact ⟨Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos he)
    (hu.unique (mem_filter.mp h).2.2.1 (mem_filter.mp g).2.2.1),rfl⟩

#print axioms strip_between
#print axioms strip_exists
#print axioms strip_good
#print axioms strip_unique
end PrimeGap37.PreUX
