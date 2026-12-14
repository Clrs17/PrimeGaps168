import Target168PreUXMarkJoint
import Target168PreUXMiddleRange

/-! Ordered prime slots for the actual middle. The large primes in
different slots are allowed to land in the same bin. Multiplicities
are kept, so there is no extra large prime pair deletion. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt)
variable {x R m p b r : ℕ}

def wideRange (x R b : ℕ) :=
  (slab R x b).filter fun p => (0.089:ℝ) < wt x p

def letters (x R b : ℕ) := (wideRange x R b).filter Nat.Prime
def words (N : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | r+1 => (range N ×ˢ words N r).image (fun u => u.1 :: u.2)

def rundown (x R : ℕ) : List ℕ → ℕ → ℝ
  | [] => fun n => if n = 1 then 1 else 0
  | b :: bs => attachP (letters x R b) (rundown x R bs)

def allRough (x n : ℕ) := ∀ p ∈ n.primeFactors, (0.089:ℝ) < wt x p

theorem words_step {M : Type*} [AddCommMonoid M] (N r : ℕ) (f : List ℕ → M) :
    ∑ l ∈ words N (r+1), f l = ∑ b ∈ range N, ∑ l ∈ words N r, f (b::l) := by
  rw [words,sum_image, sum_product]
  exact fun u _ v _ he => Prod.ext (List.cons.inj he).1 (List.cons.inj he).2

theorem words_card (N r : ℕ) : (words N r).card = N^r := by
  induction r with
  | zero => simp [words]
  | succ r ih =>
    simpa [ih,pow_succ,mul_comm] using words_step N r (fun _ => (1:ℕ))

theorem words_len {N : ℕ} {l : List ℕ} (h : l ∈ words N r) : l.length = r := by
  induction r generalizing l with
  | zero => simp [words] at h; simp [h]
  | succ r ih =>
    rw [words] at h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    simp [ih (mem_product.mp hu).2]

theorem letter_pos (h : p ∈ letters x R b) : 0 < p := (mem_filter.mp h).2.pos

theorem letter_filter (hm : 0 < m) (hu : m ≤ 2*x) (hr : allRough x m) :
    ((letters x R b).filter fun p => p ∣ m) =
      m.primeFactors.filter fun p => bin R p = b := by
  ext p
  constructor
  · intro h
    obtain ⟨h,hd⟩ := mem_filter.mp h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩,
      (mem_filter.mp (mem_filter.mp h).1).2⟩
  intro h
  obtain ⟨h,hb⟩ := mem_filter.mp h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hm hd).trans hu⟩,hb⟩,hr p h⟩,hp⟩,hd⟩

theorem erase_prime (hs : Squarefree m) (hp : p ∈ m.primeFactors) :
    (m/p).primeFactors = m.primeFactors.erase p := by
  have he := ExtQ.cofactor_primeFactors hs (singleton_subset_iff.mpr hp)
  rwa [ExtQ.cofactor,ExtQ.factorProduct_singleton,sdiff_singleton_eq_erase] at he

def wordSum (x R r m : ℕ) (G : List ℕ → ℝ) :=
  ∑ l ∈ words (cap R x) r, rundown x R l m * G l

theorem word_step (R r : ℕ) (G : List ℕ → ℝ) (hm : 0 < m) (hu : m ≤ 2*x)
    (hr : allRough x m) :
    wordSum x R (r+1) m G =
      ∑ p ∈ m.primeFactors, wordSum x R r (m/p) (fun l => G (bin R p::l)) := by
  have hmap : ∀ p ∈ m.primeFactors, bin R p ∈ range (cap R x) := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_cap R (mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hm hd).trans hu⟩)
  rw [wordSum,words_step,←sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun b _ => ?_
  simp only [rundown,attachP,←sum_filter,letter_filter hm hu hr,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]
  rfl

#print axioms words_step
#print axioms words_card
#print axioms words_len
#print axioms letter_filter
#print axioms erase_prime
#print axioms word_step
end PrimeGap37.PreUX
