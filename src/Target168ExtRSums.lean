import Target168RoughValues

/-!
# Real support and the two centres for R

target168_rough_colouring.md §§1–2, target168_rough_inverse.md §§1,9.
The residue test is the simultaneous projection of ONE assignment on the
entire Local.Index.  The arithmetic mean uses the full wheel modulus.
-/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.ExtR
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Others)
open Local (Index)
open GateAuditCenter (Test Item Hits support coeff amp key compatible label)
open GateAuditSel (smallSlot)
open RoughWitness (trial)
open GateAuditFrozen (H)
open RoughChoice (root)

abbrev Colour (x w : ℕ) (i : Owner) := Index x w → Others i

variable {x w : ℕ} {i : Owner}

def bare (S : Finset (Index x w)) : ℕ := ∏ p ∈ S, p.val

def level (S : Finset (Index x w)) : ℕ := w * bare S

/-- Keep the nonzero, compatible supports before any absolute enlargement
of the fibre. A nonzero empty support still gives the wheel. -/
def live (i : Owner) (j k x w : ℕ) : Finset (Finset (Index x w)) :=
  univ.filter fun S =>
    ∃ (u v : Item i x w) (e : Hits x w),
      coeff trial (smallSlot j) u ≠ 0 ∧ coeff trial (smallSlot k) v ≠ 0 ∧
      amp (key u) (key v) e ≠ 0 ∧ compatible (key u) (key v) e ∧ support e = S

theorem level_hit (e : Hits x w) :
    level (support e) = GateAuditCenter.modulus e := rfl

theorem bare_primeFactors (S : Finset (Index x w)) :
    (bare S).primeFactors = S.image Subtype.val := by
  have h : ∀ p ∈ S.image Subtype.val, Nat.Prime p := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact Local.is_prime q
  have h' := Nat.primeFactors_prod h
  rw [prod_image Subtype.val_injective.injOn] at h'
  exact h'

theorem bare_injective (x w : ℕ) : Function.Injective (@bare x w) := by
  intro S T h
  apply Finset.image_injective (Subtype.val_injective : Function.Injective
    (fun p : Index x w => p.val))
  rw [← bare_primeFactors, ← bare_primeFactors, h]

theorem level_injective (x : ℕ) (hw : 0 < w) : Function.Injective (@level x w) := by
  intro S T h
  exact bare_injective x w (Nat.mul_left_cancel hw h)

theorem level_pos (S : Finset (Index x w)) (hw : 0 < w) : 0 < level S :=
  Nat.mul_pos hw (Finset.prod_pos fun p _ => (Local.is_prime p).pos)

/-- Every subset of S provides a distinct positive divisor, including 1. -/
theorem powerset_le_tau (S : Finset (Index x w)) (hw : 0 < w) :
    2 ^ S.card ≤ (level S).divisors.card := by
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (@bare x w) _ (bare_injective x w).injOn
  intro T hT
  refine Nat.mem_divisors.mpr ⟨?_, (level_pos S hw).ne'⟩
  have hd : bare T ∣ bare S := Finset.prod_dvd_prod_of_subset T S
    (fun p => p.val) (mem_powerset.mp hT)
  exact hd.trans (dvd_mul_left _ _)

/-- The exact price of the 36 assignments and three hit choices fits
one seventh power of the divisor function on the *actual* modulus. -/
theorem charge_le_tau (S : Finset (Index x w)) (hw : 0 < w) :
    (108:ℝ) ^ S.card ≤ ((level S).divisors.card : ℝ) ^ 7 := by
  have h : 108 ^ S.card ≤ (level S).divisors.card ^ 7 := by
    calc
      108 ^ S.card ≤ (2^7) ^ S.card := Nat.pow_le_pow_left (by decide) _
      _ = (2 ^ S.card)^7 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 7]
      _ ≤ _ := Nat.pow_le_pow_left (powerset_le_tau S hw) 7
  exact_mod_cast h

def fibreClass (r : ℕ) (ω : Colour x w i) (S : Finset (Index x w)) (m : ℕ) : Prop :=
  Nat.ModEq w m (r + shift i) ∧
    ∀ p ∈ S, Nat.ModEq p.val m (shift i + p.val - shift (ω p).val)

/-- The original interval has no wheel restriction. -/
def interval (i : Owner) (x : ℕ) : Finset ℕ :=
  Icc (x + shift i) (2*x-168 + shift i)

def delta (T : Test) (r : ℕ) (ω : Colour x w i) (S : Finset (Index x w)) : ℝ :=
  (∑ m ∈ interval i x, if fibreClass r ω S m then label T x m else 0) -
    (∑ m ∈ interval i x, if m.Coprime (level S) then label T x m else 0) /
      ((level S).totient : ℝ)

def progression (T : Test) (i : Owner) (x Q a : ℕ) : ℝ :=
  ∑ m ∈ interval i x,
    ((if Nat.ModEq Q m a then (1:ℝ) else 0) -
      (if m.Coprime Q then 1 / (Q.totient : ℝ) else 0)) * label T x m

/-- This is the exact interface of the projection theorem in F, for one
common CRT representative on all primes, prior to choosing a support. -/
def Projects (r : ℕ) (ω : Colour x w i) (a : ℕ) : Prop :=
  ∀ (S : Finset (Index x w)) (m : ℕ),
    Nat.ModEq (level S) m a ↔ fibreClass r ω S m

theorem delta_eq_progression {r a : ℕ} {ω : Colour x w i}
    (hp : Projects r ω a) (T : Test) (S : Finset (Index x w)) :
    delta T r ω S = progression T i x (level S) a := by
  rw [delta, progression, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← hp S m]
  split_ifs <;> ring

/-- The pre-existing centre in F may use GateAuditCenter.window.  The
discarded labels vanish individually on the original shifted interval. -/
theorem delta_eq_window (hx : 1 < x) (T : Test) (r : ℕ)
    (ω : Colour x w i) (S : Finset (Index x w)) :
    delta T r ω S =
      (∑ m ∈ GateAuditCenter.window i x,
        if fibreClass r ω S m then label T x m else 0) -
      (∑ m ∈ GateAuditCenter.window i x,
        if m.Coprime (level S) then label T x m else 0) /
        ((level S).totient : ℝ) := by
  have hs : GateAuditCenter.window i x ⊆ interval i x := filter_subset _ _
  have hzero : ∀ m ∈ interval i x, m ∉ GateAuditCenter.window i x → label T x m = 0 := by
    intro m hm hnot
    have hxm := (mem_Icc.mp hm).1
    exact (GateAuditCenter.off_rough T w hx
      (le_trans (Nat.le_add_right x (shift i)) hxm)
      (fun h => hnot (mem_filter.mpr ⟨hm,h⟩))).2
  rw [delta]
  congr 1
  · symm
    apply Finset.sum_subset hs
    intro m hm hnot
    rw [hzero m hm hnot, ite_self]
  · congr 1
    symm
    apply Finset.sum_subset hs
    intro m hm hnot
    rw [hzero m hm hnot, ite_self]

def charge (T : Test) (j k r : ℕ) (ω : Colour x w i) : ℝ :=
  ∑ S ∈ live i j k x w, (108:ℝ)^S.card * |delta T r ω S|

def weighted (T : Test) (j k r : ℕ) (ω : Colour x w i) : ℝ :=
  ∑ S ∈ live i j k x w, ((level S).divisors.card : ℝ)^7 * |delta T r ω S|

def average (T : Test) (i : Owner) (j k x w r : ℕ) : ℝ :=
  (∑ ω : Colour x w i, charge T j k r ω) / (Fintype.card (Colour x w i) : ℝ)

theorem charge_le_weighted (T : Test) (j k r : ℕ) (ω : Colour x w i) (hw : 0 < w) :
    charge T j k r ω ≤ weighted T j k r ω :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (charge_le_tau S hw) (abs_nonneg _)

/-- Y may sum over the image in the actual moduli. This equality proves
that passing to the support sum in F costs no multiplicity. -/
theorem weighted_eq_image {r a : ℕ} {ω : Colour x w i} (hw : 0 < w)
    (hp : Projects r ω a) (T : Test) (j k : ℕ) :
    weighted T j k r ω =
      ∑ Q ∈ (live i j k x w).image level,
        (Q.divisors.card : ℝ)^7 * |progression T i x Q a| := by
  rw [weighted, Finset.sum_image (level_injective x hw).injOn]
  exact sum_congr rfl fun S _ => by rw [delta_eq_progression hp]

theorem average_le (T : Test) (i : Owner) (j k x w r : ℕ) (hw : 0 < w)
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ ω : Colour x w i, weighted T j k r ω ≤ B) :
    average T i j k x w r ≤ B := by
  have h : (∑ ω : Colour x w i, charge T j k r ω) ≤
      (Fintype.card (Colour x w i) : ℝ) * B := by
    simpa only [card_univ,nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul univ (fun ω : Colour x w i => charge T j k r ω) B
        (fun ω _ => (charge_le_weighted T j k r ω hw).trans (hu ω)))
  unfold average
  by_cases h0 : Fintype.card (Colour x w i) = 0
  · simpa only [h0,Nat.cast_zero,div_zero] using hB
  have hc : (0:ℝ) < Fintype.card (Colour x w i) := by exact_mod_cast Nat.pos_of_ne_zero h0
  exact (div_le_iff₀ hc).mpr (h.trans_eq (mul_comm _ _))

/-- A fixed x threshold and constant work for the entire colouring space. -/
def Uniform39 (T : Test) (i : Owner) (j k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ ω : Colour x (Mass.W H x) i,
    weighted T j k (root x) ω ≤ C * x / (Real.log x)^39

/-- Transfer from a Y estimate stated on the exact image and one
coherent residue for each colour. No optimization for individual Q. -/
theorem uniform39_of_image {T : Test} {j k : ℕ}
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∀ ω : Colour x (Mass.W H x) i, ∃ a : ℕ, Projects (root x) ω a ∧
        (∑ Q ∈ (live i j k x (Mass.W H x)).image level,
          (Q.divisors.card : ℝ)^7 * |progression T i x Q a|) ≤ C * x / (Real.log x)^39) :
    Uniform39 T i j k := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with x hx
  intro ω
  obtain ⟨a,ha,he⟩ := hx ω
  exact (weighted_eq_image (Mass.W_positive H x) ha T j k).trans_le he

theorem Uniform39.to_average {T : Test} {j k : ℕ} (h : Uniform39 T i j k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      average T i j k x (Mass.W H x) (root x) ≤ C * x / (Real.log x)^39 := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hc, eventually_gt_atTop 1] with x hu hx
  have hl : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  exact average_le T i j k x _ _ (Mass.W_positive H x) (by positivity) hu

#print axioms level_hit
#print axioms bare_primeFactors
#print axioms bare_injective
#print axioms level_injective
#print axioms level_pos
#print axioms powerset_le_tau
#print axioms charge_le_tau
#print axioms delta_eq_progression
#print axioms delta_eq_window
#print axioms charge_le_weighted
#print axioms weighted_eq_image
#print axioms average_le
#print axioms uniform39_of_image
#print axioms Uniform39.to_average

end PrimeGap37.ExtR
end
