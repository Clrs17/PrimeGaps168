import Target168GateAuditPnt

/-! target168_rough_threshold.md §5. Actual local classes of the 37
    shifts. The presieve argument specializes PrimeGaps186.lean:202142–192. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughChoice
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift)
open GateAuditFrozen (H)
open Mass (W)

def localN : ℕ → ℕ
  | 2 | 3 | 5 => 1
  | 7 | 37 => 3
  | 11 | 13 | 29 | 31 => 2
  | 17 => 9
  | 19 => 12
  | 23 => 4
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem small_classes :
    ∀ p : Fin 38, p.val.Prime → p.val - localN p.val < p.val ∧
      ∀ i : Owner, shift i % p.val ≠ p.val - localN p.val := by decide +kernel

theorem missing {p : ℕ} (hp : p.Prime) :
    ∃ a ∈ range p, a ∉ univ.image (fun i => shift i % p) := by
  by_cases h : p < 38
  · have ht := small_classes ⟨p,h⟩ hp
    refine ⟨p - localN p,mem_range.mpr ht.1,?_⟩
    rintro ha
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    exact ht.2 i hi
  apply exists_mem_notMem_of_card_lt_card
  refine card_image_le.trans_lt ?_
  rw [card_univ,card_range]
  change 37 < p
  omega

theorem common_residue (W : ℕ) (hW : 0 < W) :
    ∃ v : ℕ, v < W ∧ ∀ i : Owner, Nat.Coprime (v + shift i) W := by
  let P : Finset ℕ := W.primeFactors
  have hP (p : P) : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.property
  have havailable (p : P) : ∃ a ∈ Finset.range (p : ℕ),
      a ∉ univ.image (fun i => shift i % (p : ℕ)) :=
    missing (hP p)
  choose a haRange haMissing using havailable
  let r : (p : P) → ZMod (p : ℕ) := fun p => -(a p : ZMod (p : ℕ))
  have hnz (p : P) (_ : p ∈ (Finset.univ : Finset P)) : (p : ℕ) ≠ 0 := (hP p).ne_zero
  have hpair : Set.Pairwise (↑(Finset.univ : Finset P) : Set P)
      (fun p q => Nat.Coprime (p : ℕ) (q : ℕ)) := by
    intro p _ q _ hpq
    exact (Nat.coprime_primes (hP p) (hP q)).mpr
      (fun hpq' => hpq (Subtype.ext hpq'))
  let raw : ℕ :=
    (Nat.chineseRemainderOfFinset (fun p : P => (r p).val)
      (fun p : P => (p : ℕ)) Finset.univ hnz hpair).val
  have hraw (p : P) : (raw : ZMod (p : ℕ)) = -(a p : ZMod (p : ℕ)) := by
    let : NeZero (p : ℕ) := ⟨(hP p).ne_zero⟩
    have hh : Nat.ModEq (p : ℕ) raw (r p).val :=
      (Nat.chineseRemainderOfFinset (fun p : P => (r p).val)
        (fun p : P => (p : ℕ)) Finset.univ hnz hpair).property p (Finset.mem_univ p)
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hh).trans (ZMod.natCast_zmod_val _)
  have hcoprime (i : Owner) : Nat.Coprime (raw + shift i) W := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpW
    let pp : P := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpW, hW.ne'⟩⟩
    have hz : (raw : ZMod p) + (shift i : ZMod p) = 0 := by
      simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (raw + shift i) p).mpr hpd
    rw [hraw pp] at hz
    have heq : (shift i : ZMod p) = (a pp : ZMod p) :=
      sub_eq_zero.mp (by simpa only [sub_eq_add_neg, add_comm] using hz)
    have hmod : shift i % p = a pp :=
      ((ZMod.natCast_eq_natCast_iff' (shift i) (a pp) p).mp heq).trans
        (Nat.mod_eq_of_lt (Finset.mem_range.mp (haRange pp)))
    exact haMissing pp (Finset.mem_image.mpr
      ⟨i, mem_univ _, hmod⟩)
  refine ⟨raw % W, Nat.mod_lt raw hW, ?_⟩
  intro i
  have hh := (Nat.mod_modEq raw W).add_right (shift i)
  rw [Nat.coprime_iff_gcd_eq_one, hh.gcd_eq]
  exact hcoprime i

def root (x : ℕ) := (common_residue (W H x) (Mass.W_positive H x)).choose

theorem root_spec (x : ℕ) :
    root x < W H x ∧ ∀ i : Owner, Nat.Coprime (root x + shift i) (W H x) :=
  (common_residue _ (Mass.W_positive H x)).choose_spec

#print axioms small_classes
#print axioms missing
#print axioms common_residue
#print axioms root_spec
end PrimeGap37.RoughChoice
end
