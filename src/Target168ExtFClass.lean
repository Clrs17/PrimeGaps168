import Target168GateAuditCenter
import Target168RoughWheel

/-! target168_rough_colouring.md §1 and target168_periodfront_sw.md §1.
For a fixed detected axis `i`, wheel `w` and wheel residue `r`, a
colouring `ω` picks at every actual non-wheel prime `p : Index x w`
one of the 36 optional owners `Others i`.  The global CRT coherent class
is the unique class modulo `G = w * ∏ p, p` with
`a ≡ r + h_i (mod w)` and `a ≡ h_i - h_{ω p} (mod p)`.
Every sub-modulus `Q(S) = w * ∏ p ∈ S, p` takes the projection of
this single class.  Nothing here is a surrogate: `Index x w` is the
actual prime set, `shift` is the frozen 37-axis shift table and the
owner residues are the actual differences `h_i - h_{owner}`. -/

open Finset
open scoped Classical

namespace PrimeGap37.ExtF

open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Others)
open Local (Index)

noncomputable section

/-- A colouring chooses one of the 36 optional owners at each actual
non-wheel prime. -/
abbrev Colour (x w : ℕ) (i : Owner) := Index x w → Others i

/-- The residue `h_i - h_{owner}` modulo `p`, as a natural representative.
With `shift owner ≤ p` this is literally `h_i + p - h_{owner}`. -/
def ownerResidue (p : ℕ) (i : Owner) (k : Others i) : ℕ := shift i + p - shift k.val

/-- Moduli of the global CRT system: the wheel once, then each actual prime. -/
private def crtMod (x w : ℕ) : Unit ⊕ Index x w → ℕ := Sum.elim (fun _ => w) Subtype.val

/-- Residues of the global CRT system. -/
private def crtRes (x w : ℕ) (i : Owner) (r : ℕ) (ω : Colour x w i) :
    Unit ⊕ Index x w → ℕ :=
  Sum.elim (fun _ => r + shift i) (fun p => ownerResidue p.val i (ω p))

private theorem crtMod_ne_zero (x w : ℕ) (hw : 0 < w) :
    ∀ j ∈ (univ : Finset (Unit ⊕ Index x w)), crtMod x w j ≠ 0 := by
  intro j _
  cases j with
  | inl u => simpa [crtMod] using hw.ne'
  | inr p => simpa [crtMod] using (Local.is_prime p).ne_zero

private theorem crtMod_coprime (x w : ℕ) :
    Set.Pairwise (↑(univ : Finset (Unit ⊕ Index x w)))
      (fun j k => Nat.Coprime (crtMod x w j) (crtMod x w k)) := by
  intro j _ k _ hjk
  cases j with
  | inl u =>
    cases k with
    | inl u' => exact absurd rfl hjk
    | inr q =>
      exact ((Local.is_prime q).coprime_iff_not_dvd.mpr (Local.not_dvd q)).symm
  | inr p =>
    cases k with
    | inl u => exact (Local.is_prime p).coprime_iff_not_dvd.mpr (Local.not_dvd p)
    | inr q =>
      exact (Nat.coprime_primes (Local.is_prime p) (Local.is_prime q)).mpr
        (fun h => hjk (congrArg Sum.inr (Subtype.ext h)))

/-- The global CRT coherent class of a colouring, as its representative. -/
def coherent (x w : ℕ) (i : Owner) (r : ℕ) (ω : Colour x w i) (hw : 0 < w) : ℕ :=
  (Nat.chineseRemainderOfFinset (crtRes x w i r ω) (crtMod x w) univ
    (crtMod_ne_zero x w hw) (crtMod_coprime x w)).val

/-- The class satisfies the original wheel unit and, at every actual
non-wheel prime, the residue `h_i - h_{ω p}`. -/
theorem coherent_modEq (x w : ℕ) (i : Owner) (r : ℕ) (ω : Colour x w i) (hw : 0 < w) :
    Nat.ModEq w (coherent x w i r ω hw) (r + shift i) ∧
      ∀ p : Index x w, Nat.ModEq p.val (coherent x w i r ω hw) (ownerResidue p.val i (ω p)) := by
  have h := (Nat.chineseRemainderOfFinset (crtRes x w i r ω) (crtMod x w) univ
    (crtMod_ne_zero x w hw) (crtMod_coprime x w)).property
  exact ⟨h (Sum.inl ()) (mem_univ _), fun p => h (Sum.inr p) (mem_univ _)⟩

/-- The sub-modulus `Q(S) = w * ∏ p ∈ S, p` is the product of pairwise
coprime moduli, so a congruence to it is exactly the family of congruences
to the wheel and to the primes of `S`. -/
theorem modEq_w_prod_iff {x w : ℕ} (S : Finset (Index x w)) (m a : ℕ) :
    Nat.ModEq (w * ∏ p ∈ S, p.val) m a ↔
      Nat.ModEq w m a ∧ ∀ p ∈ S, Nat.ModEq p.val m a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hcop : Nat.Coprime (w * ∏ q ∈ S, q.val) p.val :=
      Nat.Coprime.mul_left
        (((Local.is_prime p).coprime_iff_not_dvd.mpr (Local.not_dvd p)).symm)
        (Nat.Coprime.prod_left fun q hq =>
          (Nat.coprime_primes (Local.is_prime q) (Local.is_prime p)).mpr
            (fun h => hp ((Subtype.ext h).symm ▸ hq)))
    have hmul : w * (p.val * ∏ q ∈ S, q.val) = (w * ∏ q ∈ S, q.val) * p.val := by ring
    rw [prod_insert hp, hmul, ← Nat.modEq_and_modEq_iff_modEq_mul hcop, ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun q hq => by
        rcases mem_insert.mp hq with rfl | hq'
        · exact h3
        · exact h2 q hq'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun q hq => h2 q (mem_insert_of_mem hq)⟩, h2 p (mem_insert_self p S)⟩

/-- Projection of the global class to the sub-modulus `Q(S)`. -/
theorem modEq_coherent_iff (x w : ℕ) (i : Owner) (r : ℕ) (ω : Colour x w i) (hw : 0 < w)
    (S : Finset (Index x w)) (m : ℕ) :
    Nat.ModEq (w * ∏ p ∈ S, p.val) m (coherent x w i r ω hw) ↔
      Nat.ModEq w m (r + shift i) ∧
        ∀ p ∈ S, Nat.ModEq p.val m (ownerResidue p.val i (ω p)) := by
  rw [modEq_w_prod_iff]
  obtain ⟨hW, hp⟩ := coherent_modEq x w i r ω hw
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans hW, fun p hpS => (h2 p hpS).trans (hp p)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans hW.symm, fun p hpS => (h2 p hpS).trans (hp p).symm⟩

/-- The owner residue is exactly the translated congruence `p ∣ n + h_{owner}`
read at `m = n + h_i`. -/
theorem modEq_ownerResidue_iff {p : ℕ} [NeZero p] (i : Owner) (k : Others i) (n : ℕ)
    (hk : shift k.val ≤ p) :
    Nat.ModEq p (n + shift i) (ownerResidue p i k) ↔ p ∣ n + shift k.val := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have hcast : ((ownerResidue p i k : ℕ) : ZMod p) =
      (shift i : ZMod p) - (shift k.val : ZMod p) := by
    rw [ownerResidue, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
    ring
  rw [hcast, Nat.cast_add, sub_eq_add_neg]
  constructor
  · intro h
    have h' : (n : ZMod p) = -(shift k.val : ZMod p) := by
      rw [add_comm (n : ZMod p) (shift i : ZMod p)] at h
      exact add_left_cancel h
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h'
    exact h'
  · intro h
    have h' : (n : ZMod p) = -(shift k.val : ZMod p) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact h
    rw [h']
    exact add_comm _ _

/-- The owner residue is a unit class: `p > 168` and `h_{owner} < p`. -/
theorem ownerResidue_ne_zero {p : ℕ} (hp : 168 < p) (i : Owner) (k : Others i) :
    ownerResidue p i k ≠ 0 := by
  have hk : shift k.val ≤ 168 := Local.shift_bound k.val
  have hk' : shift k.val < p := lt_of_le_of_lt hk hp
  unfold ownerResidue
  omega

end
end PrimeGap37.ExtF
