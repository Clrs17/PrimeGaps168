import Target168ExtFClass

/-! target168_rough_colouring.md §1. The assignment condition of a
colouring, the zero-amplitude cases (empty owner on a true leg, and a
double hit with two different owners), and the exact finite transfer
from `uses` to the projection of the global coherent class on
`Q(support e)`.  The window, the true-position mask, the unit centre
and the label are the original objects of
`formal/Target168GateAuditCenterLimit.lean`. -/

open Finset
open scoped Classical

namespace PrimeGap37.ExtF

open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Others)
open Local (Index)
open GateAuditOrdinary (cut)
open RoughHilbert (rough)
open GateAuditWindow (short)
open GateAuditCenter (Hits support product modulus Word Key amp share compatible uses
  fired accepts discrepancy label window weight Test off_rough mem_support forces_compatible)

noncomputable section

/-- A colouring `ω` is assigned to the pair `(a,b)` and the hit table `e`
when every true leg carries the owner `ω p`.  A double hit at `p` then
forces both legs to the same owner. -/
def assigned {x w : ℕ} {i : Owner} (ω : Colour x w i) (a b : Word x w i) (e : Hits x w) : Prop :=
  ∀ p : Index x w, ((e p).1 = true → a p = some (ω p)) ∧ ((e p).2 = true → b p = some (ω p))

/-- A fixed owner of the detected axis, used only off the support. -/
def anyOther (i : Owner) : Others i :=
  ⟨⟨(i.val + 1) % 37, Nat.mod_lt _ (by decide)⟩, by
    intro h
    have hv : (i.val + 1) % 37 = i.val := congrArg Fin.val h
    have := i.isLt
    omega⟩

theorem card_others (i : Owner) : Fintype.card (Others i) = 36 := by
  have h : Fintype.card (Others i) = Fintype.card (Owner) - 1 := by simp [Others]
  rw [h]
  simp [Owner]

theorem mem_support_of_left {x w : ℕ} {e : Hits x w} {p : Index x w} (h : (e p).1 = true) :
    p ∈ support e := by
  rw [mem_support]
  intro he
  have h' : (e p).1 = false := by rw [he]
  rw [h'] at h
  exact Bool.noConfusion h

theorem mem_support_of_right {x w : ℕ} {e : Hits x w} {p : Index x w} (h : (e p).2 = true) :
    p ∈ support e := by
  rw [mem_support]
  intro he
  have h' : (e p).2 = false := by rw [he]
  rw [h'] at h
  exact Bool.noConfusion h

theorem hit_of_mem_support {x w : ℕ} {e : Hits x w} {p : Index x w} (h : p ∈ support e) :
    (e p).1 = true ∨ (e p).2 = true := by
  rw [mem_support] at h
  by_contra hnn
  have h1 : (e p).1 = false := Bool.eq_false_iff.mpr (fun hb => hnn (Or.inl hb))
  have h2 : (e p).2 = false := Bool.eq_false_iff.mpr (fun hb => hnn (Or.inr hb))
  exact h (Prod.ext h1 h2)

/-- A true leg without an owner has zero amplitude. -/
theorem amp_eq_zero_of_empty_left {x w : ℕ} {i : Owner} (a b : Word x w i) (e : Hits x w)
    (p : Index x w) (h1 : (e p).1 = true) (h2 : a p = none) : amp a b e = 0 := by
  refine prod_eq_zero (mem_univ p) ?_
  simp [weight, h1, h2]

/-- Symmetric statement for the second leg. -/
theorem amp_eq_zero_of_empty_right {x w : ℕ} {i : Owner} (a b : Word x w i) (e : Hits x w)
    (p : Index x w) (h1 : (e p).2 = true) (h2 : b p = none) : amp a b e = 0 := by
  refine prod_eq_zero (mem_univ p) ?_
  simp [weight, h1, h2]

/-- A double hit with two different owners is incompatible: no `n` satisfies
the hit table and the unit centre is exactly zero, so the whole
discrepancy vanishes. -/
theorem discrepancy_eq_zero_of_split {x w : ℕ} {i : Owner}
    (hp : ∀ p : Index x w, 168 < p.val) (q : Test) (r : ℕ)
    (a b : Word x w i) (e : Hits x w) (p : Index x w)
    (h1 : (e p).1 = true) (h2 : (e p).2 = true) (hne : a p ≠ b p) :
    discrepancy q i r a b e = 0 := by
  have hnc : ¬ compatible a b e := fun hc => hne (hc p h1 h2)
  have hnu : ∀ n, ¬ uses n a b e := fun n h => hnc (forces_compatible hp h)
  simp [discrepancy, hnu, share, hnc]

private theorem modEq_ownerResidue_iff' {p : ℕ} (hp : p ≠ 0) (i : Owner) (k : Others i) (n : ℕ)
    (hk : shift k.val ≤ p) :
    Nat.ModEq p (n + shift i) (ownerResidue p i k) ↔ p ∣ n + shift k.val :=
  @modEq_ownerResidue_iff p ⟨hp⟩ i k n hk

/-- The fired condition of one leg is exactly the owner congruence of the
coherent class read at `n + h_i`. -/
theorem fired_iff {x w : ℕ} {i : Owner} (p : Index x w) (n : ℕ) (ω : Colour x w i)
    (a : Key i) (s : Bool) (hs : s = true → a = some (ω p)) (hp : 168 < p.val) :
    fired p.val n a s ↔
      (s = true → Nat.ModEq p.val (n + shift i) (ownerResidue p.val i (ω p))) := by
  have hk : shift (ω p).val ≤ p.val := (Local.shift_bound (ω p).val).trans hp.le
  have hmod := modEq_ownerResidue_iff' (Local.is_prime p).ne_zero i (ω p) n hk
  constructor
  · intro hf hs'
    obtain ⟨k, hk', hdvd⟩ := hf hs'
    rw [hs hs'] at hk'
    injection hk' with hk''
    subst hk''
    exact hmod.mpr hdvd
  · intro hf hs'
    exact ⟨ω p, hs hs', hmod.mp (hf hs')⟩

theorem modEq_modulus_w {x w : ℕ} (m a : ℕ) (e : Hits x w)
    (h : Nat.ModEq (modulus e) m a) : Nat.ModEq w m a := by
  rw [modulus, product] at h
  exact ((modEq_w_prod_iff (support e) m a).mp h).1

/-- Under an assigned colouring, `uses` is exactly membership of the
projection of the global coherent class to `Q(support e)`. -/
theorem uses_iff_class {x w : ℕ} {i : Owner} (hp : ∀ p : Index x w, 168 < p.val) (hw : 0 < w)
    (r : ℕ) (ω : Colour x w i) (a b : Word x w i) (e : Hits x w)
    (h : assigned ω a b e) (n : ℕ) (hn : Nat.ModEq w n r) :
    uses n a b e ↔ Nat.ModEq (modulus e) (n + shift i) (coherent x w i r ω hw) := by
  have hmod : modulus e = w * ∏ p ∈ support e, p.val := rfl
  rw [hmod, modEq_coherent_iff x w i r ω hw (support e)]
  constructor
  · intro hu
    refine ⟨hn.add_right (shift i), fun p hpS => ?_⟩
    rcases hit_of_mem_support hpS with h1 | h2
    · exact (fired_iff p n ω (a p) (e p).1 (h p).1 (hp p)).mp ((hu p).1) h1
    · exact (fired_iff p n ω (b p) (e p).2 (h p).2 (hp p)).mp ((hu p).2) h2
  · rintro ⟨_, hpS⟩ p
    refine ⟨?_, ?_⟩
    · exact (fired_iff p n ω (a p) (e p).1 (h p).1 (hp p)).mpr
        (fun h1 => hpS p (mem_support_of_left h1))
    · exact (fired_iff p n ω (b p) (e p).2 (h p).2 (hp p)).mpr
        (fun h2 => hpS p (mem_support_of_right h2))

/-- The colouring discrepancy `D_T(ω,S)`: the coherent progression sum minus
the unit-centre mean, over the original shifted window with the original
label. -/
def classDiscrepancy (q : Test) (i : Owner) (x w r : ℕ) (ω : Colour x w i) (hw : 0 < w)
    (S : Finset (Index x w)) : ℝ :=
  (∑ m ∈ window i x, if Nat.ModEq (w * ∏ p ∈ S, p.val) m (coherent x w i r ω hw)
      then label q x m else 0) -
  (∑ m ∈ window i x,
      (if Nat.Coprime m (w * ∏ p ∈ S, p.val)
        then 1 / (Nat.totient (w * ∏ p ∈ S, p.val) : ℝ) else 0) * label q x m)

/-- The bijection `m = n + h_i` moves the short wheel window onto the shifted
integer window, with the wheel condition read at `m`. -/
theorem sum_short_shift {x w r : ℕ} (i : Owner) (g : ℕ → ℝ) :
    (∑ n ∈ short x w r, g (n + shift i)) =
      ∑ m ∈ Icc (x + shift i) (2*x - 168 + shift i),
        if Nat.ModEq w m (r + shift i) then g m else 0 := by
  have himg : (short x w r).image (fun n => n + shift i) =
      (Icc (x + shift i) (2*x - 168 + shift i)).filter
        (fun m => Nat.ModEq w m (r + shift i)) := by
    ext m
    simp only [mem_image, short, mem_filter, mem_Icc]
    constructor
    · rintro ⟨n, ⟨⟨hlo, hhi⟩, hn⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hn.add_right (shift i)⟩
    · rintro ⟨⟨hlo, hhi⟩, hm⟩
      refine ⟨m - shift i, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      have hmm : (m - shift i) + shift i = m := Nat.sub_add_cancel (by omega)
      rw [← hmm] at hm
      exact hm.add_right_cancel' (shift i)
  have hsum : (∑ n ∈ short x w r, g (n + shift i)) =
      ∑ m ∈ (short x w r).image (fun n => n + shift i), g m := by
    refine (Finset.sum_image ?_).symm
    intro n _ n' _ h
    have h' : n + shift i = n' + shift i := h
    omega
  rw [hsum, himg, sum_filter]

theorem share_eq_of_compatible {x w : ℕ} {i : Owner} (m : ℕ) (a b : Word x w i) (e : Hits x w)
    (hc : compatible a b e) :
    share m a b e =
      if Nat.Coprime m (modulus e) then 1 / (Nat.totient (modulus e) : ℝ) else 0 := by
  simp [share, hc]

/-- The finite transfer: for an assigned colouring the original discrepancy
is exactly the colouring discrepancy `D_T(ω, support e)`. -/
theorem discrepancy_eq_class {x w : ℕ} {i : Owner} (q : Test) (r : ℕ)
    (hx : 1 < x) (hw : 0 < w) (hp : ∀ p : Index x w, 168 < p.val)
    (ω : Colour x w i) (a b : Word x w i) (e : Hits x w) (h : assigned ω a b e) :
    discrepancy q i r a b e = classDiscrepancy q i x w r ω hw (support e) := by
  have hc : compatible a b e := by
    intro p h1 h2
    obtain ⟨ha, hb⟩ := h p
    rw [ha h1, hb h2]
  have hmod : modulus e = w * ∏ p ∈ support e, p.val := rfl
  have hfirst : (∑ n ∈ short x w r, if uses n a b e then label q x (n + shift i) else 0) =
      ∑ m ∈ window i x,
        if Nat.ModEq (w * ∏ p ∈ support e, p.val) m (coherent x w i r ω hw)
          then label q x m else 0 := by
    have hstep : (∑ n ∈ short x w r, if uses n a b e then label q x (n + shift i) else 0) =
        ∑ n ∈ short x w r,
          if Nat.ModEq (modulus e) (n + shift i) (coherent x w i r ω hw)
            then label q x (n + shift i) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have hn' : Nat.ModEq w n r := (mem_filter.mp hn).2
      have heq : uses n a b e ↔ Nat.ModEq (modulus e) (n + shift i) (coherent x w i r ω hw) :=
        uses_iff_class hp hw r ω a b e h n hn'
      by_cases hu : uses n a b e
      · rw [ite_eq_left hu, ite_eq_left (heq.mp hu)]
      · rw [ite_eq_right hu, ite_eq_right (fun h' => hu (heq.mpr h'))]
    rw [hstep]
    rw [sum_short_shift i (fun m =>
      if Nat.ModEq (modulus e) m (coherent x w i r ω hw) then label q x m else 0)]
    rw [hmod]
    have hA : (∑ m ∈ Icc (x + shift i) (2*x - 168 + shift i),
        if Nat.ModEq w m (r + shift i) then
          (if Nat.ModEq (w * ∏ p ∈ support e, p.val) m (coherent x w i r ω hw)
            then label q x m else 0)
        else 0) =
      ∑ m ∈ Icc (x + shift i) (2*x - 168 + shift i),
        if Nat.ModEq (w * ∏ p ∈ support e, p.val) m (coherent x w i r ω hw)
          then label q x m else 0 := by
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : Nat.ModEq (w * ∏ p ∈ support e, p.val) m (coherent x w i r ω hw)
      · have hw' : Nat.ModEq w m (r + shift i) :=
          ((modEq_w_prod_iff (support e) m (coherent x w i r ω hw)).mp hm).1.trans
            (coherent_modEq x w i r ω hw).1
        rw [ite_eq_left hw', ite_eq_left hm]
      · by_cases hw' : Nat.ModEq w m (r + shift i)
        · rw [ite_eq_left hw', ite_eq_right hm]
        · rw [ite_eq_right hw', ite_eq_right hm]
    rw [hA, window, sum_filter]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hlo, _⟩ := mem_Icc.mp hm
    by_cases hr : rough (cut x .small) m
    · rw [ite_eq_left hr]
    · rw [ite_eq_right hr, (off_rough q w hx (by omega) hr).2]
      simp
  have hsecond : (∑ m ∈ window i x, share m a b e * label q x m) =
      ∑ m ∈ window i x,
        (if Nat.Coprime m (w * ∏ p ∈ support e, p.val)
          then 1 / (Nat.totient (w * ∏ p ∈ support e, p.val) : ℝ) else 0) * label q x m := by
    refine sum_congr rfl fun m _ => ?_
    rw [share_eq_of_compatible m a b e hc]
    rfl
  rw [discrepancy, hfirst, hsecond]
  rfl

#print axioms card_others
#print axioms amp_eq_zero_of_empty_left
#print axioms amp_eq_zero_of_empty_right
#print axioms discrepancy_eq_zero_of_split
#print axioms fired_iff
#print axioms uses_iff_class
#print axioms classDiscrepancy
#print axioms sum_short_shift
#print axioms discrepancy_eq_class

end
end PrimeGap37.ExtF
