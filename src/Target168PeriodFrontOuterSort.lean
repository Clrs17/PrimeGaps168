import Target168PeriodFrontOuterColour

/-! target168_periodfront_outer.md §13. The assigned pieces after removing
the repeated primes. Given both row labels and the colour map, an actual
entry is uniquely determined by the integer product v₁ v₂. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront.Outer
open Bilinear

def pin (dual : Bool) (V : Member → ℕ) (t : Entry) :=
  if dual then V t.1 else 1

def outside (dual : Bool) (V : Member → ℕ) (t : Entry) :=
  (cross t, (pin dual V t).gcd (cross t), (V t.2).gcd (cross t))

def v₁ (dual : Bool) (V : Member → ℕ) (t : Entry) :=
  pin dual V t / (outside dual V t).2.1
def v₂ (dual : Bool) (V : Member → ℕ) (t : Entry) :=
  V t.2 / (outside dual V t).2.2
def row (dual : Bool) (V : Member → ℕ) (t : Entry) :=
  (t.1.2,first t / v₁ dual V t,second t / v₂ dual V t)
def column (dual : Bool) (V : Member → ℕ) (t : Entry) :=
  v₁ dual V t * v₂ dual V t

structure Held (V : Member → ℕ) (S : Finset Member) (G : ℕ) : Prop where
  pos : 0<G
  primes : ∀ p ∈ S, Squarefree (p.1*p.2)
  total : ∀ p ∈ S, p.1*p.2∣G
  piece : ∀ p ∈ S, V p ∣ p.1

variable {V : Member → ℕ} {S : Finset Member} {G : ℕ} {t t' : Entry}
    {χ : Palette G} {dual : Bool}

theorem Held.first_dvd (h : Held V S G) (ht : t ∈ entries S) : t.1.1∣G :=
  dvd_trans (dvd_mul_right _ _) (h.total _ (mem_entries.mp ht).1)

theorem Held.positive (h : Held V S G) (ht : t ∈ entries S) :
    0<t.1.1 ∧ 0<t.2.1 := by
  obtain ⟨h₁,h₂,_⟩ := mem_entries.mp ht
  exact ⟨Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos (h.total _ h₁) h.pos),
    Nat.pos_of_mul_pos_right (Nat.pos_of_dvd_of_pos (h.total _ h₂) h.pos)⟩

theorem Held.pieces (h : Held V S G) (dual : Bool) (ht : t ∈ entries S) :
    v₁ dual V t ∣ first t ∧ v₂ dual V t ∣ second t := by
  obtain ⟨h₁,h₂,_⟩ := mem_entries.mp ht
  have hp : pin dual V t∣t.1.1 := by
    unfold pin
    split
    · exact h.piece _ h₁
    · exact one_dvd _
  exact ⟨(moving_piece (h.primes _ h₁).of_mul_left hp (Nat.gcd_dvd_left _ t.2.1)
    (dvd_refl 1)).2.1,(moving_piece (h.primes _ h₂).of_mul_left
      (h.piece _ h₂) (Nat.gcd_dvd_right t.1.1 _) (dvd_refl 1)).2.1⟩

theorem Held.vpos (h : Held V S G) (dual : Bool) (ht : t ∈ entries S) :
    0<v₁ dual V t ∧ 0<v₂ dual V t := by
  obtain ⟨h₁,h₂⟩ := h.positive ht
  obtain ⟨hu,hv⟩ := h.pieces dual ht
  exact ⟨Nat.pos_of_dvd_of_pos hu (Nat.div_gcd_pos_of_pos_left _ h₁),
    Nat.pos_of_dvd_of_pos hv (Nat.div_gcd_pos_of_pos_right _ h₂)⟩

theorem Held.restore (h : Held V S G) (dual : Bool) (ht : t ∈ entries S) :
    t = (((outside dual V t).1 * ((row dual V t).2.1*v₁ dual V t), (row dual V t).1),
      ((outside dual V t).1 * ((row dual V t).2.2*v₂ dual V t), (row dual V t).1)) := by
  obtain ⟨hu,hv⟩ := h.pieces dual ht
  change t = ((cross t * ((first t / v₁ dual V t)*v₁ dual V t), t.1.2),
    (cross t * ((second t / v₂ dual V t)*v₂ dual V t), t.1.2))
  rw [Nat.div_mul_cancel hu,Nat.div_mul_cancel hv,first,second,cross,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact Prod.ext rfl (Prod.ext rfl (mem_entries.mp ht).2.2.symm)

theorem Held.separate (h : Held V S G) (dual : Bool)
    (ht : t ∈ entries S) (ht' : t' ∈ entries S)
    (hc : colour χ t ≠ 0) (hc' : colour χ t' ≠ 0) :
    (v₁ dual V t).Coprime (v₂ dual V t') :=
  ((cross_coprime h.pos (h.first_dvd ht) (h.positive ht').1 hc hc').of_dvd_left
    (h.pieces dual ht).1).of_dvd_right (h.pieces dual ht').2

theorem Held.distinct (h : Held V S G) (ht : t ∈ entries S) (ht' : t' ∈ entries S)
    (hc : colour χ t ≠ 0) (hc' : colour χ t' ≠ 0)
    (hd : outside dual V t = outside dual V t') (hr : row dual V t = row dual V t')
    (hw : column dual V t = column dual V t') : t=t' := by
  unfold column at hw
  have hv : v₁ dual V t = v₁ dual V t' :=
    Nat.dvd_antisymm
      ((h.separate dual ht ht' hc hc').dvd_of_dvd_mul_right (hw ▸ dvd_mul_right _ _))
      ((h.separate dual ht' ht hc' hc).dvd_of_dvd_mul_right (hw.symm ▸ dvd_mul_right _ _))
  have he := Nat.eq_of_mul_eq_mul_left (h.vpos dual ht').1
    (show v₁ dual V t' * v₂ dual V t = v₁ dual V t' * v₂ dual V t' by rwa [hv] at hw)
  refine (h.restore dual ht).trans (Eq.trans ?_ (h.restore dual ht').symm)
  rw [hd,hr,hv,he]

#print axioms Held.first_dvd
#print axioms Held.positive
#print axioms Held.pieces
#print axioms Held.vpos
#print axioms Held.restore
#print axioms Held.separate
#print axioms Held.distinct
end PrimeGap37.PeriodFront.Outer
