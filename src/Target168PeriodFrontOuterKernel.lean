import Target168PeriodFrontOuterFace

/-! research/dhl37/research/dhl37/target168_periodfront_outer.md §§20–21. Each product
of two actual waves, on its true pair of signed representatives. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate SchwartzMap
namespace PrimeGap37.PeriodFront.Outer
open Opening Window

def detPair (dual : Bool) (V : Member → ℕ) (t t' : Entry) (h k : ℤ) :=
  let w := column dual V t
  let w' := column dual V t'
  h*(raiseBy w w':ℤ)-k*(raiseBy w' w:ℤ)

def physical (dual : Bool) (V : Member → ℕ) (o y : Label) (t t' : Entry)
    (a i j n : ℕ) (ℓ h k : ℤ) : ℂ :=
  let L := joined dual V y t t'
  let B := detPair dual V t t' h k
  if hc : o.1≠0 then
    letI : NeZero o.1 := ⟨hc⟩
    face o.1 L y.1 n i j ℓ B *
      poleProduct L 1 o.1 (owner₁ t t') (owner₂ t t') a i j y.1 ℓ B n
  else 0

def lifted (G : ℕ) (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) (y : Label)
    (t : Entry) (n : ℕ) (ℓ h : ℤ) :=
  firstWave M ψ a i j h t.1.1 t.2.1 y.1 (leftRep G n y.1 ℓ) (rightRep G n y.1 ℓ)

variable {S : Finset Member} {G : ℕ} {V : Member → ℕ}
  {χ : Palette G} {o y : Label} {t t' : Entry} {dual : Bool} {a i j : ℕ}

theorem row_nonzero (h : Held V S G) (ht : t ∈ cells S χ dual V o y) :
    0<o.1 ∧ 0<y.1 ∧ 0<t.1.1 ∧ 0<t.2.1 := by
  obtain ⟨he,_,hc,hr,_⟩ := row_facts ht
  have hp := h.positive he
  have hy := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos
    (h.total _ (mem_entries.mp he).1) h.pos)
  exact ⟨hc ▸ (show 0<cross t from Nat.gcd_pos_of_pos_left _ hp.1),hr ▸ hy,hp⟩

theorem lifted_pair (h : Held V S G)
    (ha : a.Coprime G) (hi : i.Coprime G) (hj : j.Coprime G)
    (ht : t ∈ cells S χ dual V o y) (ht' : t' ∈ cells S χ dual V o y)
    (M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (n : ℕ) (ℓ h₁ h₂ : ℤ) :
    lifted G M ψ a i j y t n ℓ h₁ * conj (lifted G M ψ a i j y t' n ℓ h₂) =
      (sample (period t) M ψ h₁ * conj (sample (period t') M ψ h₂)) *
        physical dual V o y t t' a i j n ℓ h₁ h₂ := by
  obtain ⟨hc,hr,h₁',h₂'⟩ := row_nonzero h ht
  obtain ⟨_,_,h₃',h₄'⟩ := row_nonzero h ht'
  obtain ⟨hs,hd⟩ := joined_valid h ht ht'
  let : NeZero o.1 := ⟨hc.ne'⟩
  let : NeZero y.1 := ⟨hr.ne'⟩
  let : NeZero t.1.1 := ⟨h₁'.ne'⟩
  let : NeZero t.2.1 := ⟨h₂'.ne'⟩
  let : NeZero t'.1.1 := ⟨h₃'.ne'⟩
  let : NeZero t'.2.1 := ⟨h₄'.ne'⟩
  let : NeZero (joined dual V y t t') := ⟨hs.of_mul_right.ne_zero⟩
  obtain ⟨hP,hQ,hcop⟩ := raised_period h ht ht'
  have hr₁ := (row_facts ht).2.2.2.1
  have hr₂ := (row_facts ht').2.2.2.1
  rw [period,hr₁] at hP
  rw [period,hr₂] at hQ
  obtain ⟨hL,hR⟩ := pair_sides h ht ht'
  have hz := paired_wave hL hR ha hi hj (one_mul y.1).symm
    (rep_signed h.pos n y.1 ℓ) hP hQ hcop (Nat.coprime_of_squarefree_mul hs)
    hs.of_mul_right M ψ h₁ h₂
  rw [face_rep h.pos (dvd_trans (dvd_mul_right _ _) hd),
    pole_rep (dvd_trans (dvd_mul_left _ _) hd)] at hz
  rw [period,period,hr₁,hr₂,physical,dite_eq_left hc.ne']
  exact hz

theorem physical_d {d s : ℕ} [NeZero o.1] (hr : d*s=y.1)
    (dual : Bool) (V : Member → ℕ) (t t' : Entry) (a i j n : ℕ) (ℓ h₁ h₂ : ℤ) :
    physical dual V o y t t' a i j n ℓ h₁ h₂ =
      face o.1 (joined dual V y t t') y.1 n i j ℓ (detPair dual V t t' h₁ h₂) *
      poleProduct (joined dual V y t t') d o.1 (owner₁ t t') (owner₂ t t') a i j s ℓ
        (detPair dual V t t' h₁ h₂) n := by
  rw [physical,dite_eq_left (NeZero.ne o.1),pole_restrict hr]

#print axioms row_nonzero
#print axioms lifted_pair
#print axioms physical_d
end PrimeGap37.PeriodFront.Outer

