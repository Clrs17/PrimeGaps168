import Target168PreHighCells
/-! Whole prime-power part, not gcd: for a fixed admissible removed
triple the only remaining variable frequency condition is coprimality
of the integer product with the original modulus. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

theorem part_iff {n d q : ℕ} (hd : 0 < d) (hn : 0 < n) (hq : 0 < q)
    (hs : d.primeFactors ⊆ q.primeFactors) :
    part q n = d ↔ d ∣ n ∧ (n/d).Coprime q := by
  constructor
  · rintro rfl
    exact ⟨part_dvd _ _,remainder_unit hq.ne' hn⟩
  rintro ⟨hdiv,hunit⟩
  have hr := Nat.div_pos (Nat.le_of_dvd hn hdiv) hd
  have hj := (Nat.disjoint_primeFactors hr.ne' hq.ne').mpr hunit
  have he : (part q n).factorization = d.factorization := by
    ext p
    rw [part_valuation]
    by_cases hp : p ∈ q.primeFactors
    · have hu : (n/d).factorization p = 0 := by
        by_contra hh
        have hh' : p ∈ (n/d).primeFactors := by
          rwa [← Nat.support_factorization,Finsupp.mem_support_iff]
        exact disjoint_left.mp hj hh' hp
      have hmul := Nat.factorization_mul hd.ne' hr.ne'
      rw [Nat.mul_div_cancel' hdiv] at hmul
      rw [ite_eq_left hp,hmul,Finsupp.add_apply,hu,add_zero]
    rw [ite_eq_right hp]
    by_contra hh
    apply hp
    apply hs
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    exact Ne.symm hh
  have hu := (part_pos q hn).ne'
  exact Nat.dvd_antisymm ((Nat.factorization_le_iff_dvd hu hd.ne').mp he.le)
    ((Nat.factorization_le_iff_dvd hd.ne' hu).mp he.ge)

def residualAbs (t : Triple) (h : Fourier) :=
  h.h₁.natAbs/t.1.val * (h.h₂.natAbs/t.2.1.val) * (h.h₃.natAbs/t.2.2.val)

def divides (t : Triple) (h : Fourier) : Prop :=
  t.1.val ∣ h.h₁.natAbs ∧ t.2.1.val ∣ h.h₂.natAbs ∧ t.2.2.val ∣ h.h₃.natAbs

theorem exact_mask (Z : Physical) (h f : Fourier) :
    triple Z h = triple Z f ↔
    divides (triple Z f) h ∧ (residualAbs (triple Z f) h).Coprime Z.Q := by
  have hp := Nat.pos_of_ne_zero Z.squarefree.ne_zero
  have a := part_iff (f.b₁_pos Z) (Int.natAbs_pos.mpr h.nz₁) hp (part_support _ _)
  have c := part_iff (f.b₂_pos Z) (Int.natAbs_pos.mpr h.nz₂) hp (part_support _ _)
  have d := part_iff (f.b₃_pos Z) (Int.natAbs_pos.mpr h.nz₃) hp (part_support _ _)
  rw [divides,residualAbs,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
  have he : triple Z h = triple Z f ↔
      part Z.Q h.h₁.natAbs = f.b₁ Z ∧ part Z.Q h.h₂.natAbs = f.b₂ Z ∧
      part Z.Q h.h₃.natAbs = f.b₃ Z := by
    constructor
    · intro h'
      exact ⟨congrArg (fun t : Triple => t.1.val) h',
        congrArg (fun t : Triple => t.2.1.val) h',congrArg (fun t : Triple => t.2.2.val) h'⟩
    rintro ⟨h1,h2,h3⟩
    exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
  rw [he,a,c,d]
  exact ⟨fun ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5,h6⟩ => ⟨⟨h1,h3,h5⟩,⟨h2,h4⟩,h6⟩,
    fun ⟨⟨h1,h2,h3⟩,⟨h4,h5⟩,h6⟩ => ⟨⟨h1,h4⟩,⟨h2,h5⟩,h3,h6⟩⟩

#print axioms part_iff
#print axioms exact_mask

end PrimeGap37.PreDiv
end
