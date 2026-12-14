import Target168PreSLog

/-! Bilinear §§5–6 and Outer §§21–22. The full determinant gcd
has a unique split at the nominated divisor δ of the original row r.
Expand the entire right energy, including B = 0, at that split. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening

theorem gcd_label {δ L E₁ E₂ : ℕ} (hs : Squarefree (δ*L))
    (h₁ : E₁ ∣ δ) (h₂ : E₂ ∣ L) (b : ℕ) :
    b.gcd (δ*L) = E₁*E₂ ↔ E₁ = b.gcd δ ∧ E₂ = b.gcd L := by
  have hc := Nat.coprime_of_squarefree_mul hs
  rw [hc.gcd_mul b]
  constructor
  · intro he
    constructor
    · calc
        E₁ = (E₁*E₂).gcd δ := by
          rw [(hc.symm.of_dvd_left h₂).gcd_mul_right_cancel, Nat.gcd_eq_left h₁]
        _ = b.gcd δ := by
          rw [← he, (hc.symm.of_dvd_left (Nat.gcd_dvd_right b L)).gcd_mul_right_cancel,
            Nat.gcd_eq_left (Nat.gcd_dvd_right b δ)]
    · calc
        E₂ = (E₁*E₂).gcd L := by
          rw [(hc.of_dvd_left h₁).gcd_mul_left_cancel, Nat.gcd_eq_left h₂]
        _ = b.gcd L := by
          rw [← he, (hc.of_dvd_left (Nat.gcd_dvd_right b δ)).gcd_mul_left_cancel,
            Nat.gcd_eq_left (Nat.gcd_dvd_right b L)]
  · rintro ⟨rfl,rfl⟩
    rfl

variable {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o y : Outer.Label} {χ : Palette G} {t t' : Entry} {δ : ℕ}

def opened [NeZero o.1] (dual : Bool) (V : Member → ℕ) (y : Outer.Label)
    (t t' : Entry) (δ E₁ E₂ : ℕ) (N C : ℝ) (φ : ℝ → ℝ) (α i j : ℕ) (ℓ h h' : ℤ) :=
  let B := detPair dual V t t' h h'
  let L := joined dual V y t t'
  let M := L/δ/E₂
  let d := δ/E₁
  let A := localRoot (owner₁ t t') (owner₂ t t') α i j
  let ρ := localShift (owner₂ t t') (y.1/δ*E₁) ℓ
  ∑ b ∈ lines o.1 y.1 i j ℓ, face o.1 L y.1 b i j ℓ B *
    ∑ e ∈ (E₁*E₂).divisors, (ArithmeticFunction.moebius e:ℂ) *
      lineSum o.1 b M d (E₁*E₂) A ρ B e.primeFactors N C φ

theorem row_factor (hδ : 0 < δ) (hd : δ ∣ y.1) (dual : Bool) (V : Member → ℕ) (t t' : Entry) :
    δ ∣ joined dual V y t t' ∧
    joined dual V y t t' / δ = lzero (y.1/δ) y.2.1 y.2.2 (column dual V t) (column dual V t') := by
  have hx : joined dual V y t t' =
      δ * lzero (y.1/δ) y.2.1 y.2.2 (column dual V t) (column dual V t') := by
    rw [joined,lzero,← mul_assoc δ,← mul_assoc δ,← mul_assoc δ,Nat.mul_div_cancel' hd]
  exact ⟨by rw [hx]; exact dvd_mul_right _ _,by rw [hx,Nat.mul_div_cancel_left _ hδ]⟩

theorem opened_eq [NeZero o.1] (held : Held V S G) (ht : t ∈ cells S χ dual V o y)
    (hu : t' ∈ cells S χ dual V o y) (hd : δ ∣ y.1)
    {E₁ E₂ : ℕ} (h₁ : E₁ ∣ δ) (h₂ : E₂ ∣ joined dual V y t t' / δ)
    (N C : ℝ) (φ : ℝ → ℝ) (α i j : ℕ) (ℓ h h' : ℤ)
    (he : (detPair dual V t t' h h').natAbs.gcd (joined dual V y t t') = E₁*E₂) :
    shortSum dual V o y t t' N C φ α i j ℓ h h' =
      opened (o:=o) dual V y t t' δ E₁ E₂ N C φ α i j ℓ h h' := by
  have hp := Nat.pos_of_dvd_of_pos hd (row_nonzero held ht).2.1
  have hdy := (row_factor hp hd dual V t t').1
  have hr : δ/E₁*(y.1/δ*E₁) = y.1 := by
    rw [mul_comm (y.1/δ),← mul_assoc,Nat.div_mul_cancel h₁,Nat.mul_div_cancel' hd]
  let L := joined dual V y t t'
  have hl : L = (E₁*E₂)*(L/δ/E₂*(δ/E₁)) := by
    calc
      L = δ*(L/δ) := (Nat.mul_div_cancel' hdy).symm
      _ = (E₁*(δ/E₁))*(E₂*(L/δ/E₂)) := by rw [Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₂]
      _ = _ := by ring
  have hv := actual_split held ht hu hr hl he
  have hs := (joined_valid held ht hu).1.of_mul_right
  rw [show joined dual V y t t' = L by rfl, hl] at hs
  rw [short_split hr hl hv.2.1 hv.2.2.2.2.1]
  unfold opened
  dsimp only
  rw [←hl]
  exact sum_congr rfl fun b _ => congrArg (fun z =>
    face o.1 L y.1 b i j ℓ (detPair dual V t t' h h') * z)
      (masks_to_divisors hs.of_mul_left _ _ _ _ _ _ _ _ _ _)

#print axioms gcd_label
#print axioms row_factor
#print axioms opened_eq
end PrimeGap37.PreS
end
