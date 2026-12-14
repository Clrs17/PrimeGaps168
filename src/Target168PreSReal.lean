import Target168PreSSpan

/-! Bilinear §§5–6. Recover the actual period, coprimality and a single
owner pair for all rows in a group. In particular localRoot and localShift
are taken directly from Outer.short_split. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Bilinear PeriodFront.Window

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o : Outer.Label} (a : Assigned p S V G dual o) (χ : Palette G)

structure AtRow (a : Assigned p S V G dual o) (χ : Palette G) (r₀ s₁ s₂ w w' E₁ d : ℕ) where
  t : Entry
  t' : Entry
  left : t ∈ cells S χ dual V o (r₀*(E₁*d),s₁,s₂)
  right : t' ∈ cells S χ dual V o (r₀*(E₁*d),s₁,s₂)
  first : column dual V t = w
  second : column dual V t' = w'
  lower : p.D ≤ ((E₁*d:ℕ):ℝ)
  upper : ((E₁*d:ℕ):ℝ) ≤ 2*p.D

variable {a χ} {r₀ s₁ s₂ w w' E₁ E₂ d d' : ℕ}
    (u : AtRow a χ r₀ s₁ s₂ w w' E₁ d)

include u
theorem AtRow.period (hd : E₂ ∣ lzero r₀ s₁ s₂ w w') :
    joined dual V (r₀*(E₁*d),s₁,s₂) u.t u.t' =
      (E₁*E₂)*(groupM r₀ s₁ s₂ w w' E₂*d) := by
  rw [joined,u.first,u.second]
  dsimp only
  have hx : E₂*groupM r₀ s₁ s₂ w w' E₂ = r₀*s₁*s₂*Nat.lcm w w' := Nat.mul_div_cancel' hd
  rw [mul_assoc E₁,← mul_assoc E₂,hx]
  ring

theorem AtRow.valid (hd : E₂ ∣ lzero r₀ s₁ s₂ w w') :
    let L := (E₁*E₂)*(groupM r₀ s₁ s₂ w w' E₂*d)
    Squarefree L ∧ p.c.Coprime L ∧ groupM r₀ s₁ s₂ w w' E₂*d ∣ G := by
  obtain ⟨hs,hg⟩ := joined_valid a.held u.left u.right
  rw [u.period hd,← a.c] at hs hg
  exact ⟨hs.of_mul_right,Nat.coprime_of_squarefree_mul hs,
    dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_left _ _) hg)⟩

theorem AtRow.sizes :
    p.R/2 ≤ (r₀:ℝ)*p.D ∧ (r₀:ℝ)*p.D ≤ 2*p.R := by
  have hr := a.r _ (mem_entries.mp (row_facts u.left).1).1
  rw [(row_facts u.left).2.2.2.1] at hr
  simp only [Nat.cast_mul] at hr
  exact rzero_size p (d:=E₁*d) (by simpa using hr.1) (by simpa using hr.2) u.lower u.upper

theorem AtRow.pair : Pair p s₁ s₂ w w' := by
  have h := a.pair u.left u.right
  rw [u.first,u.second] at h
  exact h

theorem AtRow.owners (v : AtRow a χ r₀ s₁ s₂ w w' E₁ d') :
    owner₁ u.t u.t' = owner₁ v.t v.t' ∧ owner₂ u.t u.t' = owner₂ v.t v.t' := by
  have h := same_column a.held u.left v.left rfl (u.first.trans v.first.symm)
  have h' := same_column a.held u.right v.right rfl (u.second.trans v.second.symm)
  exact ⟨congrArg₂ (· * ·) h.1 h'.1,congrArg₂ (· * ·) h.2 h'.2⟩

theorem AtRow.lengths (h₁ : 0 < E₁) :
    groupD' p.D E₁ ≤ (d:ℝ) ∧ (d:ℝ) ≤ 2*groupD' p.D E₁ := by
  have hp : 0 < (E₁:ℝ) := by positivity
  unfold groupD'
  rw [div_le_iff₀ hp,← mul_div_assoc,le_div_iff₀ hp,mul_comm (d:ℝ)]
  exact ⟨by simpa using u.lower,by simpa using u.upper⟩
omit u

#print axioms AtRow.period
#print axioms AtRow.valid
#print axioms AtRow.sizes
#print axioms AtRow.pair
#print axioms AtRow.owners
#print axioms AtRow.lengths
end PrimeGap37.PreS
end
