import Target168PreSPeel

/-! Bilinear §§5–6. Exact finite disintegration of Outer.rightEnergy
at an actual chosen divisor of each r. Keep the maximal-gcd mask
inside both signed frequency sums, where ExtG will use it. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening

variable {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o y : Outer.Label} {χ : Palette G} {t t' : Entry} {δ : ℕ}

theorem opened_sum [NeZero o.1] (held : Held V S G) (ht : t ∈ cells S χ dual V o y)
    (hu : t' ∈ cells S χ dual V o y) (hd : δ ∣ y.1)
    (N C : ℝ) (φ : ℝ → ℝ) (α i j : ℕ) (ℓ h h' : ℤ) :
    shortSum dual V o y t t' N C φ α i j ℓ h h' =
      ∑ E₁ ∈ δ.divisors, ∑ E₂ ∈ (joined dual V y t t'/δ).divisors,
        if (detPair dual V t t' h h').natAbs.gcd (joined dual V y t t') = E₁*E₂ then
          opened (o:=o) dual V y t t' δ E₁ E₂ N C φ α i j ℓ h h' else 0 := by
  let b := (detPair dual V t t' h h').natAbs
  let L := joined dual V y t t'/δ
  have hp := Nat.pos_of_dvd_of_pos hd (row_nonzero held ht).2.1
  have he : δ*L = joined dual V y t t' := Nat.mul_div_cancel' (row_factor hp hd dual V t t').1
  have hs : Squarefree (δ*L) := he.symm ▸ (joined_valid held ht hu).1.of_mul_right
  have hr {E₁ E₂ : ℕ} (h₁ : E₁ ∣ δ) (h₂ : E₂ ∣ L) :
      b.gcd (joined dual V y t t') = E₁*E₂ ↔ E₁ = b.gcd δ ∧ E₂ = b.gcd L := by
    rw [← he]
    exact gcd_label hs h₁ h₂ b
  have h₁ := Nat.gcd_dvd_right b δ
  have h₂ := Nat.gcd_dvd_right b L
  rw [sum_eq_single_of_mem (b.gcd δ) (Nat.mem_divisors.mpr ⟨h₁,hp.ne'⟩)]
  · rw [sum_eq_single_of_mem (b.gcd L) (Nat.mem_divisors.mpr ⟨h₂,hs.of_mul_right.ne_zero⟩)]
    · have hE := (hr h₁ h₂).mpr ⟨rfl,rfl⟩
      rw [ite_eq_left hE]
      exact opened_eq held ht hu hd h₁ h₂ N C φ α i j ℓ h h' hE
    · intro E₂ h₂' hne
      exact ite_eq_right fun heq => hne ((hr h₁ (Nat.mem_divisors.mp h₂').1).mp heq).2
  · intro E₁ h₁' hne
    refine sum_eq_zero fun E₂ h₂' => ?_
    exact ite_eq_right fun heq => hne ((hr (Nat.mem_divisors.mp h₁').1 (Nat.mem_divisors.mp h₂').1).mp heq).1

def peeledEnergy (S : Finset Member) {G : ℕ} (χ : Palette G) (dual : Bool)
    (V : Member → ℕ) (o : Outer.Label) [NeZero o.1] (pick : ℕ → ℕ) (z : Member → ℂ)
    (A M N C : ℝ) (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (α i j : ℕ) (ℓ : ℤ) :=
  ∑ y ∈ rows S χ dual V o, ∑ t ∈ cells S χ dual V o y, ∑ t' ∈ cells S χ dual V o y,
    ∑ E₁ ∈ (pick y.1).divisors, ∑ E₂ ∈ (joined dual V y t t'/pick y.1).divisors,
      ∑ h ∈ frequencies A o, ∑ h' ∈ frequencies A o,
        if (detPair dual V t t' h h').natAbs.gcd (joined dual V y t t') = E₁*E₂ then
          pairCoef χ z t t' M ψ h h' *
            opened (o:=o) dual V y t t' (pick y.1) E₁ E₂ N C φ α i j ℓ h h' else 0

theorem frequency_swap (I J : Finset ℕ) (F : Finset ℤ) (g : ℕ → ℕ → ℤ → ℤ → ℂ) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ h ∈ F, ∑ h' ∈ F, g i j h h') =
      ∑ h ∈ F, ∑ h' ∈ F, ∑ i ∈ I, ∑ j ∈ J, g i j h h' := by
  have he := sum_comm (s:=I ×ˢ J) (t:=F ×ˢ F)
    (f:=fun a b => g a.1 a.2 b.1 b.2)
  simp only [sum_product] at he
  exact he

set_option maxHeartbeats 1100000 in
theorem right_peeled [NeZero o.1] {α i j : ℕ} (held : Held V S G)
    (hα : α.Coprime G) (hi : i.Coprime G) (hj : j.Coprime G) (pick : ℕ → ℕ)
    (hp : ∀ m ∈ S, pick m.2 ∣ m.2)
    (χ : Palette G) (dual : Bool) (z : Member → ℂ) (A M N C : ℝ)
    (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (ℓ : ℤ) :
    (rightEnergy S χ dual V o z A M N C ψ φ α i j ℓ:ℂ) =
      peeledEnergy S χ dual V o pick z A M N C ψ φ α i j ℓ := by
  rw [right_exact held hα hi hj,peeledEnergy]
  refine sum_congr rfl fun y _ => ?_
  unfold rowValue
  refine sum_congr rfl fun t ht => sum_congr rfl fun t' ht' => ?_
  have hd := hp _ (mem_entries.mp (row_facts ht).1).1
  rw [(row_facts ht).2.2.2.1] at hd
  let I := (pick y.1).divisors
  let J := (joined dual V y t t'/pick y.1).divisors
  let F := frequencies A o
  rw [frequency_swap I J F]
  refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
  rw [opened_sum held ht ht' hd]
  simp only [I,J,mul_sum,mul_ite,mul_zero]

#print axioms opened_sum
#print axioms frequency_swap
#print axioms right_peeled
end PrimeGap37.PreS
end

/-! Outer §19. A single witness for the full box and both entries
of each row, independent of all palettes, offsets and frequencies.
It supplies AtRow for every divisor before the determinant test. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Bilinear

variable {S : Finset Member} {V D : Member → ℕ} {G x W : ℕ} {γ D₀ : ℝ}
    {dual : Bool} {o y : Outer.Label} {χ : Palette G} {t t' : Entry}
    {p : Scales drift} {pick : ℕ → ℕ}

structure Choice (S : Finset Member) (D : Member → ℕ) (D₀ : ℝ) (pick : ℕ → ℕ) : Prop where
  valid : ∀ m ∈ S, pick m.2 ∣ m.2 ∧
    D₀ ≤ (pick m.2:ℝ) ∧ (pick m.2:ℝ) ≤ 2*D₀ ∧ ∃ n ∈ S, n.2=m.2 ∧ D n=pick m.2

theorem choose_all (held : Held V S G)
    (hr : ∀ m ∈ S, retain x W γ dual m (V m) (D m))
    (hd : ∀ m ∈ S, D₀ ≤ (D m:ℝ) ∧ (D m:ℝ) ≤ 2*D₀) :
    ∃ pick : ℕ → ℕ, Choice S D D₀ pick ∧
      ∀ (χ : Palette G) (o : Outer.Label) [NeZero o.1] (z : Member → ℂ)
        (A M N C : ℝ) (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (α i j : ℕ) (ℓ : ℤ),
        α.Coprime G → i.Coprime G → j.Coprime G →
        (rightEnergy S χ dual V o z A M N C ψ φ α i j ℓ:ℂ) =
          peeledEnergy S χ dual V o pick z A M N C ψ φ α i j ℓ := by
  obtain ⟨f,hf⟩ := common_inner hr hd
  exact ⟨f,⟨hf⟩,fun χ _ _ z A M N C ψ φ _ _ _ ℓ hα hi hj =>
    right_peeled held hα hi hj f (fun m hm => (hf m hm).1) χ dual z A M N C ψ φ ℓ⟩

theorem Choice.facts (c : Choice S D D₀ pick) (ht : t ∈ cells S χ dual V o y) :
    pick y.1 ∣ y.1 ∧ D₀ ≤ (pick y.1:ℝ) ∧ (pick y.1:ℝ) ≤ 2*D₀ := by
  have hd := c.valid _ (mem_entries.mp (row_facts ht).1).1
  rw [(row_facts ht).2.2.2.1] at hd
  exact ⟨hd.1,hd.2.1,hd.2.2.1⟩

theorem Choice.actual (c : Choice S D p.D pick) (a : Assigned p S V G dual o)
    (ht : t ∈ cells S χ dual V o y) (hu : t' ∈ cells S χ dual V o y)
    {E₁ : ℕ} (h₁ : E₁ ∣ pick y.1) :
    ∃ u : AtRow a χ (y.1/pick y.1) y.2.1 y.2.2 (column dual V t) (column dual V t')
        E₁ (pick y.1/E₁), u.t = t ∧ u.t' = t' := by
  obtain ⟨h,hl,hh⟩ := c.facts ht
  have hr : (y.1/pick y.1*(E₁*(pick y.1/E₁)),y.2.1,y.2.2) = y := by
    rw [Nat.mul_div_cancel' h₁,Nat.div_mul_cancel h]
  exact ⟨⟨t,t',hr.symm ▸ ht,hr.symm ▸ hu,rfl,rfl,by rw [Nat.mul_div_cancel' h₁]; exact hl,
    by rw [Nat.mul_div_cancel' h₁]; exact hh⟩,rfl,rfl⟩

theorem row_unique {a : Assigned p S V G dual o} {r₀ s₁ s₂ w w' E₁ d : ℕ}
    (u v : AtRow a χ r₀ s₁ s₂ w w' E₁ d) : u = v := by
  have h := cells_inj a.held u.left v.left (u.first.trans v.first.symm)
  have h' := cells_inj a.held u.right v.right (u.second.trans v.second.symm)
  cases u
  cases v
  cases h
  cases h'
  rfl

#print axioms choose_all
#print axioms Choice.facts
#print axioms Choice.actual
#print axioms row_unique
end PrimeGap37.PreS
end
