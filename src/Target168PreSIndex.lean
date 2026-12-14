import Target168PreSEnergy

/-! Bilinear §§4–6. Replace the actual line residue by its number
in the finite solution set. This number ranges over fewer than κ
or exactly κ positions. The actual solution set, hence the numbering,
is constant on a fixed class d mod ce. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening

def residue (T : Finset ℕ) (m : ℕ) :=
  if h : m < T.card then (T.equivFin.symm ⟨m,h⟩).val else 0

theorem numbered (T : Finset ℕ) (f : ℕ → ℂ) :
    ∑ b ∈ T, f b = ∑ m ∈ range T.card, f (residue T m) := by
  symm
  refine sum_bij (fun m _ => residue T m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    rw [residue,dite_eq_left (mem_range.mp hm)]
    exact Subtype.property _
  · intro m hm n hn he
    rw [residue,residue,dite_eq_left (mem_range.mp hm),dite_eq_left (mem_range.mp hn)] at he
    exact congrArg Fin.val (T.equivFin.symm.injective (Subtype.ext he))
  · intro b hb
    let v := T.equivFin ⟨b,hb⟩
    refine ⟨v.val,mem_range.mpr v.isLt,?_⟩
    rw [residue,dite_eq_left v.isLt]
    exact congrArg Subtype.val (T.equivFin.symm_apply_apply ⟨b,hb⟩)

theorem slot_constant {c e r₀ E₁ d d₀ : ℕ} (hd : Nat.ModEq (c*e) d d₀) (i j : ℕ) (ℓ : ℤ) :
    lines c (r₀*(E₁*d)) i j ℓ = lines c (r₀*(E₁*d₀)) i j ℓ :=
  lines_congr (((hd.of_dvd (dvd_mul_right c e)).mul_left E₁).mul_left r₀) i j ℓ

def atom (dual : Bool) (V : Member → ℕ) (o y : Outer.Label) [NeZero o.1]
    (t t' : Entry) (δ E₁ E₂ e m : ℕ) (N C : ℝ) (φ : ℝ → ℝ) (α i j : ℕ) (ℓ h h' : ℤ) :=
  let B := detPair dual V t t' h h'
  let L := joined dual V y t t'
  let M := L/δ/E₂
  let d := δ/E₁
  let A := localRoot (owner₁ t t') (owner₂ t t') α i j
  let ρ := localShift (owner₂ t t') (y.1/δ*E₁) ℓ
  let b := residue (lines o.1 y.1 i j ℓ) m
  face o.1 L y.1 b i j ℓ B * lineSum o.1 b M d (E₁*E₂) A ρ B e.primeFactors N C φ

theorem atom_sum (dual : Bool) (V : Member → ℕ) (o y : Outer.Label) [NeZero o.1]
    (t t' : Entry) (δ E₁ E₂ : ℕ) (N C : ℝ) (φ : ℝ → ℝ) (α i j : ℕ) (ℓ h h' : ℤ)
    (v : ℂ) :
    (if (detPair dual V t t' h h').natAbs.gcd (joined dual V y t t') = E₁*E₂ then
      v * opened (o:=o) dual V y t t' δ E₁ E₂ N C φ α i j ℓ h h' else 0) =
      ∑ m ∈ range (lines o.1 y.1 i j ℓ).card, ∑ e ∈ (E₁*E₂).divisors,
        (ArithmeticFunction.moebius e:ℂ) *
        if (detPair dual V t t' h h').natAbs.gcd (joined dual V y t t') = E₁*E₂ then
          v * atom dual V o y t t' δ E₁ E₂ e m N C φ α i j ℓ h h' else 0 := by
  split
  next =>
    rw [opened]
    rw [numbered,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [atom]
    ring
  next => simp only [mul_zero,sum_const_zero]

abbrev Source := Σ _ : Outer.Label, Σ _ : Entry, Σ _ : Entry, Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ

def sources (S : Finset Member) {G : ℕ} (χ : Palette G) (dual : Bool)
    (V : Member → ℕ) (o : Outer.Label) (pick : ℕ → ℕ) (i j : ℕ) (ℓ : ℤ) : Finset Source :=
  (rows S χ dual V o).sigma fun y =>
    (cells S χ dual V o y).sigma fun t =>
      (cells S χ dual V o y).sigma fun t' =>
        (pick y.1).divisors.sigma fun E₁ =>
          (joined dual V y t t'/pick y.1).divisors.sigma fun E₂ =>
            range (lines o.1 y.1 i j ℓ).card ×ˢ (E₁*E₂).divisors

def rawPoint {G : ℕ} (χ : Palette G) (dual : Bool) (V : Member → ℕ)
    (o : Outer.Label) [NeZero o.1] (pick : ℕ → ℕ) (z : Member → ℂ) (A M N C : ℝ)
    (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (α i j : ℕ) (ℓ : ℤ) (s : Source) :=
  let ⟨y,t,t',E₁,E₂,m,e⟩ := s
  (ArithmeticFunction.moebius e:ℂ) * ∑ h ∈ frequencies A o, ∑ h' ∈ frequencies A o,
    if (detPair dual V t t' h h').natAbs.gcd (joined dual V y t t') = E₁*E₂ then
      pairCoef χ z t t' M ψ h h' * atom dual V o y t t' (pick y.1) E₁ E₂ e m N C φ α i j ℓ h h'
    else 0

set_option maxHeartbeats 2000000 in
theorem indexed {S : Finset Member} {V : Member → ℕ} {G : ℕ} {o : Outer.Label} [NeZero o.1]
    {α i j : ℕ} (held : Held V S G) (hα : α.Coprime G) (hi : i.Coprime G) (hj : j.Coprime G)
    (pick : ℕ → ℕ) (hp : ∀ m ∈ S, pick m.2 ∣ m.2)
    (χ : Palette G) (dual : Bool) (z : Member → ℂ) (A M N C : ℝ)
    (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (ℓ : ℤ) :
    (rightEnergy S χ dual V o z A M N C ψ φ α i j ℓ:ℂ) =
      ∑ s ∈ sources S χ dual V o pick i j ℓ, rawPoint χ dual V o pick z A M N C ψ φ α i j ℓ s := by
  rw [right_peeled held hα hi hj pick hp,peeledEnergy,sources]
  simp only [sum_sigma,sum_product,rawPoint]
  refine sum_congr rfl fun y _ => sum_congr rfl fun t _ => sum_congr rfl fun t' _ =>
    sum_congr rfl fun E₁ _ => sum_congr rfl fun E₂ _ => ?_
  simp only [mul_sum]
  rw [frequency_swap]
  exact sum_congr rfl fun h _ => sum_congr rfl fun h' _ =>
    atom_sum dual V o y t t' (pick y.1) E₁ E₂ N C φ α i j ℓ h h' _

#print axioms numbered
#print axioms slot_constant
#print axioms atom_sum
#print axioms indexed
end PrimeGap37.PreS
end
