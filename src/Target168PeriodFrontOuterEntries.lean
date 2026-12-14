import Target168PeriodFrontOuterLift

/-! target168_periodfront_outer.md §§12–13. The actual two copies of
the modulus family and the exact displacement change of order. -/
noncomputable section
open Finset
open scoped SchwartzMap
namespace PrimeGap37.PeriodFront.Outer
open Opening

abbrev Member := ℕ × ℕ
abbrev Entry := Member × Member
def entries (S : Finset Member) := (S ×ˢ S).filter (fun t => t.1.2=t.2.2)
def cross (t : Entry) := t.1.1.gcd t.2.1
def first (t : Entry) := t.1.1/cross t
def second (t : Entry) := t.2.1/cross t
def legWeight (z : Member → ℂ) (t : Entry) := z t.1 * star (z t.2)
def stripe (G : ℕ) (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ)
    (t : Entry) (n : ℕ) (ℓ : ℤ) :=
  shiftedBand G A M ψ a i j t.1.1 t.2.1 t.1.2 n ℓ

theorem mem_entries {S : Finset Member} {t : Entry} :
    t ∈ entries S ↔ t.1∈S ∧ t.2∈S ∧ t.1.2=t.2.2 := by
  rw [entries,mem_filter,mem_product,and_assoc]

theorem sum_entries (S : Finset Member) (f : ℕ → Member → Member → ℂ) :
    (∑ r ∈ S.image Prod.snd,
      ∑ p₁ ∈ S.filter (fun p => p.2 = r), ∑ p₂ ∈ S.filter (fun p => p.2 = r),
      f r p₁ p₂) =
    ∑ t ∈ entries S, f t.1.2 t.1 t.2 := by
  rw [entries,sum_filter,sum_product]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_eq_single_of_mem p.2 (mem_image_of_mem Prod.snd hp),ite_eq_left rfl]
  · exact sum_congr rfl fun q _ => by simp only [eq_comm (a:=q.2)]
  · intro r _ hr
    exact ite_eq_right (Ne.symm hr)

variable {S : Finset Member} {G : ℕ} {U R : ℝ} {β : ℕ →₀ ℂ}

def moved (G : ℕ) (β : ℕ →₀ ℂ) (z : Member → ℂ)
    (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) (t : Entry) (ℓ : ℤ) :=
  ∑ n ∈ β.support,
    if n%(cross t) ∈ lines (cross t) t.1.2 i j ℓ then
      pair β n t.1.2 ℓ * (legWeight z t * stripe G A M ψ a i j t n ℓ) else 0

theorem band_entries (hG : 0<G) (hg : ∀ p ∈ S, p.1*p.2∣G)
    (hR : 0<R) (hbox : ∀ p ∈ S, R≤(p.2:ℝ)) (hβ : ∀ n ∈ β.support, (n:ℝ)≤U)
    (z : Member → ℂ) (A M : ℝ) (ψ : 𝓢(ℝ,ℂ)) (a i j : ℕ) :
    packet S β z (band A M ψ a i j) =
      ∑ ℓ ∈ offsets (U/R), ∑ t ∈ entries S, moved G β z A M ψ a i j t ℓ := by
  unfold packet
  rw [sum_entries,sum_comm (s:=offsets (U/R))]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨h₁,h₂,he⟩ := mem_entries.mp ht
  have hu := hg _ h₁
  have hv : t.2.1*t.1.2∣G := by rw [he]; exact hg _ h₂
  have h := Nat.pos_of_dvd_of_pos hu hG
  have h' := Nat.pos_of_dvd_of_pos hv hG
  let : NeZero t.1.1 := ⟨(Nat.pos_of_mul_pos_right h).ne'⟩
  let : NeZero t.2.1 := ⟨(Nat.pos_of_mul_pos_right h').ne'⟩
  let : NeZero t.1.2 := ⟨(Nat.pos_of_mul_pos_left h).ne'⟩
  unfold moved
  rw [sum_comm (s:=offsets (U/R)),mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [shift_sum (hbox _ h₁) hR hβ hn,mul_sum]
  refine sum_congr rfl fun ℓ _ => ?_
  unfold cross legWeight stripe
  split
  · rw [rep_term hG hu hv,mul_left_comm]
  · rw [mul_zero]

#print axioms mem_entries
#print axioms sum_entries
#print axioms band_entries
end PrimeGap37.PeriodFront.Outer

