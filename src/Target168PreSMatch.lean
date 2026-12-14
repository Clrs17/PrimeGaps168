import Target168PreSCode

/-! Bilinear §§4–6. Every encoded point carries the exact real data
needed by Group, with no assumption about chosen classes. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

abbrev Code.L (q : Code) := q.1
abbrev Code.w (q : Code) := q.2.1
abbrev Code.key (q : Code) := q.2.2.1
abbrev Code.r (q : Code) := q.2.2.2.1
abbrev Code.b (q : Code) := q.2.2.2.2.1
abbrev Code.d (q : Code) := q.2.2.2.2.2
abbrev Code.e (q : Code) := q.key.2
abbrev Code.E₁ (q : Code) := q.key.1.1
abbrev Code.E₂ (q : Code) := q.key.1.2

variable {p : Scales drift} {S : Finset Member} {V D : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} {χ : Palette G} {dual : Bool}
    {pick : ℕ → ℕ} {q : Code}

structure Match (a : Assigned p S V G dual o) (χ : Palette G) (pick : ℕ → ℕ)
    (i j : ℕ) (ℓ : ℤ) (q : Code) (s : Source) where
  row : AtRow a χ q.r q.L.1.1 q.L.1.2 q.w.1 q.w.2 q.E₁ q.d
  raw : s = ⟨q.y,row.t,row.t',q.E₁,q.E₂,q.L.2,q.e⟩
  δ : pick q.y.1 = q.E₁*q.d
  h₁ : 0 < q.E₁
  h₂ : 0 < q.E₂
  hdiv : q.E₂ ∣ lzero q.r q.L.1.1 q.L.1.2 q.w.1 q.w.2
  he : q.e ∣ q.E₁*q.E₂
  slot : q.L.2 ∈ range (lines o.1 q.y.1 i j ℓ).card
  packet : q.L ∈ a.packet ℓ
  cls : q.b = q.d % (p.c*q.e)

set_option maxHeartbeats 1400000 in
theorem get_match (a : Assigned p S V G dual o) (c : Choice S D p.D pick)
    (hi : i.Coprime G) {s : Source} (hs : s ∈ sources S χ dual V o pick i j ℓ) :
    Nonempty (Match a χ pick i j ℓ (encode dual V o pick s) s) := by
  have hp := encode_packet a hi hs
  have hy := decode_y (fun m hm => (c.valid m hm).1) hs
  rcases s with ⟨y,t,t',E₁,E₂,m,e⟩
  obtain ⟨_,ht,hu,h₁,h₂,hm,he⟩ := mem_sources.mp hs
  obtain ⟨hd,_,_⟩ := c.facts ht
  have hδ := Nat.pos_of_dvd_of_pos hd (row_nonzero a.held ht).2.1
  have hh := (row_factor hδ hd dual V t t').2
  obtain ⟨u,hu₁,hu₂⟩ := c.actual a ht hu (Nat.mem_divisors.mp h₁).1
  refine ⟨⟨u,?_,?_,Nat.pos_of_mem_divisors h₁,Nat.pos_of_mem_divisors h₂,?_,
    (Nat.mem_divisors.mp he).1,?_,hp,?_⟩⟩
  · rw [hy,hu₁,hu₂]
    rfl
  · rw [hy]
    exact (Nat.mul_div_cancel' (Nat.mem_divisors.mp h₁).1).symm
  · rw [hh] at h₂
    exact (Nat.mem_divisors.mp h₂).1
  · rw [hy]
    exact hm
  · rw [a.c]
    rfl

def matched (a : Assigned p S V G dual o) (c : Choice S D p.D pick)
    (hi : i.Coprime G) (hq : q ∈ coded S χ dual V o pick i j ℓ) :
    Match a χ pick i j ℓ q (recover S χ dual V o pick i j ℓ q) :=
  Classical.choice (by
    have h := get_match a c hi (recover_ok hq).1
    rw [(recover_ok hq).2] at h
    exact h)

variable {a : Assigned p S V G dual o} {s : Source} (u : Match a χ pick i j ℓ q s)
include u

theorem Match.modulus : 0 < p.c*q.e :=
  Nat.mul_pos p.hc (Nat.pos_of_dvd_of_pos u.he (Nat.mul_pos u.h₁ u.h₂))

theorem Match.class_range : q.b ∈ range (p.c*q.e) := by
  rw [u.cls]
  exact mem_range.mpr (Nat.mod_lt _ u.modulus)

theorem Match.congr : Nat.ModEq (p.c*q.e) q.d q.b := by
  rw [u.cls]
  exact (Nat.mod_modEq _ _).symm

theorem Match.fixed :
    lines o.1 q.y.1 i j ℓ = lines o.1 (q.r*(q.E₁*q.b)) i j ℓ := by
  have h := u.congr
  rw [a.c] at h
  exact slot_constant h i j ℓ

#print axioms get_match
#print axioms Match.modulus
#print axioms Match.class_range
#print axioms Match.congr
#print axioms Match.fixed
end PrimeGap37.PreS
end
