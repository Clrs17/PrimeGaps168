import Target168PreUXBoxes

/-! Natural keys for the separated, first-crossing, bilinear boxes.
The order (terminal-prime bin, marked-product bin, residue-factor bin)
is fixed before either centre. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open Helmert ExtY
open Helmert.Box (Owner)
open SwitchStopping
variable {R x m n b : ℕ} {i : Owner} {Z B : ℝ} {A : ℕ → ℝ}

abbrev Key := Σ _ : ℕ, ℕ × ℕ
def encode (u : Key) := Nat.pair u.1 (Nat.pair u.2.1 u.2.2)
def decode (b : ℕ) : Key := ⟨(Nat.unpair b).1,Nat.unpair (Nat.unpair b).2⟩
theorem dec_enc (u : Key) : decode (encode u) = u := by simp [decode,encode]

def panel (i : Owner) (x R : ℕ) (A : ℕ → ℝ) (Z B : ℝ) : Finset Key :=
  (cells Z R).sigma fun p => boxes i R x (frozenHead A Z B R p)
def keys (i : Owner) (x R : ℕ) (A : ℕ → ℝ) (Z B : ℝ) : Finset ℕ :=
  (panel i x R A Z B).image encode
def value (x R : ℕ) (A : ℕ → ℝ) (Z B : ℝ) (b : ℕ) : ℕ → ℝ :=
  box R x (frozenHead A Z B R (decode b).1) (frozenAfter Z R (decode b).1) (decode b).2

theorem decoded (h : b ∈ keys i x R A Z B) :
    (decode b).1 ∈ cells Z R ∧
      (decode b).2 ∈ boxes i R x (frozenHead A Z B R (decode b).1) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  rw [dec_enc]
  exact mem_sigma.mp hu

theorem key_count (i : Owner) (A : ℕ → ℝ) (B : ℝ) (R : ℕ) (hz : Z ≤ x) :
    (keys i x R A Z B).card ≤ (cap R x)^3 := by
  have hc : (cells Z R).card ≤ cap R x := by
    rw [←card_range (cap R x)]
    apply card_le_card
    intro b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    obtain ⟨h1,h2⟩ := mem_smallPrimes.mp hp
    have hp' : p ≤ x := by exact_mod_cast h2.le.trans hz
    exact mem_cap R (mem_Icc.mpr ⟨h1.pos,by omega⟩)
  apply le_trans card_image_le
  rw [panel,card_sigma]
  refine (sum_le_sum (fun p _ => box_count i R x (frozenHead A Z B R p))).trans ?_
  rw [sum_const,smul_eq_mul,show cap R x ^ 3 = cap R x * cap R x ^ 2 by ring]
  exact Nat.mul_le_mul_right _ hc

theorem key_sum (i : Owner) (x R : ℕ) (A : ℕ → ℝ) (Z B : ℝ) (m : ℕ) :
    (∑ b ∈ keys i x R A Z B, value x R A Z B b m) =
      ∑ p ∈ cells Z R, ∑ u ∈ boxes i R x (frozenHead A Z B R p),
        box R x (frozenHead A Z B R p) (frozenAfter Z R p) u m := by
  have hinj : Function.Injective encode := Function.LeftInverse.injective dec_enc
  rw [keys,sum_image hinj.injOn,panel,sum_sigma]
  simp only [value,dec_enc]

theorem key_inside (A : ℕ → ℝ) (Z B : ℝ) (R : ℕ) (hx : 168 ≤ x)
    (hm : m ∈ interval i x) :
    (∑ b ∈ keys i x R A Z B, value x R A Z B b m) +
        conv (freeCoeff A Z B) (fun _ => 1) m = frozen A Z B R m := by
  rw [key_sum,frozen]
  apply congrArg (· + conv (freeCoeff A Z B) (fun _ => 1) m)
  exact sum_congr rfl fun _ _ => box_sum_inside _ _ R hx hm

#print axioms decoded
#print axioms key_count
#print axioms key_sum
#print axioms key_inside
end PrimeGap37.PreUX
