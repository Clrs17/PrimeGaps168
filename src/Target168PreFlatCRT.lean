import Target168PeriodFrontFingerprint
import Target168PreRowsX
import Target168PreSectors
/-! Rows §3. The complete j-line CRT is the zero transform of
the existing PeriodFront fingerprint. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

open PeriodFront.Window
theorem raw_line {γ : ℕ} (hs : Squarefree γ) (F : PrimeData) :
    (∑ k ∈ range γ, ∏ p ∈ γ.primeFactors, F p k) =
      ∏ p ∈ γ.primeFactors, prime_transform p F 0 := by
  let _ : NeZero γ := ⟨hs.ne_zero⟩
  have h := transform_crt F hs 0
  simp only [transform,mask,mul_zero,AddChar.map_zero_eq_one,mul_one,scaled,reduced,
    ZMod.val_zero,Nat.cast_zero] at h
  rw [← h]
  symm
  apply sum_bij' (fun (k : ZMod γ) _ => k.val) (fun (k : ℕ) _ => (k : ZMod γ))
  · exact fun k _ => mem_range.mpr (ZMod.val_lt k)
  · exact fun _ _ => mem_univ _
  · exact fun k _ => ZMod.natCast_zmod_val k
  · exact fun k h => by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp h)]
  · exact fun _ _ => rfl

theorem loc_sum (F : PrimeData) (p : ℕ) [h : Fact p.Prime] :
    prime_transform p F 0 = ∑ k : ZMod p, F p k := by
  simp [prime_transform,h.out,AddChar.map_zero_eq_one]
#print axioms raw_line
#print axioms loc_sum

end PrimeGap37.PreFlat
end
