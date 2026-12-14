import Target168PreRowsGeometric
/-! Partition with fixed sign, dyadic side and distance. The high
and low shells are selected once for every physical nonzero integer. -/
noncomputable section
open Finset
namespace PrimeGap37.PreMoving

abbrev Slot := ℕ × Bool × Bool
def shellWidth (K : ℝ) (v : Slot) :=
  if v.2.1 then K*(2:ℝ)^v.1 else K/(2:ℝ)^v.1

theorem width_pos {K : ℝ} (h : 0 < K) (v : Slot) : 0 < shellWidth K v := by
  unfold shellWidth
  split <;> positivity

theorem width_dyadic (K : ℝ) (v : Slot) : dyadic K (shellWidth K v) v.1 := by
  unfold shellWidth dyadic
  split <;> simp

def InSlot (K : ℝ) (c : ℤ) (v : Slot) :=
  shellWidth K v ≤ (c.natAbs:ℝ) ∧ (c.natAbs:ℝ) < 2*shellWidth K v ∧
  decide (0<c) = v.2.2

theorem slot_exists {K : ℝ} (h : 0 < K) {c : ℤ} (hc : c ≠ 0) :
    ∃ v : Slot, InSlot K c v := by
  have hp : (0:ℝ)<c.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hc)
  obtain ⟨n,hn⟩ := exists_mem_Ico_zpow (div_pos hp h) (by norm_num : (1:ℝ)<2)
  have h₁ := (le_div_iff₀ h).mp hn.1
  have h₂ := (div_lt_iff₀ h).mp hn.2
  rw [zpow_add₀ (by norm_num),zpow_one] at h₂
  have hh : ∃ v : Slot, shellWidth K v = (2:ℝ)^n*K ∧ decide (0<c) = v.2.2 := by
    cases n with
    | ofNat n => exact ⟨(n,true,decide (0<c)),by simp [shellWidth,mul_comm],rfl⟩
    | negSucc n => exact ⟨(n+1,false,decide (0<c)),by
        simp [shellWidth,zpow_negSucc,div_eq_mul_inv,mul_comm],rfl⟩
  obtain ⟨v,hv,hs⟩ := hh
  exact ⟨v,by rw [InSlot,hv]; exact ⟨h₁,by linarith,hs⟩⟩

end PrimeGap37.PreMoving
end
