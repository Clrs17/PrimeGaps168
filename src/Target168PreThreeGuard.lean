import Target168PreThreeCases
import Target168PreThreeFine
import Target168PreUXTriTensor
/-! Domination by the actual short exponent. The high single rows
use the strict original minimum, with no choice of sorted labels. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PreUX PreU RoughSchedule
open RoughInner (wt)
open GateAuditCenter (Test)
open Helmert.Box (Owner)
set_option maxHeartbeats 2100000
variable {X j k R A n : ℕ} {T : Test} {i : Owner} {z : TripleTag} {s : TriKey}
variable {y : ShortTag} {b : Coords}

theorem early_budget (hk : k ≤ 5) :
    (3*height (.single k)-1)/2+0.000008 ≤ read (actualRow (.single k)).2.2.1 := by
  rw [height_row]
  have ht : ∀ m ∈ range 6, 3*(grid[m]!).2.1 + 16 ≤ 1000000 + 2*(grid[m]!).2.2.1 := by decide
  have hr : 3*(actualRow (.single k)).2.1 + 16 ≤
      1000000 + 2*(actualRow (.single k)).2.2.1 := ht k (mem_range.mpr (by omega))
  have h : 3*((actualRow (.single k)).2.1:ℝ)+16 ≤
      1000000+2*((actualRow (.single k)).2.2.1:ℝ) := by exact_mod_cast hr
  unfold RoughSchedule.read
  linarith

theorem height_cap (hl : ExtY.Legal T j k) (hr : (actualRow T).1 ≤ 534000) :
    height T ≤ 0.43662 := by
  have ht : ∀ r ∈ grid, r.1 ≤ 534000 → r.2.1 ≤ 436620 := by decide
  have hh : ((actualRow T).2.1:ℝ) ≤ 436620 := by exact_mod_cast ht _ (actualRow_spec hl).1 hr
  rw [height_row]
  unfold RoughSchedule.read
  linarith

theorem guard_read (hg : colourGuard T X z) :
    (3*height T-1)/2+0.000008 ≤ read (actualRow T).2.2.1 ∨
      min (wt X (z.2 0)) (min (wt X (z.2 1)) (wt X (z.2 2))) <
        1-2*height T + read (actualRow T).2.2.1 := by
  cases T with
  | inner | last =>
    left
    rw [height_row]
    norm_num [actualRow,RoughSchedule.read]
  | single t =>
    cases t with
    | zero => exact .inl (early_budget (by decide))
    | succ t =>
      have h := hg.2
      unfold qColour at h
      split at h
      next hh =>
        rcases hh.2.2.2.2.2.2 with he|he
        · exact .inl (early_budget he)
        exact .inr he
      exact (h rfl).elim

def longPairs (T : Test) (X R : ℕ) (b : Coords) :=
  let Z := (X:ℝ)^(1-height T-2*epsilon)
  Z < center R b.1*center R b.2.1 ∧ Z < center R b.1*center R b.2.2 ∧
    Z < center R b.2.1*center R b.2.2

theorem kept_short (hl : ExtY.Legal T j k) (hx : 168 ≤ X) (hA : 44 ≤ A)
    (hR : 1 ≤ R) (hs : s ∈ activeTriples T i X A)
    (h4 : (4:ℝ) ≤ (X:ℝ)^epsilon) (hp : longPairs T X R b)
    (hy : y ∈ kept T i X A R s b) :
    wt X (shortN y) ≤ read (actualRow T).2.2.1+ExtT.micro := by
  obtain ⟨hpool,t,ht,m,hm,hz⟩ := mem_filter.mp hy
  obtain ⟨hP,hU,hprod,_,hhi,hg,_⟩ := active_geometry hl hx hA hs hm hz
  obtain ⟨hd,he,hf⟩ := kept_parts hpool hz
  obtain ⟨hu,hv,hw⟩ := grid_data ht
  have hx' : 1 < X := by omega
  have huv := centre_pair (a:=height T) hx' hR h4 hu hv hp.1
  have huw := centre_pair (a:=height T) hx' hR h4 hu hw hp.2.1
  have hvw := centre_pair (a:=height T) hx' hR h4 hv hw hp.2.2
  have hd' := short_pos (mem_filter.mp hd).1
  have he' := short_pos (mem_filter.mp he).1
  have hf' := short_pos (mem_filter.mp hf).1
  have heq₁ : (rejoin y t).2 0/y.2.1 = t.1 := Nat.mul_div_cancel_left _ hd'
  have heq₂ : (rejoin y t).2 1/y.2.2.1 = t.2.1 := Nat.mul_div_cancel_left _ he'
  have heq₃ : (rejoin y t).2 2/y.2.2.2 = t.2.2 := Nat.mul_div_cancel_left _ hf'
  have hh := short_actual hx' (by omega : 4 ≤ A) hP (hU 0) (hU 1) (hU 2) hd he hf h4
    (hprod.le.trans hhi) (by rw [heq₁,heq₂]; exact huv)
    (by rw [heq₁,heq₃]; exact huw) (by rw [heq₂,heq₃]; exact hvw) (guard_read hg)
  exact hh.le.trans (add_le_add le_rfl (by norm_num [ExtT.micro]))

#print axioms early_budget
#print axioms height_cap
#print axioms guard_read
#print axioms kept_short
end PrimeGap37.PreThree
end
