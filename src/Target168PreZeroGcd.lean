import Target168PreCenterPower
/-! Partition both physical r indices by g=gcd and (u,v) at fixed
s block. Retain the original allowed r set for each s. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter
set_option maxHeartbeats 1800000

def common (l : Pair) := Nat.gcd l.1 l.2
def reduce (l : Pair) : Pair := (l.1/common l,l.2/common l)
def expand (g : ℕ) (l : Pair) : Pair := (g*l.1,g*l.2)

theorem recover (l : Pair) : expand (common l) (reduce l) = l := by
  exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _))
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _))

def original (S : Finset ℕ) (R : ℕ → Finset ℕ) := S.biUnion (fun s => R s ×ˢ R s)
def commonSet (S : Finset ℕ) (R : ℕ → Finset ℕ) := (original S R).image common
def legSet (S : Finset ℕ) (R : ℕ → Finset ℕ) (g : ℕ) :=
  ((original S R).filter (fun l => common l = g)).image reduce
def sSet (S : Finset ℕ) (R : ℕ → Finset ℕ) (g : ℕ) (l : Pair) :=
  S.filter fun s => expand g l ∈ R s ×ˢ R s

theorem partition_g (S : Finset ℕ) (R : ℕ → Finset ℕ) (F : Pair → ℕ → ℂ) :
    (∑ s ∈ S, ∑ r ∈ R s ×ˢ R s, F r s) =
      ∑ g : commonSet S R, ∑ l ∈ legSet S R g.val,
        ∑ s ∈ sSet S R g.val l, F (expand g.val l) s := by
  have h (s : ℕ) (hs : s ∈ S) : (∑ r ∈ R s ×ˢ R s, F r s) =
      ∑ r ∈ original S R, if r ∈ R s ×ˢ R s then F r s else 0 := by
    rw [← sum_filter]
    congr 1
    ext l
    exact ⟨fun t => mem_filter.mpr ⟨mem_biUnion.mpr ⟨s,hs,t⟩,t⟩,fun t => (mem_filter.mp t).2⟩
  rw [sum_congr rfl h,sum_comm,
    ← sum_fiberwise_of_maps_to (show ∀ l ∈ original S R, common l ∈ commonSet S R from
      fun _ hl => mem_image_of_mem _ hl),sum_coe_sort (commonSet S R) (fun g : ℕ => ∑ l ∈ legSet S R g,
      ∑ s ∈ sSet S R g l, F (expand g l) s)]
  refine sum_congr rfl fun g _ => ?_
  have hi : Set.InjOn reduce ((original S R).filter (fun l => common l = g) : Finset Pair) := by
    intro p hp q hq he
    have hh := recover p
    rw [(mem_filter.mp hp).2,he,← (mem_filter.mp hq).2,recover] at hh
    exact hh.symm
  rw [legSet,sum_image hi]
  refine sum_congr rfl fun l hl => ?_
  rw [sSet,sum_filter,← (mem_filter.mp hl).2,recover]
#print axioms recover
#print axioms partition_g

end PrimeGap37.PreCenter
end
