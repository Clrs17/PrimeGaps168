import Target168PreCut
import Target168PreDiff
import Target168PreShort

/-! SY 3.32 and target168_rough_initial §§1–3. The signed expression of the
original two centres on the three independent axes is the true class minus
the unit term, with an explicit tail. Here L=tQ/N and q is the actual level. -/
open Finset
open scoped Classical FourierTransform SchwartzMap
noncomputable section
namespace PrimeGap37.PrePoisson
open RoughInitial
set_option maxHeartbeats 1500000

structure FreeAxis where
  F : 𝓢(ℝ,ℂ)
  hc : HasCompactSupport F
  N : ℝ
  hn : 0 < N
  I : Finset ℕ
  hs : supported F N I

namespace FreeAxis
def ft (a : FreeAxis) : ℝ → ℂ := (𝓕 a.F : 𝓢(ℝ,ℂ))
def len (a : FreeAxis) (q : ℕ+) (t : ℝ) := t*scale q/a.N
def sup (a : FreeAxis) : ℝ := ∑ n ∈ a.I, ‖a.F ((n:ℝ)/a.N)‖
theorem major (a : FreeAxis) (q : ℕ+) (u : Root q.val) :
    ‖lattice a.F a.N u‖ ≤ a.sup := by
  rw [← axis_lattice a.F a.N a.I a.hs]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _
end FreeAxis

def fullClass (q : ℕ+) (A : Root q.val) (x y z : FreeAxis) (t : ℝ) : ℂ :=
  truePiece A x.ft y.ft z.ft x.N y.N z.N (x.len q t) (y.len q t) (z.len q t)
def unitPart (q : ℕ+) (x y z : FreeAxis) (t : ℝ) : ℂ :=
  meanPiece q.val x.ft y.ft z.ft x.N y.N z.N (x.len q t) (y.len q t) (z.len q t)
    (x.N*y.N*z.N)

theorem poisson_three (q : ℕ+) (a m : ℕ) (ha : a.Coprime q.val) (hm : m.Coprime q.val)
    (x y z : FreeAxis) {t E L : ℝ} (ht : 0 < t) (hE : 0 ≤ E)
    (hcap : ∀ b ∈ ({x,y,z} : Finset FreeAxis),
      b.sup + E ≤ L ∧ ∃ J, tailCost b.F J q.val b.N (t/2) ≤ E) :
    ‖integerSum q.val a m x.F y.F z.F x.N y.N z.N x.I y.I z.I -
      (fullClass q (ZMod.unitOfCoprime a ha / ZMod.unitOfCoprime m hm) x y z t -
       unitPart q x y z t)‖ ≤ 6*(q.val.totient:ℝ)^2 * L^2 * E := by
  let B := ({x,y,z} : Finset FreeAxis)
  have h (b : FreeAxis) (hb : b ∈ B) (u : Root q.val) :
      ‖lattice b.F b.N u - low b.ft b.N (b.len q t) u‖ ≤ E := by
    obtain ⟨J,hJ⟩ := (hcap b hb).2
    exact (dyadic_cut b.F b.hc J q b.hn ht u).trans hJ
  have h0 (b : FreeAxis) (hb : b ∈ B) (u : Root q.val) :
      ‖lattice b.F b.N u‖ ≤ L :=
    (b.major q u).trans ((le_add_of_nonneg_right hE).trans (hcap b hb).1)
  have h1 (b : FreeAxis) (hb : b ∈ B) (u : Root q.val) :
      ‖low b.ft b.N (b.len q t) u‖ ≤ L := by
    have he := norm_sub_le (lattice b.F b.N u) (lattice b.F b.N u-low b.ft b.N (b.len q t) u)
    rw [sub_sub_cancel] at he
    exact he.trans ((add_le_add (b.major q u) (h b hb u)).trans (hcap b hb).1)
  have hx : x ∈ B := by simp [B]
  have hy : y ∈ B := by simp [B]
  have hz : z ∈ B := by simp [B]
  unfold fullClass unitPart
  rw [integer_lattice a m ha hm _ _ _ _ _ _ _ _ _ x.hs y.hs z.hs, ← truncated_identity]
  exact dev_error _ _ _ _ _ _ _ (h0 x hx) (h0 y hy) (h1 y hy) (h1 z hz)
    (h x hx) (h y hy) (h z hz)

#print axioms FreeAxis.major
#print axioms poisson_three
end PrimeGap37.PrePoisson
end
