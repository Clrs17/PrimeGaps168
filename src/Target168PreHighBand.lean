import Target168PreHighCells
/-! A half-octave never straddles an initial dyadic cut. Thus the
initial signed boxes have the very same integer endpoints on the cell. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PrePoisson
variable {X : ℕ} {H u s l m : ℝ} {Q : Finset ℕ+}

theorem half_range (q : ℕ+) :
    2*band q ≤ halfBin q.val ∧ halfBin q.val < 2*(band q+1) := by
  have hl := Nat.pow_log_le_self 2 q.property.ne'
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q.val
  have h : 2^(2*band q) ≤ q.val^2 := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hl _
  have h' : q.val^2 < 2^(2*(band q+1)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left hu (by decide)
  refine ⟨?_,?_⟩
  · exact (Nat.log_pow (by decide : 1 < 2) _).symm.le.trans (Nat.log_mono_right h)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 (pow_pos q.property 2).ne').trans_lt h')

theorem band_const {q r : ℕ+} (h : halfBin q.val = halfBin r.val) : scale q = scale r := by
  have hq := half_range q
  have hr := half_range r
  rw [scale,scale,show band q = band r by omega]

theorem Family.same_scale (G : Family X H u s l m Q)
    {x y z : FreeAxis} {t : Triple} {w : ℕ × ℕ} {p p' : Q × Fourier}
    (hp : p ∈ G.slice x y z t w) (hp' : p' ∈ G.slice x y z t w) :
    ∀ h : Fourier, supportedAt X p.1.val x y z h ↔ supportedAt X p'.1.val x y z h := by
  have he := ((mem_filter.mp hp).2).trans (mem_filter.mp hp').2.symm
  have hq : halfBin p.1.val.val = halfBin p'.1.val.val := by
    rw [← G.orig,← G.orig]
    exact (Prod.mk.inj he).1
  intro h
  simp only [supportedAt,FreeAxis.len,band_const hq]

#print axioms half_range
#print axioms band_const
#print axioms Family.same_scale

end PrimeGap37.PreDiv
end

