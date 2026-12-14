import Target168PreHitDifference
import Target168PreRowsHitWall
import Target168PreThreeGuard
import Target168PreSAnchorPrice
/-! First crossing on the original tricolour key, last_solution §§1,5.
Only the crossed axis is expanded to a full pair of terminal slabs. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree SwitchStopping PreU
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 2000000
variable {x m A R j k : ℕ} {i : Owner} {T : Test} {s : TriKey}
variable {S a₁ a₂ f g : ℕ → ℝ} {V : Finset ℕ} {a l J : ℝ}

open PreRough

def edgeDiff (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (c u v : Fin 3)
    (a₁ a₂ : ℕ → ℝ) :=
  wall x R (seeds i x A s) a₁ a₂ (strongSlab A x (s.2 c)) (height T) (1-2*height T)
    (tagJoint A x s u v)

theorem edge_paid (hl : ExtY.Legal T j k) (i : Owner) (hr : (actualRow T).1 ≤ 534000)
    (b e κ : ℕ) (K : ℝ) (hk : 0 < K) (he : PreX.degree 12 b (39+κ)+1 ≤ e) :
    ∀ᶠ x : ℕ in atTop, PreX.ProgressionMoment x 12 b K →
    ∀ A, 44 ≤ A → ∀ s ∈ activeTriples T i x A, ∀ (c u v : Fin 3) (a₁ a₂ : ℕ → ℝ),
    FullArm T x a₁ → FullArm T x a₂ →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    (∑ q ∈ PreX.moduli i j k x, PreX.weight q * absoluteError (ExtY.interval i x)
      (edgeDiff T i x A (resolution e x) s c u v a₁ a₂) q a) ≤ x/(Real.log x)^(39+κ) := by
  let D := PreX.degree 12 b (39+κ)+1+1
  filter_upwards [PreX.fine_paid T i j k hl 12 b (39+κ) 1 K 44 hk (by norm_num),
    near_edge hl (height_cap hl hr) i D, eventually_ge_atTop 168,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12)] with x hp hw hx hL
  change 12 ≤ Real.log x at hL
  intro hP A hA s hs c u v a₁ a₂ ha hb ω a hω
  let R := resolution e x
  have hR : 12 ≤ R := (resolution_size e hL).1
  have h1 : 1 ≤ Real.log x := by linarith
  have hi : (triEnds x A s).card ≤ 6 := triEnds_count x A s
  have hI : ((triEnds x A s).card:ℝ) ≤ Real.log x ^ 1 := by
    rw [pow_one]
    exact (Nat.cast_le.mpr hi).trans (by push_cast; linarith)
  have hwin : ExtY.interval i x ⊆ Icc 1 (2*x) := by
    intro n hn
    have hn' := window_bounds hn hx
    exact mem_Icc.mpr ⟨by omega,hn'.2⟩
  refine hp hP R
    ((pow_le_pow_right₀ h1 (Nat.add_le_add_right he 2)).trans (resolution_ge e x))
    _ _ _ hI (hwin.trans (Icc_subset_Icc_right (by omega))) ?_ ?_ ω a hω
  · intro n hn
    exact wall_bound (mem_Icc.mp (hwin hn)).1 (by linarith) (seed_bound i x A s)
      ha.bound hb.bound R _ _ _ _
  intro n hn hd
  obtain ⟨d,hd,hc⟩ := wall_dvd (hwin hn) (by omega : 4 ≤ R)
    (S:=seeds i x A s) (a₁:=a₁) (a₂:=a₂) (V:=strongSlab A x (s.2 c))
    (a:=height T) (l:=1-2*height T) (J:=tagJoint A x s u v) hd
  obtain ⟨Y,hY,hb⟩ := hw A R hA s hs c d hc
  exact ⟨Y,hY,d,hd,hb⟩

#print axioms edge_paid
end PrimeGap37.PreHit
end
