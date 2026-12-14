import Target168PreHitOrient
import Target168PreHitMerge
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

theorem gate_mem {n : ℕ} (h : gateAxis V f n ≠ 0) : n ∈ V := by
  by_contra hh
  exact h (by rw [gateAxis,ite_eq_right hh])

theorem column_paid (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : ExtY.Legal T j k) (i : Owner) (hr : (actualRow T).1 ≤ 534000)
    (b κ : ℕ) (K : ℝ) (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, PreX.ProgressionMoment x 12 b K →
    ∀ A, 44 ≤ A → ∀ s ∈ activeTriples T i x A,
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    (∑ q ∈ PreX.moduli i j k x, PreX.weight q * |discrepancy (ExtY.interval i x)
      (hitColumn T i x A s) q a|) ≤ C*x/(Real.log x)^(39+κ) := by
  let e := PreX.degree 12 b (39+(κ+1))+1+PreX.degree 9 b (39+κ)
  have he : PreX.degree 12 b (39+(κ+1))+1 ≤ e := Nat.le_add_right .. 
  have he' : PreX.degree 9 b (39+κ) ≤ e := Nat.le_add_left ..
  obtain ⟨C,hC,hp⟩ := frozen_paid hDK hl i hr b e (κ+1) K hk he
  refine ⟨1+3*C,by positivity,?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hp,loss_paid hl i b (39+κ) K hk,triCoeff_bound hl i,
    eventually_ge_atTop 168,hlog.eventually (eventually_ge_atTop 12),
    hlog.eventually (eventually_ge_atTop (triCap T)),
    PreX.power_log (by norm_num : (0:ℝ) < 0.05) 8 (by norm_num) 0]
    with x hp hw hc hx hL ht h8
  intro hP A hA s hs ω a hω
  rw [Real.rpow_zero,pow_zero,mul_one,mul_one] at h8
  let R := resolution e x
  have hR : 12 ≤ R := (resolution_size e hL).1
  have h₀ := hw (hP.weaken (by decide)) A R hA (by omega)
    ((pow_le_pow_right₀ (by linarith : 1 ≤ Real.log x)
      (Nat.add_le_add_right he' 2)).trans (resolution_ge e x)) s hs ω a hω
  let G := fun (c : Fin 3) => gateAxis (strongSlab A x (s.2 c))
  let B := fun (c : Fin 3) => G c (roughArm T x)
  let U := G 0 (freeArm T x A s 1 2)
  let V := G 1 (freeArm T x A s 0 2)
  have hB (c : Fin 3) : FullArm T x (B c) := Or.inl ⟨A,s.2 c,rfl⟩
  have hU : FullArm T x U := Or.inr ⟨A,s.2 0,tagJoint A x s 1 2,rfl,
    active_free (j:=0) (k:=1) (l:=2) hl hx h8 hA hs (by decide) (by decide) (by decide)⟩
  have hV : FullArm T x V := Or.inr ⟨A,s.2 1,tagJoint A x s 0 2,rfl,
    active_free (j:=1) (k:=0) (l:=2) hl hx h8 hA hs (by decide) (by decide) (by decide)⟩
  have hh := hp hP A hA s hs
  refine hit_payment hx hL ((hc A s).trans ht) a κ C h₀ ?_ ?_ ?_
  · rw [first,onKey,(conv_order _ _ _ _).1]
    exact hh 0 1 2 (B 1) (B 2) (fun _ => gate_mem) (fun _ => gate_mem) (hB 1) (hB 2) ω a hω
  · rw [second,onKey,(conv_order _ _ _ _).2.1]
    exact hh 1 0 2 U (B 2) (fun _ => gate_mem) (fun _ => gate_mem) hU (hB 2) ω a hω
  rw [third,onKey,(conv_order _ _ _ _).2.2]
  exact hh 2 0 1 U V (fun _ => gate_mem) (fun _ => gate_mem) hU hV ω a hω

#print axioms gate_mem
#print axioms column_paid
end PrimeGap37.PreHit
end
