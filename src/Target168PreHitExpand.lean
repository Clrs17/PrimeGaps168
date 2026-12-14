import Target168PreHitBound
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

def terminal (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (c u v : Fin 3)
    (a₁ a₂ : ℕ → ℝ) :=
  conv (conv (seeds i x A s)
    (spread x R (strongSlab A x (s.2 c)) ((x:ℝ)^(1-2*height T))
      ((x:ℝ)^height T/tagJoint A x s u v))) (conv a₁ a₂)

theorem terminal_paid (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : ExtY.Legal T j k) (i : Owner) (b e κ : ℕ) (K : ℝ) (hk : 0 < K)
    (he : PreX.degree 12 b (39+κ) ≤ e) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, PreX.ProgressionMoment x 12 b K →
    ∀ A, 44 ≤ A → ∀ s ∈ activeTriples T i x A, ∀ (c u v : Fin 3) (a₁ a₂ : ℕ → ℝ),
    lo (slab A x (s.2 v)) ≤ lo (slab A x (s.2 u)) →
    (∀ n, a₁ n ≠ 0 → n ∈ strongSlab A x (s.2 u)) →
    FullArm T x a₁ → FullArm T x a₂ →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    (∑ q ∈ PreX.moduli i j k x, PreX.weight q * |discrepancy (ExtY.interval i x)
      (terminal T i x A (resolution e x) s c u v a₁ a₂) q a|) ≤ C*x/(Real.log x)^(39+κ) := by
  obtain ⟨C,hC,h⟩ := all_keys (ι:=Idx) hDK hl i e 3 ((e+4)*3) 12 b κ K hk
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 168,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12),
    PreX.power_log (by norm_num : (0:ℝ) < 0.000001) 4 (by norm_num) 0] with x hp hx hL h4
  change 12 ≤ Real.log x at hL
  intro hP A hA s hs c u v a₁ a₂ huv h₁ ha hb ω a hω
  rw [Real.rpow_zero,pow_zero,mul_one,mul_one] at h4
  have h1 : 1 ≤ Real.log x := by linarith
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hz := (Real.rpow_le_rpow_of_exponent_le hx1
    (show 1-2*height T ≤ 1 by linarith [(height_range hl).1])).trans_eq (Real.rpow_one _)
  let Z := (x:ℝ)^(1-2*height T)
  let B := (x:ℝ)^height T/tagJoint A x s u v
  let R := resolution e x
  let U := entries x R (strongSlab A x (s.2 c)) Z
  let f := fun t => conv (tail x R Z t) a₂
  let g := fun t => conv (seeds i x A s) (pick x R Z B t)
  rw [terminal,batch_eq]
  refine hp hP R (resolution_size e hL).1 le_rfl
    ((pow_le_pow_right₀ h1 (Nat.add_le_add_right he 2)).trans (resolution_ge e x))
    U f g (fun _ => a₁) (entries_count e hL hz) ?_ ?_ ?_ ω a hω
  · intro t ht
    have hn := sides_bound (B:=B) h1 ht (seed_bound i x A s) hb.bound
    exact ⟨hn.1,hn.2,ha⟩
  · intro t _ n m _ hn _
    exact head_range (R:=R) (p:=t.1) (c:=t.2.1) hx h4 hA hs huv h₁ hn
  intro n hn
  have hn' : 0 < n := (mem_Icc.mp hn).1
  refine (bundle_cost (R:=R) (V:=strongSlab A x (s.2 c)) (x:=x) (Z:=Z) (B:=B)
    hn' (seed_bound i x A s) ha.bound hb.bound).trans ?_
  change _ ≤ tau n^12 * Real.log x^12
  exact (pow_le_pow_right₀ (show 1 ≤ tau n from PreX.tau_one hn') (by decide : 8 ≤ 12)).trans
    (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) _) (one_le_pow₀ h1))

#print axioms terminal_paid
end PrimeGap37.PreHit
end
