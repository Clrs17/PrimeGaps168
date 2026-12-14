import Target168PreMean
import Target168PreLive
import Target168PreMerge

/-! target168_rough_initial §2. The unit average from every band over the
actual image of live levels, with the seventh power and arbitrary precision.
Here M is the short coefficient scale, never the integer in the window. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.PrePoisson
open ExtH Helmert GateAuditFrozen RoughChoice
set_option maxHeartbeats 1400000

theorem band_count (x : ℕ) (hx : 2 ≤ x) :
    ((Nat.log 2 (x^2) + 1 : ℕ):ℝ) ≤ (3 / Real.log 2)*Real.log x := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hp : (0:ℝ) < x := by linarith
  have h : (2:ℝ) ^ (Nat.log 2 (x^2)) ≤ (x:ℝ)^2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero 2 (show x ≠ 0 by omega))
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  push_cast at hh ⊢
  linarith [Real.log_le_log (by norm_num) h2]

theorem short_price (D : ℝ) (k A : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      D * (Real.log x)^(k+1) * (x:ℝ)^((0.129486:ℝ)+(3*(1/100000000)/2+0.01)) ≤
        (x:ℝ)/(Real.log x)^A := by
  let ρ : ℝ := (0.129486:ℝ)+(3*(1/100000000)/2+0.01)
  have hr : 0 < 1-ρ := by norm_num [ρ]
  have h := ((isLittleO_log_rpow_rpow_atTop ((↑(k+1+A : ℕ)):ℝ) hr).const_mul_left
    D).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 1] with x h' hx
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hp := zero_lt_one.trans hx1
  have hl := Real.log_pos hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _),
    Real.rpow_natCast] at h'
  have h'' := (le_abs_self _).trans h'
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b := (D * (Real.log x)^(k+1+A)) * (x:ℝ)^ρ) ?_ ?_
  · rw [pow_add]
    dsimp only [ρ]
    exact le_of_eq (by ring)
  · refine (mul_le_mul_of_nonneg_right h'' (Real.rpow_pos_of_pos hp ρ).le).trans_eq ?_
    rw [← Real.rpow_add hp, sub_add_cancel,Real.rpow_one]

/-- Do not discard a support or duplicate a modulus. -/
def positives (s : Finset ℕ) : Finset ℕ+ :=
  s.attach.biUnion fun q => if h : 0 < q.val then {⟨q.val,h⟩} else ∅

theorem mem_positives (s : Finset ℕ) (q : ℕ+) : q ∈ positives s ↔ q.val ∈ s := by
  simp only [positives,mem_biUnion,mem_attach,true_and]
  constructor
  · rintro ⟨⟨n,hn⟩,h⟩
    split at h
    · obtain rfl := mem_singleton.mp h
      exact hn
    · simp at h
  · intro h
    refine ⟨⟨q.val,h⟩,?_⟩
    split
    · exact mem_singleton.mpr rfl
    · rename_i hbad
      exact (hbad q.property).elim

theorem short_mean (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (d e r A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ (M X Y Z Bw B : ℝ) (qs ms : Finset ℕ+)
      (f g h : Axis) (W : ℕ+ → ℕ+ → ℂ),
    0 < M → M ≤ (x:ℝ)^(0.129486:ℝ) → 0 < X → 0 < Y → 0 < Z →
    0 ≤ Bw → 0 ≤ B → B*Bw^3 ≤ (Real.log x)^r →
    qs ⊆ positives (PreX.moduli i j k x) →
    (∀ m ∈ ms, (m.val:ℝ) ≤ 2*M ∧ m.val ≤ x^2) →
    (∀ q ∈ qs, ∀ m ∈ ms, ∀ t, ‖f q m t‖ ≤ Bw ∧ ‖g q m t‖ ≤ Bw ∧ ‖h q m t‖ ≤ Bw) →
    (∀ q ∈ qs, ∀ m ∈ ms, m.val.Coprime q.val → ‖W q m‖ ≤ B * tau q ^ d * tau m ^ e) →
    (∑ q ∈ qs, tau q ^ 7 * ‖removed x (1/100000000) X Y Z f g h W ms q‖) ≤
      (x:ℝ)/(Real.log x)^A := by
  obtain ⟨C,hC,Hc⟩ := all_bands (by norm_num : (0:ℝ)<0.01) d e
  filter_upwards [PreFRO.live_facts_eventually,
    eventually_ge_atTop 2,short_price (3 / Real.log 2*C) r A] with x hf hx hp
  intro M X Y Z Bw B qs ms f g h W hM hM' hX hY hZ hBW hB hlog hq hm hw hW
  let ω : ExtY.Colour x (Mass.W H x) i := fun _ => ExtF.anyOther i
  obtain ⟨a,ha⟩ := ExtY.exists_projects (root x) ω
  have hg := (hf T i j k hl ω a ha).2
  have hqs : ∀ q ∈ qs, q.val ≤ x^2 ∧ Squarefree q.val := by
    intro q h'
    have b := hg q.val ((mem_positives _ q).mp (hq h'))
    exact ⟨b.le_sq,b.squarefree⟩
  have h1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlx := Real.log_pos h1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (Hc x _ M X Y Z Bw B qs ms f g h W (by omega) hM hX hY hZ hBW hB hqs hm hw hW).trans
  refine le_trans ?_ hp
  rw [mul_assoc C B, pow_succ (Real.log x) r]
  refine (mul_le_mul (band_count x hx)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hlog hC.le) hM' hM.le (by positivity))
        (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  conv_rhs => rhs; rw [Real.rpow_add (zero_lt_one.trans h1)]
  ring

#print axioms band_count
#print axioms short_price
#print axioms mem_positives
#print axioms short_mean
end PrimeGap37.PrePoisson
end
