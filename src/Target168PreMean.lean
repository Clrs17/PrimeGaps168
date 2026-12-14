import Target168PreAxis
/-! rough_initial §2. Put tau(q)^7 inside the actual weight before applying
the dyadic theorem. Each positive modulus belongs to exactly one band. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.PrePoisson
open ExtH ExtV
set_option maxHeartbeats 2100000

def band (q : ℕ+) := Nat.log 2 q.val
def scale (q : ℕ+) : ℝ := (2:ℝ)^band q

theorem in_band (q : ℕ+) : scale q ≤ q.val ∧ (q.val : ℝ) < 2 * scale q := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q.val
  rw [pow_succ, Nat.mul_comm _ 2] at h
  unfold scale band
  exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 q.property.ne', by exact_mod_cast h⟩

def removed (x ε X Y Z : ℝ) (f g h : Axis) (W : ℕ+ → ℕ+ → ℂ)
    (ms : Finset ℕ+) (q : ℕ+) : ℂ :=
  ∑ m ∈ ms, if m.val.Coprime q.val then W q m *
    meanPiece q.val (f q m) (g q m) (h q m) X Y Z
      (x ^ (ε/2)*scale q/X) (x ^ (ε/2)*scale q/Y) (x ^ (ε/2)*scale q/Z) (X*Y*Z)
    else 0

theorem removed_bound (x ε X Y Z : ℝ) (f g h : Axis) (W : ℕ+ → ℕ+ → ℂ)
    (ms : Finset ℕ+) (q : ℕ+) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    tau q ^ 7 * ‖removed x ε X Y Z f g h W ms q‖ ≤
    ∑ m ∈ ms, masked x ε (scale q) X Y Z f g h
      (fun q m => (tau q : ℂ)^7 * W q m) q m := by
  have ht := tau_nonneg q
  unfold removed
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg ht 7)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  unfold masked
  split
  · rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (meanPiece_le _ _ _ _ _ _ _ _ _ _ (by positivity))
      (by positivity)
  · simp

theorem all_bands {δ : ℝ} (hδ : 0 < δ) (d e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ) (ε M X Y Z Bw B : ℝ)
      (qs ms : Finset ℕ+) (f g h : Axis) (W : ℕ+ → ℕ+ → ℂ),
    1 ≤ x → 0 < M → 0 < X → 0 < Y → 0 < Z → 0 ≤ Bw → 0 ≤ B →
    (∀ q ∈ qs, q.val ≤ x^2 ∧ Squarefree q.val) →
    (∀ m ∈ ms, (m.val:ℝ) ≤ 2*M ∧ m.val ≤ x^2) →
    (∀ q ∈ qs, ∀ m ∈ ms, ∀ t, ‖f q m t‖ ≤ Bw ∧ ‖g q m t‖ ≤ Bw ∧ ‖h q m t‖ ≤ Bw) →
    (∀ q ∈ qs, ∀ m ∈ ms, m.val.Coprime q.val → ‖W q m‖ ≤ B * tau q ^ d * tau m ^ e) →
    (∑ q ∈ qs, tau q ^ 7 * ‖removed x ε X Y Z f g h W ms q‖) ≤
      ((Nat.log 2 (x^2) + 1 : ℕ):ℝ) * (C * B * Bw^3 * M * (x:ℝ)^(3*ε/2+δ)) := by
  obtain ⟨C,hC,H⟩ := dyadic_total hδ (7+d) e
  refine ⟨C,hC,?_⟩
  intro x ε M X Y Z Bw B qs ms f g h W hx hm hx' hy hz hw hb hq hms hf hW
  let N := Nat.log 2 (x^2) + 1
  have hmem : ∀ q ∈ qs, band q ∈ range N :=
    fun q h' => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hq q h').1))
  rw [← sum_fiberwise_of_maps_to hmem]
  apply le_trans (b := ∑ _r ∈ range N, C * B * Bw^3 * M * (x:ℝ)^(3*ε/2+δ))
  · refine sum_le_sum fun r _ => ?_
    let D := qs.filter fun q => band q = r
    let W' : ℕ+ → ℕ+ → ℂ := fun q m => (tau q : ℂ)^7 * W q m
    have hscale : ∀ q ∈ D, scale q = (2:ℝ)^r := by
      intro q h'
      rw [scale,(mem_filter.mp h').2]
    refine le_trans (b := ∑ q ∈ D, ∑ m ∈ ms, masked x ε ((2:ℝ)^r) X Y Z f g h W' q m) ?_ ?_
    · refine sum_le_sum fun q h' => ?_
      rw [← hscale q h']
      exact removed_bound _ _ _ _ _ _ _ _ _ _ _ hx' hy hz
    apply H x ε _ M X Y Z Bw B D ms f g h W' (by exact_mod_cast hx)
      (by positivity) hm hx' hy hz hw hb
    · intro q h'
      obtain ⟨hq1,hq2⟩ := hq q (mem_filter.mp h').1
      rw [← hscale q h']
      exact ⟨(in_band q).1,(in_band q).2.le,by simpa using
        (show (q.val:ℝ) ≤ (x:ℝ)^2 by exact_mod_cast hq1),hq2⟩
    · intro m h'
      exact ⟨(hms m h').1, by simpa using
        (show (m.val:ℝ) ≤ (x:ℝ)^2 by exact_mod_cast (hms m h').2)⟩
    · exact fun q h' => hf q (mem_filter.mp h').1
    · intro q h' m h'' hu
      have ht := tau_nonneg q
      unfold W'
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,pow_add]
      refine (mul_le_mul_of_nonneg_left (hW q (mem_filter.mp h').1 m h'' hu)
        (pow_nonneg ht _)).trans_eq ?_
      ring
  · rw [sum_const,card_range,nsmul_eq_mul]

#print axioms in_band
#print axioms removed_bound
#print axioms all_bands
end PrimeGap37.PrePoisson
end
