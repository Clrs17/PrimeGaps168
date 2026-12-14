import Target168PreColumns
import Target168UnifiedError

/-! target168_last_solution.md §5 (5),(6), rough_inverse §9. Precision is
chosen before the grid. The zero extension includes the soft endpoints.
Do not pay the two absolute centres once per separated box. -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.PreX
open Helmert ExtY UnifiedError
open GateAuditCenter (Test label)
open Helmert.Box (Owner)
open GateAuditFrozen (H)
open RoughChoice (root)
variable {T : Test} {i : Owner} {x j k : ℕ}

def moduli (i : Owner) (j k x : ℕ) := (live i j k x (Mass.W H x)).image level
def weight (q : ℕ) : ℝ := (q.divisors.card : ℝ)^7

theorem discrepancy_eq (s : Finset ℕ) (f : ℕ → ℝ) (q a : ℕ) :
    discrepancy s f q a = ∑ m ∈ s, ((if Nat.ModEq q m a then (1:ℝ) else 0) -
      (if m.Coprime q then 1 / (q.totient : ℝ) else 0)) * f m := by
  rw [discrepancy, residueSum, unitMean, sum_filter, sum_filter,
    sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

theorem zero_extension (T : Test) (i : Owner) {s : Finset ℕ} (hs : interval i x ⊆ s)
    (q a : ℕ) :
    discrepancy s (original T i x) q a = progression T i x q a := by
  rw [discrepancy_eq,progression]
  symm
  calc
    _ = ∑ m ∈ interval i x, ((if Nat.ModEq q m a then (1:ℝ) else 0) -
      (if m.Coprime q then 1 / (q.totient : ℝ) else 0)) * original T i x m := by
        exact sum_congr rfl fun m hm => by rw [original, ite_eq_left hm]
    _ = _ := sum_subset hs fun m _ hm => by simp [original,hm]

/-- Remainder of the actual four signed columns of P and Q, with the entire
separated main convolution subtracted. No sign or coefficient can be dropped. -/
def residual (T : Test) (i : Owner) (x : ℕ) (B : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (m : ℕ) : ℝ :=
  (∑ z, if m ∈ interval i x then column T x z m else 0) - ∑ b ∈ B, f b m

theorem separated_sum (hl : Legal T j k) (hx : 32768 ≤ x) (i : Owner)
    (B : Finset ℕ) (f : ℕ → ℕ → ℝ) (s : Finset ℕ) (hs : interval i x ⊆ s)
    (ω : Colour x (Mass.W H x) i) {a : ℕ} (ha : Projects (root x) ω a)
    (δ : ℕ → ℝ) (ε : ℝ)
    (hb : ∀ b ∈ B, (∑ q ∈ moduli i j k x,
      weight q * |discrepancy s (f b) q a|) ≤ δ b)
    (hr : (∑ q ∈ moduli i j k x,
      weight q * absoluteError s (residual T i x B f) q a) ≤ ε) :
    weighted T j k (root x) ω ≤ (∑ b ∈ B, δ b) + ε := by
  have split : ∀ m, original T i x m = (∑ b : B, f b.val m) + residual T i x B f m := by
    intro m
    rw [sum_coe_sort B (fun b => f b m), residual, original_split hl hx]
    ring
  have h := weighted_separation_error s (original T i x) (fun b : B => f b.val)
    (residual T i x B f) split (moduli i j k x) (fun _ => a) weight
    (fun b => δ b.val) ε (fun q _ => by unfold weight; positivity)
    (fun b => hb b.val b.property) hr
  rw [weighted_eq_image (Mass.W_positive H x) ha]
  simp_rw [zero_extension T i hs, sum_coe_sort B δ] at h
  exact h

theorem uniform39_separated (hl : Legal T j k) (i : Owner)
    (B : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) (s : ℕ → Finset ℕ)
    (κ : ℕ) (C D : ℝ) (hC : 0 < C) (hD : 0 ≤ D)
    (hs : ∀ᶠ x : ℕ in atTop, interval i x ⊆ s x)
    (hcard : ∀ᶠ x : ℕ in atTop, ((B x).card : ℝ) ≤ (Real.log x)^κ)
    (hb : ∀ᶠ x : ℕ in atTop, ∀ ω : Colour x (Mass.W H x) i, ∀ a,
      Projects (root x) ω a → ∀ b ∈ B x,
      (∑ q ∈ moduli i j k x, weight q * |discrepancy (s x) (f x b) q a|) ≤
        C*x/(Real.log x)^(39+κ))
    (hr : ∀ᶠ x : ℕ in atTop, ∀ ω : Colour x (Mass.W H x) i, ∀ a,
      Projects (root x) ω a →
      (∑ q ∈ moduli i j k x, weight q *
        absoluteError (s x) (residual T i x (B x) (f x)) q a) ≤ D*x/(Real.log x)^39) :
    Uniform39 T i j k := by
  refine ⟨C+D, by positivity, ?_⟩
  filter_upwards [hs,hcard,hb,hr,eventually_ge_atTop 32768] with x hxs hc hbox hres hx
  intro ω
  obtain ⟨a,ha⟩ := exists_projects (root x) ω
  have hx1 : 1 < x := by omega
  have hp : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx1)
  apply (separated_sum hl hx i (B x) (f x) (s x) hxs ω ha
    (fun _ => C*x/(Real.log x)^(39+κ)) _ (hbox ω a ha) (hres ω a ha)).trans
  rw [sum_const,nsmul_eq_mul]
  refine (add_le_add_left (mul_le_mul_of_nonneg_right hc (by positivity :
    0 ≤ C*x/(Real.log x)^(39+κ))) _).trans_eq ?_
  rw [pow_add]
  field_simp

#print axioms discrepancy_eq
#print axioms zero_extension
#print axioms separated_sum
#print axioms uniform39_separated
end PrimeGap37.PreX
end
