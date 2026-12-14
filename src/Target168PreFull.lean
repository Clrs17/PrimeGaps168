import Target168PreOrdered
/-! Full three-free-axis box against the actual live image of ExtY.
One common a, dyadic Q, physical q, and an arbitrary subset of the live
moduli chosen by the distribution estimates. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PrePoisson
open UnifiedError ExtH Helmert GateAuditFrozen RoughChoice
set_option maxHeartbeats 2300000

def trueClass (q : ℕ+) (a : ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
    (x y z : FreeAxis) (t : ℝ) : ℂ :=
  if ha : a.Coprime q.val then liveClass q a ha ms α x y z t else 0

theorem sum_pos (Q : Finset ℕ) (F : ℕ → ℝ) (hq : ∀ q ∈ Q, 0 < q) :
    ∑ q ∈ Q, F q = ∑ q ∈ positives Q, F q.val := by
  have hi : (positives Q).image (fun q => q.val) = Q := by
    ext n
    constructor
    · intro hn
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
      exact (mem_positives Q q).mp hq
    · intro hn
      exact mem_image.mpr ⟨⟨n,hq n hn⟩,(mem_positives Q _).mpr hn,rfl⟩
  exact (congrArg (fun t => ∑ q ∈ t, F q) hi.symm).trans
    (sum_image (fun _ _ _ _ h => Subtype.ext h))

def trunc (X : ℕ) : ℝ := (X:ℝ) ^ ((1/100000000:ℝ)/2)

def tailPrice (Q : Finset ℕ) (ms : Finset ℕ+) (α : ℕ+ → ℂ) (E L : ℝ) : ℝ :=
  ∑ q ∈ positives Q, tau q ^ 7 *
    ((∑ m ∈ ms, ‖α m‖) * (6*(q.val.totient:ℝ)^2 * L^2 * E))

theorem full_box (T : GateAuditCenter.Test) (i : Box.Owner) (j k : ℕ)
    (hl : ExtY.Legal T j k) (e r A : ℕ) :
    ∀ᶠ X : ℕ in atTop,
    ∀ ω : ExtY.Colour X (Mass.W H X) i, ∀ a, ExtY.Projects (root X) ω a →
    ∀ (Q S : Finset ℕ) (f : ℕ → ℝ) (ms : Finset ℕ+) (α : ℕ+ → ℂ)
      (x y z : FreeAxis) (E L M Bw B : ℝ),
      Q ⊆ PreX.moduli i j k X →
      (∀ m ∈ ms, ∀ u ∈ x.I, ∀ v ∈ y.I, ∀ w ∈ z.I, m.val*(u*v*w) ∈ S) →
      (∀ n ∈ S, (f n:ℂ) = ordered ms α x y z n) →
      0 ≤ E → (∀ q ∈ positives Q, ∀ b ∈ ({x,y,z} : Finset FreeAxis), b.sup + E ≤ L ∧
        ∃ J, tailCost b.F J q.val b.N (trunc X / 2) ≤ E) →
      0 < M → M ≤ (X:ℝ)^(0.129486:ℝ) → 0 ≤ Bw → 0 ≤ B → B*Bw^3 ≤ (Real.log X)^r →
      (∀ m ∈ ms, (m.val:ℝ) ≤ 2*M ∧ m.val ≤ X^2) →
      (∀ t, ‖x.ft t‖ ≤ Bw ∧ ‖y.ft t‖ ≤ Bw ∧ ‖z.ft t‖ ≤ Bw) →
      (∀ m ∈ ms, ‖α m‖ ≤ B * tau m ^ e) →
    (∑ q ∈ Q, PreX.weight q * |discrepancy S f q a|) ≤
      (∑ q ∈ positives Q, tau q ^ 7 * ‖trueClass q a ms α x y z (trunc X)‖) +
      (X:ℝ)/(Real.log X)^A + tailPrice Q ms α E L := by
  filter_upwards [PreFRO.live_facts_eventually,short_mean T i j k hl 0 e r A,
    eventually_gt_atTop 1] with X hlive hs hx
  intro ω a ha Q S f ms α x y z E L M Bw B hq hS hf hE hcap hM hm hw hB hBw hms hb hα
  have h0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hu := (hlive T i j k hl ω a ha).2
  have hq' : positives Q ⊆ positives (PreX.moduli i j k X) := fun q h =>
    (mem_positives _ q).mpr (hq ((mem_positives _ q).mp h))
  have hh := hs M x.N y.N z.N Bw B (positives Q) ms (fun _ _ => x.ft)
    (fun _ _ => y.ft) (fun _ _ => z.ft) (fun _ m => α m) hM hm x.hn y.hn z.hn
    hw hB hBw hq' hms (fun _ _ _ _ => hb) (fun _ _ m hm _ => by simpa using hα m hm)
  rw [sum_pos Q _ (fun q h => (hu q (hq h)).positive)]
  refine le_trans ?_ (add_le_add_left (add_le_add_right hh _) _)
  rw [tailPrice,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q h => ?_
  have hunit := (hu q.val (hq ((mem_positives _ q).mp h))).unit
  have he := ordered_error q a hunit ms α x y z (ε:=1/100000000) h0 hE (hcap q h)
  rw [trueClass,dite_eq_left hunit,← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (tau_nonneg q) 7)
  rw [← Real.norm_eq_abs,← Complex.norm_real,ordered_window q.val a ms α x y z S f hS hf]
  apply le_trans (norm_le_norm_sub_add _ _)
  rw [add_comm]
  exact add_le_add (norm_sub_le _ _) he

#print axioms sum_pos
#print axioms full_box
end PrimeGap37.PrePoisson
end
