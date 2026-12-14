import Target168PreRowsGeometric
import Target168PreRowsRemotePaid
import Target168PreHighLoss
/-! Sum over all (g,e) and dyadic sign shells at the *squared* stage.
The same ordered triple and label data are retained throughout. -/
noncomputable section
open Finset Filter
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT ExtV PreShared PreRegular
variable {H u s l m η : ℝ} {t : PreDiv.Triple} {x N : ℕ}
  {ι : Type} {j : Coherent} {α : ℕ → ℂ} {f : Fin N → ℕ}
set_option maxHeartbeats 3500000

structure Entry (ι : Type) (H u s l m : ℝ) where
  Y : Physical
  S : SixthSelection Y H u s l m (lossD H l)
  a : Packet
  I : Finset ι
  σ : ι → ActualSample S a
  ρ : ∀ i, UnitAt (modulus (σ i))
  τ : ∀ i, UnitAt (modulus (reverse (σ i)))

def value (z : Entry ι H u s l m) (j : Coherent) (α : ℕ → ℂ) (f : Fin N → ℕ) :=
  moved z.S z.a z.I z.σ z.ρ z.τ j α f

theorem value_nn (z : Entry ι H u s l m) :
    0 ≤ value z j α f := by
  unfold value moved shellContribution ExtVRows.rowContribution
  rw [ExtVRows.prefactor_eq (base_pos z.Y)]
  positivity

structure Legal (x : ℕ) (t : PreDiv.Triple) (j : Coherent) (α : ℕ → ℂ)
    (f : Fin N → ℕ) (L B P Q : ℝ) (k : ShellKey) (z : Entry ι H u s l m) : Prop where
  base : z.Y.x = x
  triple : PreDiv.triple z.Y z.a.h = t
  key : PreTV.key z.S z.a = k.1
  dyad : dyadic ((z.Y.x:ℝ)^Leg.logK z.S z.a.h z.a.partner) z.a.C k.2.1
  hq : z.Y.q ≤ l+0.000004
  hq1 : z.Y.q ≤ 1
  hk : Leg.logK z.S z.a.h z.a.partner ≤ 5
  lifted : ∀ i ∈ z.I, PreMoving.lifted z.S z.a (z.σ i)
  window : Source z.S z.a z.I z.σ z.ρ z.τ j α f L B P Q

variable {L B P Q : ℝ} {k : ShellKey} {z : Entry ι H u s l m}

theorem Legal.range (a : Legal x t j α f L B P Q k z) :
    0 < k.1.1 ∧ 0 < k.1.2 ∧ k.1.1 ≤ x ∧ k.1.2 ≤ x := by
  have h := key_range z.S z.a
  have hQ : z.Y.Q ≤ x := by
    rw [← a.base]
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [← index_rpow z.Y (Nat.pos_of_ne_zero z.Y.squarefree.ne_zero)]
    exact (Real.rpow_le_rpow_of_exponent_le (base_gt_one z.Y).le a.hq1).trans_eq (Real.rpow_one _)
  rw [← a.key]
  exact ⟨h.1,h.2.1,h.2.2.1.trans hQ,h.2.2.2.trans hQ⟩

structure Common (x : ℕ) (H u s l m L B P Q η : ℝ) : Prop where
  gap : MicroGap H l
  mlo : 0 ≤ m
  mhi : m ≤ u+micro
  mone : m ≤ 1
  shape : RoughContinuous.Shape H u s
  eps : 0 < η
  eps' : η ≤ 1/6
  cap : ∀ n : ℕ, Uniform (remote x n) 2 B ((remote x n:ℝ)^(η/100)) ((remote x n)^24)
  coeff : L ≤ (x:ℝ)^(η/100)
  prim : P ≤ (x:ℝ)^(η/100)
  sel : Q ≤ (x:ℝ)^(η/100)

theorem Legal.squared (a : Legal x t j α f L B P Q k z)
    (h : Common x H u s l m L B P Q η) :
    (value z j α f)^2 ≤ ((x:ℝ)^(-saving+η)*PreDiv.fee t)^2 * charge k := by
  have h' := remote_paid z.S z.a a.window a.lifted h.gap h.mlo a.hq h.mhi h.shape a.hq1 h.mone
    a.dyad a.hk h.eps (by rw [a.base]; exact h.cap _) (by rw [a.base]; exact h.coeff)
    (by rw [a.base]; exact h.prim) (by rw [a.base]; exact h.sel)
  apply (pow_le_pow_left₀ (value_nn z) h' 2).trans
  apply (squared_charge z.S z.a a.dyad h.eps').trans_eq
  have hx := base_pos z.Y
  rw [charge,← a.base,a.key,show (2:ℝ)*(retained z.Y z.a.h+η) =
    (retained z.Y z.a.h+η)*(2:ℕ) by push_cast; ring,Real.rpow_mul_natCast hx.le,
    Real.rpow_add hx,PreDiv.fee_eq,a.triple,Real.rpow_add hx]
  ring

theorem square_total (K : Finset ShellKey) (z : K → Entry ι H u s l m)
    (h : Common x H u s l m L B P Q η)
    (a : ∀ k, Legal x t j α f L B P Q k.val (z k)) :
    (∑ k : K, (value (z k) j α f)^2) ≤
      ((x:ℝ)^(-saving+η)*PreDiv.fee t)^2 * geoFee x := by
  apply (sum_le_sum (fun k _ => (a k).squared h)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (Finset.sum_attach K charge).le.trans (charge_total K x (fun k hk => (a ⟨k,hk⟩).range))

theorem root_total (K : Finset ShellKey) (z : K → Entry ι H u s l m)
    (h : Common x H u s l m L B P Q η)
    (a : ∀ k, Legal x t j α f L B P Q k.val (z k)) :
    Real.sqrt (∑ k : K, (value (z k) j α f)^2) ≤
      (x:ℝ)^(-saving+η)*PreDiv.fee t * Real.sqrt (geoFee x) := by
  apply (Real.sqrt_le_sqrt (square_total K z h a)).trans_eq
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by unfold PreDiv.fee; positivity)]

end PrimeGap37.PreMoving
end
