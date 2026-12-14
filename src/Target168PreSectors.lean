import Target168PreIdeal
import Target168PreFlatBox
import Target168PreWAverage
/-! Disjoint rows §3 sectors on actual CRT keys. The common short
coefficient is removed once and the z=0 term is paid by counting. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreRows ExtVRows
variable {ι : Type*} {N e g : ℕ}
set_option maxHeartbeats 1600000
def collinear (a b : Sample g e) :=
  a.u.val*a.c₀.natAbs = b.u.val*b.c₀.natAbs

def apart (I : Finset ι) (σ : ι → Sample g e) (i : ι) :=
  (fiber I σ (group (σ i))).filter fun j => ¬sameSlope (σ i) (σ j)

def part (I : Finset ι) (σ : ι → Sample g e) (X : ι → Fin N → ℂ) (flag : Bool)
    (C0 H V U : ℝ) : ℝ :=
  (∑ i ∈ I, ∑ j ∈ (apart I σ i).filter (fun j =>
    if flag then collinear (σ i) (σ j) else ¬collinear (σ i) (σ j)),
    pair (X i) (X j))/(V*U^2*C0^2*H^2)

theorem split_three (I : Finset ι) (σ : ι → Sample g e) (X : ι → Fin N → ℂ)
    {C0 H V U : ℝ} (hc : 0 < C0) (hh : 0 < H) (hv : 0 < V) (hu : 0 < U) :
    density I σ X C0 H V U =
      (∑ i ∈ I, ∑ j ∈ diagonal I σ i, pair (X i) (X j))/(V*U^2*C0^2*H^2) +
      (part I σ X true C0 H V U + part I σ X false C0 H V U) := by
  rw [full_pairs I σ X hc hh hv hu,part,part,← add_div,← add_div,
    ← sum_add_distrib,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_true,Bool.false_eq_true,ite_false]
  rw [sum_filter_add_sum_filter_not]
  exact (sum_filter_add_sum_filter_not (fiber I σ (group (σ i)))
    (fun j => sameSlope (σ i) (σ j)) (fun j => pair (X i) (X j))).symm

theorem sample_loose (I : Finset ι) (σ : ι → Sample g e) (hσ : Set.InjOn σ I)
    (hg : 0 < g) (he : 0 < e) {C0 V U : ℝ} (hc : 0 < C0) (hv : 0 < V) (hu : 0 < U)
    (hw : ∀ i ∈ I, Window V U C0 (σ i)) :
    (I.card:ℝ) ≤ 32*V*U^2*C0 := by
  exact (sample_count I σ hσ hg he hv hu hc hw).trans
    (div_le_self (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (es_pos he g)))

theorem density_paid (I : Finset ι) (σ : ι → Sample g e) (X : ι → Fin N → ℂ)
    (d : Key → Fin N → ℂ) (hσ : Set.InjOn σ I)
    (hg : 0 < g) (he : 0 < e) {C W V U H C0 M B K F R : ℝ}
    (hC : C=e*C0) (hw : 0 < W) (hv : 0 < V) (hu : 0 < U) (hh : 0 < H)
    (hc : 0 < C0) (hm : 0 < M) (hb : 0 ≤ B)
    (hK : 128*B^2 ≤ K)
    (hwin : ∀ i ∈ I, Window V U C0 (σ i))
    (hW : ∀ i ∈ I, W ≤ ((σ i).s.val:ℝ)*g)
    (hx : ∀ i ∈ I, rowNormSq (X i) ≤ B*M)
    (hd : ∀ k ∈ keys I σ, ∀ i, ‖d k i‖ ≤ B)
    (hflat : part I σ X true C0 H V U ≤ K*F)
    (hreg : part I σ X false C0 H V U ≤ K*R) :
    density I σ (fun i => scaleX (d (group (σ i))) X i) C0 H V U ≤
      B^4*K*(hit M C W C0 H + F + R) := by
  have h0 : 0 ≤ C := by rw [hC]; positivity
  have hc' (i : ι) (hi : i ∈ I) : (e:ℝ)*(σ i).c₀.natAbs ≤ 2*C := by
    rw [hC,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hwin i hi).c (Nat.cast_nonneg _)
  have hz := diagonal_total I σ X hσ hg he h0 hw hv hu hh hc hm.le hb hc' hW
    (sample_loose I σ hσ hg he hc hv hu hwin) hx
  have hp : 0 ≤ hit M C W C0 H := by unfold hit; positivity
  apply (common_ideal I σ X d hd hc hh hv hu).trans
  rw [split_three I σ X hc hh hv hu,mul_assoc (B^4) K,add_assoc (hit _ _ _ _ _),
    mul_add K,mul_add K]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (add_le_add hflat hreg)) (by positivity)
  exact hz.trans (mul_le_mul_of_nonneg_right (by linarith) hp)

#print axioms split_three
#print axioms sample_loose
#print axioms density_paid
end PrimeGap37.PreHit
end
