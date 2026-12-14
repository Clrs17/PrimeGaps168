import Target168PreSectors
import Target168PreRowsDominant
/-! 80:1668--1678. Assemble the new proofs of count, first moment,
diagonal density, pinched-mean normalization and interpolation into
the literal PreRows.Global interface. -/
open Finset
noncomputable section
namespace PrimeGap37.PreHit
open PreRows ExtVRows PreW
variable {ι : Type*} {N e : ℕ}
set_option maxHeartbeats 1600000

def costs (B K : ℝ) (hb : 0 ≤ B) (hk : 0 ≤ K) : Costs :=
  ⟨B,32,32*B^3,64*K,B^4*K,hb,by norm_num,by positivity,by positivity,by positivity⟩

theorem scaled_row {d X : Fin N → ℂ} {B : ℝ}
    (hd : ∀ i, ‖d i‖ ≤ B) : rowNormSq (fun i => d i * X i) ≤ B^2*rowNormSq X := by
  rw [rowNormSq,rowNormSq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)

theorem rows_ready (G : ℕ+) (I : Finset ι) (σ : ι → Sample G.val e)
    (X Y : ι → Fin N → ℂ) (d : Key → Fin N → ℂ) (L : Key → Mat N)
    (hσ : Set.InjOn σ I) (he : 0 < e)
    {C W V U H C0 M B K F R : ℝ} (hC : C=e*C0)
    (hw : 0 < W) (hv : 0 < V) (hu : 0 < U) (hc : 0 < C0) (hm : 0 < M)
    (hG : W=G.val*V) (hH : H=U/W)
    (hb : 0 ≤ B) (hk : 0 ≤ K) (hK : 128*B^2 ≤ K) (hf : 0 ≤ F) (hr : 0 ≤ R)
    (hwin : ∀ i ∈ I, Window V U C0 (σ i)) (hW : ∀ i ∈ I, W ≤ ((σ i).s.val:ℝ)*G.val)
    (hx : ∀ i ∈ I, rowNormSq (X i) ≤ B*M)
    (hy : ∀ i ∈ I, rowNormSq (Y i) ≤ B*M)
    (hd : ∀ k ∈ keys I σ, ∀ i, ‖d k i‖ ≤ B)
    (hmean : ∀ s ∈ shared I σ,
      let r := s.val*G.val/e
      meanCost G L s ≤ K * (e:ℝ)^5 * ((r:ℝ)^3*M^4 + (r:ℝ)^2*M^6))
    (hflat : part I σ X true C0 H V U ≤ K*F)
    (hreg : part I σ X false C0 H V U ≤ K*R) :
    Global I σ (fun i => scaleX (d (group (σ i))) X i) Y L C0 H V U W M e (es e G.val)
      (hit M C W C0 H + F + R) (costs B K hb hk) := by
  have hh : 0 < H := hH.symm ▸ div_pos hu hw
  have he1 : (1:ℝ) ≤ e := by exact_mod_cast Nat.succ_le_of_lt he
  have hes := Nat.cast_pos (α:=ℝ) |>.mpr (es_pos he G.val)
  have hc0 : 0 < C := by rw [hC]; positivity
  refine ⟨hc,hh,hv,hu,hw,hm,he1,hes,by unfold hit; positivity,
    PreInterp.pointwise I σ _ _ hc,hy,?_,?_,?_,?_⟩
  · exact (sample_count I σ hσ G.property he hv hu hc hwin).trans_eq (by simp only [costs]; ring)
  · have h' (i : ι) (hi : i ∈ I) :
        rowNormSq (scaleX (d (group (σ i))) X i) ≤ B^3*M := by
      have hu' := hd (group (σ i)) (mem_image_of_mem _ hi)
      exact (scaled_row (X:=X i) hu').trans ((mul_le_mul_of_nonneg_left (hx i hi)
        (sq_nonneg _)).trans_eq (by ring))
    exact (mean_total I σ _ hσ G.property he hv hu hc hh (by positivity) hm.le hwin h').trans_eq
      (by simp only [costs]; ring)
  · exact sixth_bound G I σ L he hv hu hw hk hG hH (fun i h => (hwin i h).s) hmean
  · exact density_paid I σ X d hσ G.property he hC hw hv hu hh hc hm hb hK hwin hW hx hd hflat hreg

#print axioms scaled_row
#print axioms rows_ready
end PrimeGap37.PreHit
end
