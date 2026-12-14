import Target168PreRowsHeadFree
import Target168PreHitSeed
import Target168PreRowsPair
/-! True length of the first crossing on a fixed active coarse key.
The larger of the two companion lower representatives is paired with
the seed and the frozen prefix. The post-crossing integer stays out. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX PreThree SwitchStopping
open ExtP (labelProd)
open GateAuditCenter (Test)
open Helmert.Box (Owner)
set_option maxHeartbeats 1800000
variable {x n u d A R p c j₀ l₀ : ℕ} {T : Test} {i : Owner} {s : TriKey}
variable {j k l : Fin 3}

theorem seed_in_slab (hx : 168 ≤ x) (hn : seeds i x A s n ≠ 0) :
    n ∈ slab A x s.1.2 := by
  unfold seeds at hn
  obtain ⟨S,hS,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  have he' : n = labelProd S := by
    by_contra h
    exact he (by rw [spike,ite_eq_right h])
  subst n
  have hp := seed_pos hS
  have hb := congrArg (fun t : ℕ × List ℕ × ℕ => t.2.2) (seed_info hS).2.1
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hS
  obtain ⟨m,hm,hz⟩ := mem_biUnion.mp hz
  have hd : labelProd z.1 ∣ m := ⟨_,(trip_prod hz).symm⟩
  have hw := window_bounds hm hx
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,
    (Nat.le_of_dvd (by omega : 0 < m) hd).trans hw.2⟩,hb⟩

theorem joint_bounds {P : ℕ} (hA : 4 ≤ A) (hp : P ∈ slab A x s.1.2)
    (hu : u ∈ strongSlab A x (s.2 j))
    (hj : lo (slab A x (s.2 k)) ≤ lo (slab A x (s.2 j))) :
    0 < tagJoint A x s j k ∧ tagJoint A x s j k ≤ (P:ℝ)*u ∧
    (P:ℝ)*u ≤ 4*tagJoint A x s j k := by
  obtain ⟨hp',hb⟩ := mem_filter.mp hp
  obtain ⟨hu',hc⟩ := mem_filter.mp (mem_filter.mp hu).1
  have he : tagJoint A x s j k = (rep A x P:ℝ)*rep A x u := by
    rw [tagJoint,max_eq_left (Nat.cast_le.mpr hj),rep,rep,hb,hc]
  rw [he]
  obtain ⟨h1,h2,_⟩ := rep_bounds A hp'
  obtain ⟨h3,h4,_⟩ := rep_bounds A hu'
  exact ⟨by positivity,mul_le_mul (Nat.cast_le.mpr h2) (Nat.cast_le.mpr h4)
    (by positivity) (by positivity),rep_product hA hp' hu'⟩

theorem head_range {arm : ℕ → ℝ} (hx : 168 ≤ x) (hx4 : (4:ℝ) ≤ (x:ℝ)^(0.000001:ℝ))
    (hA : 44 ≤ A) (_hs : s ∈ activeTriples T i x A)
    (hj : lo (slab A x (s.2 k)) ≤ lo (slab A x (s.2 j)))
    (harm : ∀ t, arm t ≠ 0 → t ∈ strongSlab A x (s.2 j))
    (hn : conv (conv (seeds i x A s)
      (PreHit.head x R ((x:ℝ)^(height T)/tagJoint A x s j k)
        ((x:ℝ)^(1-2*height T)) p c)) arm n ≠ 0) :
    (x:ℝ)^(height T-0.000001) ≤ n ∧ (n:ℝ) ≤ (x:ℝ)^(1-height T+0.000001) := by
  obtain ⟨b,u,_,_,hb,hu,rfl⟩ := PreDirect.conv_hit hn
  obtain ⟨P,d,_,_,hp,hd,rfl⟩ := PreDirect.conv_hit hb
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 := zero_lt_one.trans_le hx1
  obtain ⟨hj₀,hj₁,hj₂⟩ := joint_bounds (by omega : 4 ≤ A) (seed_in_slab hx hp) (harm _ hu) hj
  unfold PreHit.head axis at hd
  split at hd
  next _ =>
    obtain ⟨hlo,hhi⟩ := frozen_range (div_pos (Real.rpow_pos_of_pos hx0 _) hj₀) hd
    have he : (((P*d)*u:ℕ):ℝ) = (P:ℝ)*u*d := by push_cast;ring
    rw [he]
    constructor
    · refine (Real.rpow_le_rpow_of_exponent_le hx1
        (show height T-0.000001 ≤ height T by linarith)).trans ?_
      exact ((div_le_iff₀ hj₀).mp hlo).trans
        ((mul_le_mul_of_nonneg_left hj₁ (Nat.cast_nonneg (α:=ℝ) d)).trans_eq (by ring))
    have h₁ := mul_le_mul_of_nonneg_right hj₂ (Nat.cast_nonneg (α:=ℝ) d)
    have h₂ := mul_le_mul_of_nonneg_left hhi.le
      (show 0 ≤ 4*tagJoint A x s j k by positivity)
    refine (h₁.trans h₂).trans ?_
    rw [show 4*tagJoint A x s j k*((x:ℝ)^(height T)/tagJoint A x s j k *
      (x:ℝ)^(1-2*height T)) = 4*((x:ℝ)^height T*(x:ℝ)^(1-2*height T)) by field_simp,
      ←Real.rpow_add hx0,show height T+(1-2*height T)=1-height T by ring]
    refine (mul_le_mul_of_nonneg_right hx4 (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_
    rw [←Real.rpow_add hx0,add_comm (0.000001:ℝ)]
  exact (hd rfl).elim

#print axioms seed_in_slab
#print axioms joint_bounds
#print axioms head_range
end PrimeGap37.PreHit
end
