import Target168PreUXTriWalls
import Target168PreHitGrid
/-! The same six actual coarse endpoints cover a near miss by a
first crossing. Use the original occupied witness, with no extra
presence condition on an unhit mesh or on a short label. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreUX
open ExtP (labelProd)
open GateAuditCenter (Test)
open Helmert.Box (Owner)
set_option maxHeartbeats 1400000
variable {j k : ℕ} {T : Test}

theorem near_edge (hl : ExtY.Legal T j k) (ha : height T ≤ 0.43662) (i : Owner) (D : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ A R : ℕ, 44 ≤ A → ∀ s ∈ activeTriples T i x A,
    ∀ (c : Fin 3) (d : ℕ), near x R (strongSlab A x (s.2 c)) d →
    ∃ Y ∈ triEnds x A s, Real.log x^D ≤ Y ∧ Y ≤ (x:ℝ)^(0.45:ℝ) ∧
      |(d:ℝ)-Y| ≤ 44/(R:ℝ)*Y := by
  filter_upwards [co_edge_window D,eventually_ge_atTop 168] with x hY hx
  rintro A R hA s hs c d ⟨hd,v,hv,hv₁,hv₂⟩
  obtain ⟨Y,hY₁,hY₂,hY₃⟩ := strong_change hv hd hv₁ hv₂
  obtain ⟨z,m,hz,he,_⟩ := occupied_witness (mem_filter.mp hs).2
  have hcore : z ∈ coreTags x A m s := mem_filter.mpr ⟨hz.2.2.1,he⟩
  obtain ⟨hp,_,hprod,hm,h2,_,hg⟩ := active_geometry hl hx hA hs hz.1 hcore
  have hu := core_strong h2 hcore c
  have hbin := ((mem_filter.mp (mem_filter.mp hu).1).2).trans
    ((mem_filter.mp (mem_filter.mp hY₂).1).2).symm
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hx0 := zero_lt_one.trans_le hx1
  have hp1 : (1:ℝ) ≤ labelProd z.1 := by exact_mod_cast (mem_Icc.mp hp).1
  have hhi (b : Fin 3) : (z.2 b:ℝ) < (x:ℝ)^height T :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hp1).trans_lt (hg b)
  have hlo (a b e : Fin 3) (h : x ≤ labelProd z.1*(z.2 a*z.2 b*z.2 e)) :
      (x:ℝ)^(0.126:ℝ)/4 < z.2 a := by
    have h₁ := complete_pair (by omega : 0 < x) h (hg e)
    have h₂ := h₁.trans_le (mul_le_mul_of_nonneg_left (hhi b).le (Nat.cast_nonneg _))
    have h₃ : (x:ℝ)^(0.126:ℝ)*(x:ℝ)^height T < (z.2 a:ℝ)*(x:ℝ)^height T := by
      rw [←Real.rpow_add hx0]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 0.126+height T ≤ 1-height T)).trans_lt h₂
    have h₄ := lt_of_mul_lt_mul_right h₃ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith [Nat.cast_nonneg (α:=ℝ) (z.2 a)]
  have h₀ : (x:ℝ)^(0.126:ℝ)/4 < z.2 c := by
    have hw := hm.trans_eq hprod.symm
    fin_cases c
    · exact hlo 0 1 2 hw
    · exact hlo 1 0 2 (hw.trans_eq (by ring))
    exact hlo 2 0 1 (hw.trans_eq (by ring))
  obtain ⟨h₁,h₂⟩ := hY A hA _ Y hbin h₀
    ((hhi c).trans_le (Real.rpow_le_rpow_of_exponent_le hx1 ha))
  exact ⟨(Y:ℝ),mem_biUnion.mpr ⟨c,mem_univ _,mem_image_of_mem (fun n : ℕ => (n:ℝ)) hY₁⟩,
    h₁,h₂,hY₃⟩

#print axioms near_edge
end PrimeGap37.PreHit
end
