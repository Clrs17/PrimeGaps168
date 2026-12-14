import Target168PreSBlock

/-! Bilinear §§1–4. Normalize the long length before Outer.outer_positive
so that M_*N≥x. The coefficients and the original short length stay
fixed. This gives the required direction of the actual H₀ inequality
also when the original M N is only comparable with x. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Outer PeriodFront.Bilinear

theorem valid_raise {x M N c C W : ℝ} {k : ℕ} {α β : ℕ →₀ ℂ}
    (hx : 0 < x) (hc : 0 < c) (hC : 1 ≤ C)
    (h : valid x M N c C W k α β) :
    valid x (max M (x/N)) N (c/C) C W k α β := by
  obtain ⟨hl,hu,hm,hn,hα,hβ⟩ := h
  have hN := (Real.rpow_pos_of_pos hx (0.3:ℝ)).trans_le hn
  have hM := (Real.rpow_pos_of_pos hx (0.3:ℝ)).trans_le hm
  have hle : max M (x/N) ≤ C*M := by
    apply max_le (le_mul_of_one_le_left hM.le hC)
    rw [div_le_iff₀ hN]
    exact ((div_le_iff₀ (by positivity : 0 < C)).mp hl).trans_eq (by ring)
  refine ⟨hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN.le),?_,
    hm.trans (le_max_left _ _),hn,?_,?_⟩
  · rw [max_mul_of_nonneg _ _ hN.le,div_mul_cancel₀ _ hN.ne']
    exact max_le hu (le_mul_of_one_le_left hx.le hC)
  · intro n hmem
    obtain ⟨hl',hu',hb⟩ := hα _ hmem
    exact ⟨(mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ c/C)).trans
      (by rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : C ≠ 0)]; exact hl'),
      hu'.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)),hb⟩
  · intro n hmem
    obtain ⟨hl',hu',hb⟩ := hβ _ hmem
    exact ⟨(mul_le_mul_of_nonneg_right (div_le_self hc.le hC) hN.le).trans hl',hu',hb⟩

theorem raise_long {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W : ℝ} {k s : ℕ}
    (h : EitherSide active M N α β c C W k s) :
    EitherSide active (fun x i => max (M x i) (x/N x i)) N α β (c/C) C W k s := by
  have hc := h.lower
  have hC := h.upper
  have hh := h.data
  rcases h with h|h
  · refine Or.inl ⟨by positivity,hC,h.bound,?_,h.sw⟩
    filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with x ht hx
    exact fun i hi => valid_raise (by positivity) hc hC (ht i hi)
  · refine Or.inr ⟨by positivity,hC,h.bound,?_,?_⟩
    · filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with x ht hx
      intro i hi
      obtain ⟨hl,hu,hm,hn,hα,hβ⟩ := valid_raise (by positivity) hc hC (ht i hi)
      rw [mul_comm] at hl hu
      exact ⟨hl,hu,hn,hm,hβ,hα⟩
    · intro A hA
      obtain ⟨K,hK,hs⟩ := h.sw A hA
      refine ⟨K,hK,?_⟩
      filter_upwards [hs,eventually_gt_atTop (1:ℕ)] with x ht hx
      intro i hi q r a hq hr ha
      have hx1 : (1:ℝ) < x := by exact_mod_cast hx
      have hlog := Real.log_pos hx1
      exact (ht i hi q r a hq hr ha).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (by positivity)) (by positivity))

theorem Dyadic.h_length {p : Scales drift} (dy : Dyadic p) :
    p.H = p.R*p.Q^2*p.N/p.x := by
  have hx := zero_lt_one.trans_le p.xone
  rw [dy.hH,dy.hR,dy.hQ,dy.hN,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,
    ← Real.rpow_add hx,eq_div_iff hx.ne',← Real.rpow_add_one hx.ne']
  congr 1
  push_cast
  ring

theorem Dyadic.cutoff {p : Scales drift} (dy : Dyadic p) {M : ℝ} (_hM : 0 < M) :
    p.x^drift*p.R*p.Q^2/(max M (p.x/p.N))/p.c ≤ p.x^drift*p.H/p.c := by
  have hn := p.hn
  have hr := p.hr
  have hx := zero_lt_one.trans_le p.xone
  rw [dy.h_length]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hMN : p.x ≤ max M (p.x/p.N)*p.N := (div_le_iff₀ hn).mp (le_max_right _ _)
  calc
    _ ≤ p.x^drift*p.R*p.Q^2/(p.x/p.N) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ((div_le_iff₀ hn).mpr hMN)
    _ = _ := by field_simp

#print axioms valid_raise
#print axioms raise_long
#print axioms Dyadic.h_length
#print axioms Dyadic.cutoff
end PrimeGap37.PreS
end
