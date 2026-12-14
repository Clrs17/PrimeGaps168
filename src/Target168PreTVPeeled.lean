import Target168PreTVLeg

/-! T to V on the actual log scales. See target168_rough_continuous.md:27--39,
55--75. The first loss is lossD, whereas the d argument of V is sixthE.
In particular L = v - v' is the clipping correction, not s - v. -/
noncomputable section
namespace PrimeGap37.PreTV.Leg
open ExtT ExtV MissingMacro
variable {M : Physical} {H u s l m d : ℝ}
  (S : SixthSelection M H u s l m d) (h : Fourier) (r₂ : ℕ+) (c : ℤ)

/-- The actual log length before clipping. -/
def actualV := M.index (V S h)
def v := clipReading s d (actualV S h)

theorem actualV_mass : actualV S h = mass (S.peeledV (h.removed M)) :=
  (S.peeled_readings (h.removed M) ∅).1.symm

theorem clipped_reading (hd : 0 ≤ d) :
    s-d ≤ v S h ∧ v S h ≤ s ∧
    0 ≤ v S h - actualV S h ∧ v S h - actualV S h ≤ M.index (h.b M) := by
  have ha := S.peeled_losses (h.removed M) ∅
    (fun p hp => M.root_nonneg p (h.removed_sub M hp)) (by simp)
  rw [h.removed_mass, ← actualV_mass] at ha
  have hv : v S h = max (actualV S h) (s-d) := by
    rw [v, clipReading, min_eq_right ha.2.1, max_comm]
  rw [hv]
  exact RoughPeel.clipped ha.1 ha.2.1 hd (index_nonneg M (h.b_pos M))

/-- K in the unretreated shell convention of 80:1685. -/
def logK := 1 + M.index (U S h r₂) - 2*M.q - m + M.index (h.P M) - M.index (h.b M)

/-- C is the frequency shell scale. Only the density terms read its z field. -/
def peeled (C : ℝ) : Peeled where
  A := M.index (h.A M)
  B := M.index (h.b M)
  P := M.index (h.P M)
  L := v S h - actualV S h
  G := M.index (g S h r₂)
  E := M.index (e S h r₂ c)
  Es := M.index (es S h r₂ c)
  z := Real.log C / Real.log M.x - logK S h r₂

theorem peeled_ok (C : ℝ) (hd : 0 ≤ d) :
    PeeledOK (peeled S h r₂ c C) := by
  obtain ⟨hr, hp⟩ := h.A_index M
  obtain ⟨_, _, hL, hu⟩ := clipped_reading S h hd
  exact ⟨hr, hp, hL, hu, index_nonneg M (g_pos S h r₂),
    index_nonneg M (e_pos S h r₂ c), index_nonneg M (es_pos S h r₂ c)⟩

theorem scale_readings (C : ℝ) :
    let p := peeled S h r₂ c C
    let U' := M.q - v S h - p.B + p.L - p.G
    let W' := v S h - p.L + p.G
    v S h - p.L = M.index (V S h) ∧ U' = M.index (U S h r₂) ∧
      W' = M.index (w S h r₂) ∧
      1+U'-2*M.q-m+p.P-p.B+p.z = Real.log C / Real.log M.x ∧
      p.E = M.index (c.natAbs.gcd (w S h r₂)) ∧
      p.Es = M.index (e S h r₂ c / (e S h r₂ c).gcd (g S h r₂)) := by
  have hq : M.q = M.index (h.b M) + M.index (w S h r₂) + M.index (U S h r₂) := by
    change M.index M.Q = _
    conv_lhs => rw [← product S h r₂]
    rw [index_mul M (Nat.mul_pos (h.b_pos M) (w_pos S h r₂)) (U_pos S h r₂),
      index_mul M (h.b_pos M) (w_pos S h r₂)]
  have hw : M.index (w S h r₂) = M.index (V S h) + M.index (g S h r₂) :=
    index_mul M (V_pos S h) (g_pos S h r₂)
  rw [hw] at hq
  dsimp only [peeled, actualV, logK]
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  · ring
  · linarith only [hq]
  · linarith only [hw]
  · linarith only [hq]

section Grid
variable (S₀ : SixthSelection M H u s l m (lossD H l))
  (hg : MicroGap H l) (hq : M.q ≤ l+0.000004) (hm : m ≤ u+micro)
include hg hq hm

theorem actual_box :
    Box H u s l M.q m (v S₀ h) (sixthE H u s l m) := by
  obtain ⟨hlo,hup,_⟩ := clipped_reading S₀ h (lossD_nonneg _ _ hg)
  have hd := lossD_upper H l
  refine ⟨sub_nonneg.mp hg.nonneg, ?_, ?_, ?_, ?_, sixthE_width⟩
  · linarith only [hq]
  · exact hm
  · linarith only [hup]
  · unfold micro at hd
    linarith only [hlo, hd]

theorem actual_term (hw : RoughContinuous.Shape H u s) (C : ℝ) (t : Term) :
    termExp M.q m (v S₀ h) (sixthE H u s l m) s t (peeled S₀ h r₂ c C) ≤
      -saving - paidOf t (peeled S₀ h r₂ c C) :=
  term_le hw (actual_box h S₀ hg hq hm) t (peeled_ok S₀ h r₂ c C (lossD_nonneg _ _ hg))

end Grid
end PrimeGap37.PreTV.Leg
end
