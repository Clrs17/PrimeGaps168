import PrimeGaps186

/-! target168_periodfront_opening.md §1.
Keep the actual unit centre at qr and both coprimality masks in the r term.
The whole family shares one new unit b, and all four correlations share phases. -/
noncomputable section
open PrimeGap186 Finset
namespace PrimeGap37.PeriodFront.Opening

def removed (α : ℕ →₀ ℂ) (q : ℕ) := α.filter (fun n => Nat.Coprime n q)

def centre (α β : ℕ →₀ ℂ) (S : Finset (ℕ × ℕ)) (a : ℕ) : ℝ :=
  ∑ p ∈ S, ‖fullDiscrepancy (finiteConvolution (removed α p.1) (removed β p.1))
                p.2 a‖ / (p.1.totient:ℝ)

def contrast (f : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ :=
  f a a - f a b - f b a + f b b

theorem centre_eq (α β : ℕ →₀ ℂ) (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, p.1.Coprime p.2) (a : ℕ) :
    (∑ p ∈ S, ‖meanTerm (finiteConvolution α β) p.1 p.2 a‖) = centre α β S a := by
  refine sum_congr rfl fun p hp => ?_
  rw [meanTerm_eq_fullDiscrepancy_filter_coprime _ _ _ _ (hs p hp),
    finiteConvolution_filter_coprime,norm_div,Complex.norm_natCast]
  rfl

theorem one_unit (f : ℕ →₀ ℂ) (S : Finset (ℕ × ℕ)) {G : ℕ}
    (hG : 0 < G) (hs : ∀ p ∈ S, p.1.Coprime p.2 ∧ p.1 * p.2 ∣ G) (a : ℕ) :
    ∃ b ∈ primitiveResidues G,
      (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) ≤
      ∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖ := by
  let d (b : ℕ) := ∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖
  have hphi := Nat.totient_pos.mpr hG
  have hne : (primitiveResidues G).Nonempty := card_pos.mp (by
    rw [primitiveResidues_card]
    exact hphi)
  obtain ⟨b,hb,he⟩ := exists_mem_eq_sup' hne d
  refine ⟨b,hb,(sum_norm_dispersion_le_global_average f hG S (fun p hp =>
    ⟨(hs p hp).1,dvd_trans (dvd_mul_right p.1 p.2) (hs p hp).2⟩) a).trans ?_⟩
  change (∑ z ∈ primitiveResidues G, d z) / (G.totient:ℝ) ≤ d b
  refine (div_le_iff₀ (Nat.cast_pos.mpr hphi)).mpr ?_
  calc
    _ ≤ ∑ _z ∈ primitiveResidues G, d b := by
      refine sum_le_sum fun z hz => ?_
      exact (le_sup' d hz).trans_eq he
    _ = _ := by rw [sum_const,nsmul_eq_mul,primitiveResidues_card,mul_comm]

theorem coherent (α β : ℕ →₀ ℂ) (sm : Finset ℕ) (w : ℕ → ℝ)
    (hm : α.support ⊆ sm) (hw : ∀ m ∈ sm, 0 ≤ w m) (hw' : ∀ m ∈ α.support, 1 ≤ w m)
    (S : Finset (ℕ × ℕ)) {G a : ℕ} (hG : 0 < G) (ha : a.Coprime G)
    (hs : ∀ p ∈ S, p.1.Coprime p.2 ∧ p.1 * p.2 ∣ G) :
    ∃ b ∈ primitiveResidues G, ∃ z : ℕ × ℕ → ℂ,
      (∀ p ∈ S, ‖z p‖ = 1) ∧
      (∑ p ∈ S, ‖fullDiscrepancy (finiteConvolution α β) (p.1*p.2) a‖) ≤
        centre α β S a +
        Real.sqrt (((S.image Prod.snd).card:ℝ) * (∑ m ∈ α.support, ‖α m‖ ^ 2) *
          (contrast (mixedCorrelation sm w S β z a) a b).re) := by
  let f := finiteConvolution α β
  obtain ⟨b,hb,hd⟩ := one_unit f S hG hs a
  obtain ⟨z,hz,_,hcs⟩ := exists_phases_deltaZero_mass_sq_le α β sm w hm hw hw'
    G S (fun p hp => (hs p hp).2) a a b ha ha (mem_filter.mp hb).2
  rw [dispersionEnergy_eq_four_mixedCorrelations] at hcs
  refine ⟨b,hb,z,hz,?_⟩
  calc
    _ ≤ ∑ p ∈ S, (‖meanTerm f p.1 p.2 a‖ + ‖dispersionTerm f p.1 p.2 a‖) := by
      refine sum_le_sum fun p _ => ?_
      rw [fullDiscrepancy_eq_dispersion_add_mean,add_comm]
      exact norm_add_le _ _
    _ ≤ _ := by
      rw [sum_add_distrib,centre_eq α β S (fun p hp => (hs p hp).1) a]
      exact add_le_add le_rfl (hd.trans (Real.le_sqrt_of_sq_le hcs))

#print axioms centre_eq
#print axioms one_unit
#print axioms coherent
#print axioms PrimeGap186.meanTerm_eq_fullDiscrepancy_filter_coprime
#print axioms PrimeGap186.finiteConvolution_filter_coprime
#print axioms PrimeGap186.sum_norm_dispersion_le_global_average
#print axioms PrimeGap186.exists_phases_deltaZero_mass_sq_le
#print axioms PrimeGap186.dispersionEnergy_eq_four_mixedCorrelations

end PrimeGap37.PeriodFront.Opening
