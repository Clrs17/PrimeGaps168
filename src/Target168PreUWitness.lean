import Target168PreULow
import Target168PreUDenseA
import Target168ExtTB1

/-! target168_rough_inverse.md §6. The full physical modulus (including
the wheel) is the integer factored for *each real target X* in 186:69940.
The sieve representative is chosen on the whole prime set in 186:130585. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreU
open ExtT
open Helmert GateAuditFrozen RoughChoice
open GateAuditOrdinary (physical)
open GateAuditCenter (Test)

def denseScale (x δ : ℝ) : Set.Ici (1:ℝ) :=
  ⟨max 1 (x ^ δ),show (1:ℝ) ≤ max 1 (x ^ δ) from le_max_left _ _⟩

theorem physical_dense (M : Physical) {h l : ℝ} (hg : MicroGap h l)
    (hl : 0.499986 ≤ l) (hql : l ≤ M.q) (hh : 0.524960 ≤ h)
    (hgate : MissingMacro.GateAudit.Reserved.Gate M.root h 0 0.000003) :
    Nonempty (DenseDivisibilityWitness (denseScale M.x (b1Delta h l)) 1 M.Q) := by
  have hpos := Nat.pos_of_ne_zero M.squarefree.ne_zero
  refine single_dense_iff.mpr ⟨hpos,?_⟩
  intro X hx hX
  have hx0 := zero_lt_one.trans_le hx
  have hx1 : (1:ℝ) < M.x := by exact_mod_cast M.hx
  have hx2 := zero_lt_one.trans hx1
  have hp := M.log_x_pos
  let s := Real.log X / Real.log M.x
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg hx) hp.le
  have hsq : s ≤ M.q :=
    div_le_div_of_nonneg_right (Real.log_le_log hx0 hX) hp.le
  obtain ⟨V,hV,_,hd,_,_,_,he,_,_⟩ :=
    b1_integer_divisor M hg hl hql hh (by norm_num : (0:ℝ) ≤ 0.423) hgate hs hsq
  have hd0 : (0:ℝ) < M.divisor V := by exact_mod_cast Nat.pos_of_dvd_of_pos hd hpos
  obtain ⟨_,hlo,hhi,_⟩ := hV
  rw [he] at hlo hhi
  unfold s at hlo hhi
  refine ⟨_,hd,?_,(Real.log_le_log_iff hd0 hx0).mp ((div_le_div_iff_of_pos_right hp).mp hhi)⟩
  have hpow := Real.rpow_pos_of_pos hx2 (b1Delta h l)
  change X / max 1 ((M.x:ℝ) ^ b1Delta h l) ≤ _
  apply (div_le_div_of_nonneg_left hx0.le hpow (le_max_right _ _)).trans
  apply (Real.log_le_log_iff (div_pos hx0 hpow) hd0).mp
  rw [Real.log_div hx0.ne' hpow.ne',Real.log_rpow hx2]
  rw [sub_le_iff_le_add,← div_le_div_iff_of_pos_right hp,add_div,
    mul_div_cancel_right₀ _ hp.ne']
  unfold b1Delta micro
  linarith

def middleModuli (i : Box.Owner) (j k x : ℕ) (l : ℝ) : Finset ℕ :=
  (PreX.moduli i j k x).filter fun q => bareFloor x q = l

def denseLevels (x θ δ : ℝ) (P : Finset ℕ) : Finset ℕ :=
  (Icc 1 ⌊x^θ⌋₊).filter fun q =>
    q ∣ (∏ p ∈ P, p) ∧ Nonempty (DenseDivisibilityWitness (denseScale x δ) 1 q)

def livePrimes (x : ℕ) := (PreFRO.fullLevel x (Mass.W H x)).primeFactors

theorem middle_moduli_eventually :
    ∀ᶠ x : ℕ in atTop, ∀ (T : Test) (i : Box.Owner) (j k : ℕ), ExtY.Legal T j k →
      ∀ ω : ExtY.Colour x (Mass.W H x) i, ∀ a, ExtY.Projects (root x) ω a →
      (∀ p ∈ livePrimes x, p.Prime) ∧ a.Coprime (∏ p ∈ livePrimes x, p) ∧
      ∀ l, 0.499986 ≤ l → MicroGap (PreFRO.rowHeight T) l →
        0.524960 ≤ PreFRO.rowHeight T →
        middleModuli i j k x l ⊆ denseLevels x (b1Theta l)
          (b1Delta (PreFRO.rowHeight T) l) (livePrimes x) := by
  filter_upwards [PreFRO.live_facts_eventually,ExtO.actual_wheel_eventually H,
    eventually_gt_atTop 1] with x hf hw hx
  intro T i j k hl ω a ha
  obtain ⟨hu,hf'⟩ := hf T i j k hl ω a ha
  have he : (∏ p ∈ livePrimes x, p) = PreFRO.fullLevel x (Mass.W H x) :=
    PreFRO.full_prime_product x hw.2.1
  refine ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,by rwa [he],?_⟩
  intro l hl' hg hh q hq
  obtain ⟨hm,hfl⟩ := mem_filter.mp hq
  have h := hf' q hm
  obtain ⟨S,_,rfl,hS,_⟩ := h.attained
  rw [bareFloor_level] at hfl
  have hlow := hS.lower
  have hupp := hS.upper
  rw [hfl] at hlow hupp
  let M : Physical := ⟨x,ExtY.level S,hx,h.squarefree⟩
  have hd := physical_dense M hg hl' hlow hh (hS.gate 0)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h.positive,Nat.le_floor ?_⟩,by rw [he]; exact ⟨h.divides,hd⟩⟩
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hq1 : (0:ℝ) < ExtY.level S := by exact_mod_cast h.positive
  apply (Real.logb_le_iff_le_rpow hx1 hq1).mp
  change physical x (ExtY.level S) ≤ b1Theta l
  unfold b1Theta b1T micro
  linarith [le_max_right (0.500001:ℝ) (l+4*0.000001)]

#print axioms PrimeGap186.single_dense_iff
#print axioms physical_dense
#print axioms middle_moduli_eventually
end PrimeGap37.PreU
