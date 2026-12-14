import Target168ExtTGate

noncomputable section
open Finset
namespace PrimeGap37.ExtT
open MissingMacro
open MissingMacro.GateAudit
open MissingMacro.GateAudit.Reserved

def b1T (l : ℝ) : ℝ := max 0.500001 (l+4*micro)
def b1Theta (l : ℝ) : ℝ := b1T l+micro
def b1Omega (l : ℝ) : ℝ := (b1Theta l-0.5)/2
def b1Delta (H l : ℝ) : ℝ := lossD H l+micro
def b1Epsilon : ℝ := micro/2
def b1Eta : ℝ := 0.005
def b1Sigma0 (a : ℝ) : ℝ := 0.5-a+8*micro
def b1A (a : ℝ) : ℝ := a-4*micro
def b1I (I : ℝ) : ℝ := I-0.00005

theorem b1_smooth_parameters {H a u I l : ℝ}
    (ho : RoughSchedule.ok H a u I) (hl : 0.499986 ≤ l) (hh : l ≤ 0.515)
    (hhH : l ≤ H) :
    (34*(b1T l-0.5)+14*lossD H l ≤ 0.615 ∧
      1.5+27*(b1T l-0.5)+15*lossD H l+0.044 ≤ 5*(a-0.000007)) ∧
    (a+b1T l < 1 ∧
      0.25+7*(b1T l-0.5)/2+2*lossD H l+0.00015 < b1I I ∧ I < 0.5) ∧
    0 < b1Sigma0 a ∧
    0.25+7*b1Omega l+2*b1Delta H l < b1I I ∧
    b1A a+b1Theta l+b1Eta < 1 := by
  have ht : b1T l ≤ max 0.500001 (l+0.000004) := by
    unfold b1T micro
    norm_num
  have hd := lossD_upper H l
  have hlw := RoughSchedule.lower ho hl hh ht (by norm_num [micro] at hd ⊢; exact hd)
  have hsm := RoughSchedule.smooth ho hl hhH ht (by norm_num [micro] at hd ⊢; exact hd)
  obtain ⟨hH, hHu, ha, hau, hA, hI, hIu, hrest⟩ := ho
  have htH : b1T l ≤ H+4*micro := by
    apply max_le
    · norm_num [micro]
      linarith
    · linarith [hhH]
  refine ⟨hlw, hsm, ?_, ?_, ?_⟩
  · unfold b1Sigma0
    norm_num [micro]
    linarith
  · unfold b1Omega b1Delta b1Theta b1I
    norm_num [micro]
    linarith [hsm.2.1]
  · unfold b1A b1Theta b1Eta
    norm_num [micro] at htH ⊢
    linarith

theorem b1_integer_divisor (M : Physical) {H A l s : ℝ}
    (hg : MicroGap H l) (hl : 0.499986 ≤ l)
    (hql : l ≤ M.q) (hH : 0.524960 ≤ H) (hA : A ≤ 0.423)
    (hGate : Reserved.Gate M.root H A 0.000003) (hs : 0 ≤ s) (hsq : s ≤ M.q) :
    ∃ V, Pass M.root V s (lossD H l) ∧ Thin M.root (lossD H l) ∧
      M.divisor V ∣ M.Q ∧ M.divisor (M.root \ V) ∣ M.Q ∧
      Nat.Coprime (M.divisor V) (M.divisor (M.root \ V)) ∧
      M.divisor V * M.divisor (M.root \ V) = M.Q ∧
      mass V = Real.log (M.divisor V) / Real.log M.x ∧
      mass (M.root \ V) = Real.log (M.divisor (M.root \ V)) / Real.log M.x ∧
      mass V + mass (M.root \ V) = M.q := by
  have hw := window_of_gate M hg hl hql hH hA hGate
  obtain ⟨V, hV⟩ := Reserved.first_pass hw hs (by rwa [Physical.mass_root])
  have hVsub : V ⊆ M.root := hV.1
  have hRsub : M.root \ V ⊆ M.root := sdiff_subset
  have hdis : Disjoint V (M.root \ V) := by
    rw [disjoint_left]
    intro y hyV hyR
    exact (mem_sdiff.mp hyR).2 hyV
  have hsum : mass (M.root \ V) + mass V = mass M.root := sum_sdiff hVsub
  rw [Physical.mass_root] at hsum
  exact ⟨V, hV, Reserved.first_thin hw, M.divisor_dvd V, M.divisor_dvd _,
    M.coprime_divisor hdis, M.divisor_compl hVsub, M.mass_of_subset hVsub,
    M.mass_of_subset hRsub, by linarith⟩

end PrimeGap37.ExtT
