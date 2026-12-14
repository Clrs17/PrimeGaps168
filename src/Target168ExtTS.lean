import Target168ExtTB1

noncomputable section
open Finset
namespace PrimeGap37.ExtT
open MissingMacro
open MissingMacro.GateAudit
open MissingMacro.GateAudit.Reserved
open PeriodFront

def attainedSigma (M : Physical) (γ : ℝ) (V B : Root) : ℝ :=
  mass V + mass B - M.q + γ
def attainedH (M : Physical) (γ : ℝ) (V B : Root) : ℝ :=
  2*M.q-1+attainedSigma M γ V B
def attainedJoint (dual : Bool) (B : Root) : ℝ := SAudit.Joint dual (mass B)
def thirdAim (M : Physical) (γ : ℝ) (dual : Bool) (V B : Root) : ℝ :=
  Reserved.thirdTarget γ (attainedSigma M γ V B) (attainedH M γ V B) (attainedJoint dual B)
def periodU (M : Physical) (γ : ℝ) (dual : Bool) (V B : Root) : ℝ :=
  2*M.q-γ+attainedSigma M γ V B+attainedJoint dual B
def periodP (M : Physical) (γ : ℝ) (dual : Bool) (V B : Root) : ℝ :=
  periodU M γ dual V B+attainedH M γ V B+attainedJoint dual B-γ
def periodC (M : Physical) (γ : ℝ) (dual : Bool) (V B : Root) : ℝ :=
  periodU M γ dual V B/2+attainedH M γ V B+attainedJoint dual B-γ

structure SSelection (M : Physical) (γ d e f : ℝ) (dual : Bool) where
  V : Root
  B : Root
  C : Root
  thin : Thin M.root d
  first : Pass M.root V (SAudit.First dual M.q γ) d
  second : Pass (M.root \ V) B (M.q-γ-mass V+e+2*micro) e
  third_sub : C ⊆ (M.root \ V) \ B
  third_lower : thirdAim M γ dual V B-f ≤ mass C
  third_upper : mass C ≤ thirdAim M γ dual V B

namespace SSelection

variable {M : Physical} {γ d e f : ℝ} {dual : Bool}

def remaining (S : SSelection M γ d e f dual) : Root :=
  M.root \ (S.V ∪ (S.B ∪ S.C))

lemma V_sub (S : SSelection M γ d e f dual) : S.V ⊆ M.root := S.first.1
lemma B_sub (S : SSelection M γ d e f dual) : S.B ⊆ M.root \ S.V := S.second.1
lemma C_sub (S : SSelection M γ d e f dual) : S.C ⊆ (M.root \ S.V) \ S.B := S.third_sub
lemma B_sub_root (S : SSelection M γ d e f dual) : S.B ⊆ M.root := S.B_sub.trans sdiff_subset
lemma C_sub_root (S : SSelection M γ d e f dual) : S.C ⊆ M.root :=
  S.C_sub.trans (sdiff_subset.trans sdiff_subset)
lemma remaining_sub (S : SSelection M γ d e f dual) : S.remaining ⊆ M.root := sdiff_subset

lemma disjoint_VB (S : SSelection M γ d e f dual) : Disjoint S.V S.B := by
  rw [disjoint_left]
  intro y hyV hyB
  exact (mem_sdiff.mp (S.B_sub hyB)).2 hyV
lemma disjoint_VC (S : SSelection M γ d e f dual) : Disjoint S.V S.C := by
  rw [disjoint_left]
  intro y hyV hyC
  exact (mem_sdiff.mp (mem_sdiff.mp (S.C_sub hyC)).1).2 hyV
lemma disjoint_BC (S : SSelection M γ d e f dual) : Disjoint S.B S.C := by
  rw [disjoint_left]
  intro y hyB hyC
  exact (mem_sdiff.mp (S.C_sub hyC)).2 hyB

lemma integer_product (S : SSelection M γ d e f dual) :
    M.divisor S.V * M.divisor S.B * M.divisor S.C * M.divisor S.remaining = M.Q :=
  M.divisor_three_compl S.V_sub S.B_sub_root S.C_sub_root S.disjoint_VB S.disjoint_VC S.disjoint_BC

lemma coprime_VB (S : SSelection M γ d e f dual) :
    Nat.Coprime (M.divisor S.V) (M.divisor S.B) := M.coprime_divisor S.disjoint_VB
lemma coprime_VC (S : SSelection M γ d e f dual) :
    Nat.Coprime (M.divisor S.V) (M.divisor S.C) := M.coprime_divisor S.disjoint_VC
lemma coprime_BC (S : SSelection M γ d e f dual) :
    Nat.Coprime (M.divisor S.B) (M.divisor S.C) := M.coprime_divisor S.disjoint_BC

lemma first_reading (S : SSelection M γ d e f dual) :
    mass S.V = Real.log (M.divisor S.V) / Real.log M.x := M.mass_of_subset S.V_sub
lemma second_reading (S : SSelection M γ d e f dual) :
    mass S.B = Real.log (M.divisor S.B) / Real.log M.x := M.mass_of_subset S.B_sub_root
lemma third_reading (S : SSelection M γ d e f dual) :
    mass S.C = Real.log (M.divisor S.C) / Real.log M.x := M.mass_of_subset S.C_sub_root
lemma remaining_reading (S : SSelection M γ d e f dual) :
    mass S.remaining = Real.log (M.divisor S.remaining) / Real.log M.x :=
  M.mass_of_subset S.remaining_sub

end SSelection

theorem s_selection (M : Physical) {H A a u I l γ : ℝ} (dual : Bool)
    (hg : MicroGap H l) (hl : 0.515 ≤ l) (hlH : l ≤ H)
    (hql : l ≤ M.q) (hqu : M.q ≤ l+4*micro)
    (ho : RoughSchedule.ok H a u I) (hA : A ≤ a-0.00005) (hAcut : A ≤ 0.423)
    (hγ : a-0.000007 ≤ γ) (hγu : γ ≤ 0.5)
    (hwhich : if dual then 0.46 ≤ γ else γ ≤ 0.46)
    (hGate : Reserved.Gate M.root H A 0.000003) :
    Nonempty (SSelection M γ (lossD H l) (lossE H l) (lossF H l) dual) := by
  have hH : 0.524960 ≤ H := ho.1
  have hw := window_of_gate M hg (by linarith) hql hH hAcut hGate
  have hc : SAudit.Cell H l a γ (lossD H l) (lossE H l) (lossF H l) dual :=
    RoughSchedule.higher ho dual hl hlH hγ hγu hwhich (lossD_nonneg H l hg)
      (lossD_le_lossE H l hg) (by have h := lossD_upper H l; norm_num [micro] at h ⊢; linarith)
      (by have h := lossE_upper H l; norm_num [micro] at h ⊢; linarith)
      (by norm_num [lossF, micro])
  have hqlm : l ≤ mass M.root := by rwa [Physical.mass_root]
  have hqum : M.q ≤ l+0.000004 := by norm_num [micro] at hqu ⊢; exact hqu
  have hft := SAudit.first_target hc hql hqum
  obtain ⟨V, hV⟩ := Reserved.first_pass hw hft.1 (by rw [Physical.mass_root]; exact hft.2.1)
  have hthin := Reserved.first_thin hw
  have hsumV : mass (M.root \ V) + mass V = mass M.root := sum_sdiff hV.1
  rw [Physical.mass_root] at hsumV
  have ht : 0 ≤ M.q-γ-mass V+lossE H l+2*micro := by
    norm_num [micro] at ⊢
    linarith [hft.2.2.2.1, hV.2.2.1]
  have hr : 0.4299 ≤ mass (M.root \ V) := by
    linarith [hft.2.2.1, hV.2.2.1]
  have hrest : 0.38 ≤ mass (M.root \ V) -
      (M.q-γ-mass V+lossE H l+2*micro) := by
    norm_num [micro] at hft ⊢
    linarith [hft.2.2.2.2]
  obtain ⟨B, hB⟩ := Reserved.second_pass hw hV ht hr hrest
  have hsumB : mass ((M.root \ V) \ B) + mass B = mass (M.root \ V) := sum_sdiff hB.1
  have hRmass : mass ((M.root \ V) \ B) = M.q-mass V-mass B := by linarith
  have hs0 : 0 ≤ mass V := sum_nonneg (fun p hp => M.root_nonneg p (hV.1 hp))
  have hvlo : M.q-γ-mass V+2*micro ≤ mass B := by
    linarith [hB.2.1]
  have hvhi : mass B ≤ M.q-γ-mass V+lossE H l+2*micro := hB.2.2.1
  have hex := SAudit.actual_excess (σ := attainedSigma M γ V B)
    (h := attainedH M γ V B) hc hV.2.1 hV.2.2.1 hs0
    (by norm_num [micro] at hvlo ⊢; linarith [hvlo])
    (by norm_num [micro] at hvhi ⊢; linarith [hvhi]) rfl rfl
  have hcont := SAudit.continuous (σ := attainedSigma M γ V B)
    (h := attainedH M γ V B) (v := attainedJoint dual B) hc hqum
    (by linarith [hex.2.1]) (le_of_eq rfl) (by unfold attainedJoint; linarith [hex.2.2.2])
  have hsize := SAudit.witness_size hcont.2.2.1 hcont.2.2.2.1
  change 0.30 ≤ thirdAim M γ dual V B ∧
    0.091602 ≤ γ-attainedSigma M γ V B-thirdAim M γ dual V B at hsize
  have hRsigma : mass ((M.root \ V) \ B) = γ-attainedSigma M γ V B := by
    rw [hRmass]
    unfold attainedSigma
    ring
  have hu : 0.30 ≤ thirdAim M γ dual V B := hsize.1
  have hur : thirdAim M γ dual V B+0.09150 ≤ mass ((M.root \ V) \ B) := by
    rw [hRsigma]
    linarith [hsize.2]
  have hthird : A ≤ mass ((M.root \ V) \ B)+lossF H l := by
    rw [hRsigma]
    have hγ' := hc.gl
    have hσ' := hex.2.1
    have he' := hc.eu
    have hA' := hA
    have hlu := hc.lu
    norm_num [micro] at hγ' hσ' he' hA' ⊢
    unfold lossF
    norm_num [micro]
    linarith
  have hwF : H ≤ mass M.root+lossF H l := by
    have hq := hqlm
    unfold lossF
    norm_num [micro] at *
    linarith
  obtain ⟨C, hC, hClo, hChi⟩ := Reserved.third_divisor hw hV hB
    (lossE_le_lossF H l hg) hwF hthird hu hur
  exact ⟨⟨V, B, C, hthin, hV, hB, hC, hClo, hChi⟩⟩

noncomputable def commonSSelection (M : Physical) {H A a u I l γ : ℝ} (dual : Bool)
    (hg : MicroGap H l) (hl : 0.515 ≤ l) (hlH : l ≤ H)
    (hql : l ≤ M.q) (hqu : M.q ≤ l+4*micro)
    (ho : RoughSchedule.ok H a u I) (hA : A ≤ a-0.00005) (hAcut : A ≤ 0.423)
    (hγ : a-0.000007 ≤ γ) (hγu : γ ≤ 0.5)
    (hwhich : if dual then 0.46 ≤ γ else γ ≤ 0.46)
    (hGate : Reserved.Gate M.root H A 0.000003) :
    SSelection M γ (lossD H l) (lossE H l) (lossF H l) dual :=
  Classical.choice (s_selection M dual hg hl hlH hql hqu ho hA hAcut hγ hγu hwhich hGate)

namespace SSelection

variable {M : Physical} {γ d e f : ℝ} {dual : Bool}

theorem period (S : SSelection M γ d e f dual) {H l a : ℝ}
    (hc : SAudit.Cell H l a γ d e f dual) (hql : l ≤ M.q) (hqu : M.q ≤ l+0.000004) :
    0.000002 ≤ attainedSigma M γ S.V S.B ∧
    attainedSigma M γ S.V S.B ≤ 0.011832 ∧
    0.000002 ≤ attainedJoint dual S.B-attainedH M γ S.V S.B ∧
    M.q ≤ 0.538654 ∧
    0.06 ≤ periodP M γ dual S.V S.B ∧
    periodC M γ dual S.V S.B +
      (mass S.C-periodP M γ dual S.V S.B)/2 ≤ -0.000001 ∧
    periodC M γ dual S.V S.B +
      (periodU M γ dual S.V S.B-3*mass S.C)/4 ≤ -0.000285 ∧
    periodC M γ dual S.V S.B +
      (periodU M γ dual S.V S.B-mass S.C)/4-periodP M γ dual S.V S.B/2 ≤ -0.0075 ∧
    0.000002 ≤ γ-attainedH M γ S.V S.B-attainedJoint dual S.B-mass S.C := by
  have hs0 : 0 ≤ mass S.V := sum_nonneg (fun p hp => M.root_nonneg p (S.V_sub hp))
  have hvlo : M.q-γ-mass S.V+0.000002 ≤ mass S.B := by
    have h := S.second.2.1
    norm_num [micro] at h ⊢
    linarith
  have hvhi : mass S.B ≤ M.q-γ-mass S.V+e+0.000002 := by
    have h := S.second.2.2.1
    norm_num [micro] at h ⊢
    exact h
  have hex := SAudit.actual_excess (σ := attainedSigma M γ S.V S.B)
    (h := attainedH M γ S.V S.B) hc S.first.2.1 S.first.2.2.1 hs0 hvlo hvhi rfl rfl
  have hcont := SAudit.continuous (σ := attainedSigma M γ S.V S.B)
    (h := attainedH M γ S.V S.B) (v := attainedJoint dual S.B) hc hqu
    (by linarith [hex.2.1]) (le_of_eq rfl) (by unfold attainedJoint; linarith [hex.2.2.2])
  have hP : 0.06 ≤ periodP M γ dual S.V S.B := by
    have hq : 0.515 ≤ M.q := hc.ll.trans hql
    have hγ := hc.gu
    have hh := hex.2.2.1
    have hs := hex.1
    unfold attainedSigma at hs
    unfold attainedH at hh
    unfold periodP periodU attainedH attainedSigma attainedJoint
    linarith
  have hσup : attainedSigma M γ S.V S.B ≤ 0.011832 := by
    have hs := hex.2.1
    have he := hc.eu
    have hH := hc.Hu
    have hl := hc.ll
    norm_num [micro] at hs he ⊢
    linarith
  have hqupper : M.q ≤ 0.538654 := by
    have hl := hc.lu
    have hH := hc.Hu
    linarith
  have hl := S.third_lower
  have hu := S.third_upper
  unfold thirdAim Reserved.thirdTarget at hl hu
  have hg1 := hcont.1
  have hg2 := hcont.2.1
  unfold SAudit.guardOne at hg1
  unfold SAudit.guardTwo at hg2
  have hmax := hu.trans (min_le_left _ _)
  refine ⟨hex.1, hσup, hex.2.2.1, hqupper, hP, ?_, ?_, ?_, ?_⟩
  · dsimp [periodC, periodP, periodU]
    rcases min_choice (γ-attainedH M γ S.V S.B-attainedJoint dual S.B-0.000002)
      (γ-attainedSigma M γ S.V S.B-0.09160-0.000002) with he | he
    all_goals rw [he] at hl
    all_goals linarith
  · dsimp [periodC, periodU]
    rcases min_choice (γ-attainedH M γ S.V S.B-attainedJoint dual S.B-0.000002)
      (γ-attainedSigma M γ S.V S.B-0.09160-0.000002) with he | he
    all_goals rw [he] at hl
    all_goals linarith
  · dsimp [periodC, periodP, periodU]
    rcases min_choice (γ-attainedH M γ S.V S.B-attainedJoint dual S.B-0.000002)
      (γ-attainedSigma M γ S.V S.B-0.09160-0.000002) with he | he
    all_goals rw [he] at hl
    all_goals linarith
  · norm_num [micro]
    linarith

end SSelection
end PrimeGap37.ExtT
