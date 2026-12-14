import Target168ExtTS

noncomputable section
open Finset
namespace PrimeGap37.ExtT
open MissingMacro
open MissingMacro.GateAudit
open MissingMacro.GateAudit.Reserved

def sixthE0 (H u s l : ℝ) : ℝ :=
  max ((H-l)/2+4*micro) (s+6*u/7+0.15-l+4*micro)
def sixthE2 (u s l : ℝ) : ℝ :=
  0.45750+min (6*u/7) (0.366-s)-l+4*micro
def sixthE (H u s l m : ℝ) : ℝ :=
  if 6*m/7 < 0.366-s then max (sixthE0 H u s l) (sixthE2 u s l) else sixthE0 H u s l

lemma sixthE0_le (H u s l m : ℝ) : sixthE0 H u s l ≤ sixthE H u s l m := by
  unfold sixthE
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma lossE_le_sixthE (H u s l m : ℝ) : lossE H l ≤ sixthE H u s l m := by
  have h := lossE_upper H l
  exact h.trans ((le_max_left _ _).trans (sixthE0_le H u s l m))

lemma sixthE_of_not_extra {H u s l m : ℝ} (h : ¬6*m/7 < 0.366-s) :
    sixthE H u s l m = sixthE0 H u s l := by simp [sixthE, h]

lemma sixthE_of_extra {H u s l m : ℝ} (h : 6*m/7 < 0.366-s) :
    sixthE H u s l m = max (sixthE0 H u s l) (sixthE2 u s l) := by simp [sixthE, h]

lemma sixthE_width {H u s l m : ℝ} :
    RoughContinuous.Width H u s l m (sixthE H u s l m) := by
  unfold RoughContinuous.Width
  by_cases h : 6*m/7 < 0.366-s
  · rcases le_total (sixthE2 u s l) (sixthE0 H u s l) with he | he
    · left
      rw [sixthE_of_extra h, max_eq_left he]
      unfold sixthE0
      norm_num [micro]
    · right
      refine ⟨?_, h.le⟩
      rw [sixthE_of_extra h, max_eq_right he]
      unfold sixthE2
      norm_num [micro]
  · left
    rw [sixthE_of_not_extra h]
    unfold sixthE0
    norm_num [micro]

structure SixthSelection (M : Physical) (H u s l m d : ℝ) where
  V : Root
  B : Root
  thin : Thin M.root d
  first : Pass M.root V s d
  second : Pass (M.root \ V) B (6*m/7) (sixthE H u s l m)

namespace SixthSelection

variable {M : Physical} {H u s l m d : ℝ}

lemma V_sub (S : SixthSelection M H u s l m d) : S.V ⊆ M.root := S.first.1
lemma B_sub (S : SixthSelection M H u s l m d) : S.B ⊆ M.root \ S.V := S.second.1
lemma B_sub_root (S : SixthSelection M H u s l m d) : S.B ⊆ M.root := S.B_sub.trans sdiff_subset
lemma disjoint_VB (S : SixthSelection M H u s l m d) : Disjoint S.V S.B := by
  rw [disjoint_left]
  intro y hyV hyB
  exact (mem_sdiff.mp (S.B_sub hyB)).2 hyV

lemma integer_product (S : SixthSelection M H u s l m d) :
    M.divisor S.V * M.divisor S.B * M.divisor (M.root \ (S.V ∪ S.B)) = M.Q :=
  M.divisor_two_compl S.V_sub S.B_sub_root S.disjoint_VB

end SixthSelection

theorem sixth_selection (M : Physical) {H A a u I l m s : ℝ}
    (hg : MicroGap H l) (hl : 0.499986 ≤ l)
    (hql : l ≤ M.q)
    (ho : RoughSchedule.ok H a u I) (hw : RoughContinuous.Shape H u s)
    (hA : A ≤ s+0.14999) (hAcut : A ≤ 0.423)
    (hm : 0 ≤ m) (hmu : m ≤ u+micro)
    (hGate : Reserved.Gate M.root H A 0.000003) :
    Nonempty (SixthSelection M H u s l m (lossD H l)) := by
  have hH : 0.524960 ≤ H := ho.1
  have hwin := window_of_gate M hg hl hql hH hAcut hGate
  have hqlm : l ≤ mass M.root := by rwa [Physical.mass_root]
  have hq : 0.499986 ≤ M.q := hl.trans hql
  have hav := RoughContinuous.available hw hq hmu
  obtain ⟨V, hV⟩ := Reserved.first_pass (s := s) hwin (by linarith [hw.sl])
    (by rw [Physical.mass_root]; linarith [hw.su])
  have hthin := Reserved.first_thin hwin
  have hmY : 6*m/7 ≤ 6*(u+micro)/7 := by
    have h := mul_le_mul_of_nonneg_left hmu (by norm_num : (0:ℝ) ≤ 6/7)
    nlinarith
  have hE0E := sixthE0_le H u s l m
  have hsecond : s+6*u/7+0.15-l+4*micro ≤ sixthE0 H u s l := le_max_right _ _
  have hex : s+6*m/7+0.15 ≤ M.q+sixthE H u s l m := by
    have h := micro_pos
    linarith
  have hex' : 6*m/7 < 0.366-s →
      0.45750+6*m/7 ≤ M.q+sixthE H u s l m := by
    intro hextra
    have hE2 : sixthE2 u s l ≤ sixthE H u s l m := by
      rw [sixthE_of_extra hextra]
      exact le_max_right _ _
    have hm' := hmY
    have hmin := min_choice (6*u/7) (0.366-s)
    have h := micro_pos
    unfold sixthE2 at hE2
    rcases hmin with hm' | hm'
    all_goals rw [hm'] at hE2
    all_goals linarith
  have hexm : s+6*m/7+0.15 ≤ mass M.root+sixthE H u s l m := by
    rw [Physical.mass_root]
    exact hex
  have hexm' : 6*m/7 < 0.366-s →
      0.45750+6*m/7 ≤ mass M.root+sixthE H u s l m := by
    rw [Physical.mass_root]
    exact hex'
  obtain ⟨B, hB⟩ := Reserved.sixth_second hwin hV hw.sl hA hm
    (by rw [Physical.mass_root]; exact hav.le)
    (lossE_le_sixthE H u s l m) hexm hexm'
  exact ⟨⟨V, B, hthin, hV, hB⟩⟩

theorem sixth_peeled_integer (M : Physical) {H A a u I l m s : ℝ}
    (hg : MicroGap H l) (hl : 0.499986 ≤ l)
    (hql : l ≤ M.q)
    (ho : RoughSchedule.ok H a u I) (hw : RoughContinuous.Shape H u s)
    (hA : A ≤ s+0.14999) (hAcut : A ≤ 0.423)
    (hm : 0 ≤ m) (hmu : m ≤ u+micro)
    (hGate : Reserved.Gate M.root H A 0.000003)
    (P P' : Root) (hp : ∀ p ∈ P, 0 ≤ p) (hp' : ∀ p ∈ P', 0 ≤ p) :
    ∃ V B, V ⊆ M.root ∧ B ⊆ M.root \ V ∧
      s-lossD H l-mass P ≤ mass V ∧ mass V ≤ s ∧
      6*m/7-sixthE H u s l m-mass P' ≤ mass B ∧ mass B ≤ 6*m/7 ∧
      Nat.Coprime (M.divisor V) (M.divisor B) ∧
      M.divisor V * M.divisor B * M.divisor (M.root \ (V ∪ B)) = M.Q ∧
      mass V = Real.log (M.divisor V) / Real.log M.x ∧
      mass B = Real.log (M.divisor B) / Real.log M.x := by
  have hH : 0.524960 ≤ H := ho.1
  have hwin := window_of_gate M hg hl hql hH hAcut hGate
  have hq : 0.499986 ≤ M.q := hl.trans hql
  have hav := RoughContinuous.available hw hq hmu
  have hmY : 6*m/7 ≤ 6*(u+micro)/7 := by
    have h := mul_le_mul_of_nonneg_left hmu (by norm_num : (0:ℝ) ≤ 6/7)
    nlinarith
  have hE0E := sixthE0_le H u s l m
  have hsecond : s+6*u/7+0.15-l+4*micro ≤ sixthE0 H u s l := le_max_right _ _
  have hex : s+6*m/7+0.15 ≤ M.q+sixthE H u s l m := by
    have h := micro_pos
    linarith
  have hex' : 6*m/7 < 0.366-s →
      0.45750+6*m/7 ≤ M.q+sixthE H u s l m := by
    intro hextra
    have hE2 : sixthE2 u s l ≤ sixthE H u s l m := by
      rw [sixthE_of_extra hextra]
      exact le_max_right _ _
    have hmin := min_choice (6*u/7) (0.366-s)
    have h := micro_pos
    unfold sixthE2 at hE2
    rcases hmin with hm' | hm'
    all_goals rw [hm'] at hE2
    all_goals linarith
  have hexm : s+6*m/7+0.15 ≤ mass M.root+sixthE H u s l m := by
    rw [Physical.mass_root]
    exact hex
  have hexm' : 6*m/7 < 0.366-s →
      0.45750+6*m/7 ≤ mass M.root+sixthE H u s l m := by
    rw [Physical.mass_root]
    exact hex'
  obtain ⟨V, hVsub, hVlo, hVhi, B, hBsub, hBlo, hBhi⟩ :=
    Reserved.sixth_peeled hwin hw.sl hA hm
      (by rw [Physical.mass_root]; exact hav.le)
      (lossE_le_sixthE H u s l m) hexm hexm' P P' hp hp'
  let V0 := V \ P
  let B0 := B \ P'
  have hV0 : V0 ⊆ M.root := sdiff_subset.trans hVsub
  have hB0 : B0 ⊆ M.root \ V0 := by
    intro y hy
    have hyB := (mem_sdiff.mp hy).1
    have hyr := hBsub hyB
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · exact (mem_sdiff.mp hyr).1
    · intro hyV
      exact (mem_sdiff.mp hyr).2 (sdiff_subset hyV)
  have hdis : Disjoint V0 B0 := by
    rw [disjoint_left]
    intro y hyV hyB
    exact (mem_sdiff.mp (hB0 hyB)).2 hyV
  exact ⟨V0, B0, hV0, hB0, hVlo, hVhi, hBlo, hBhi,
    M.coprime_divisor hdis, M.divisor_two_compl hV0 (hB0.trans sdiff_subset) hdis,
    M.mass_of_subset hV0, M.mass_of_subset (hB0.trans sdiff_subset)⟩

noncomputable def commonSixthSelection (M : Physical) {H A a u I l m s : ℝ}
    (hg : MicroGap H l) (hl : 0.499986 ≤ l)
    (hql : l ≤ M.q)
    (ho : RoughSchedule.ok H a u I) (hw : RoughContinuous.Shape H u s)
    (hA : A ≤ s+0.14999) (hAcut : A ≤ 0.423)
    (hm : 0 ≤ m) (hmu : m ≤ u+micro)
    (hGate : Reserved.Gate M.root H A 0.000003) :
    SixthSelection M H u s l m (lossD H l) :=
  Classical.choice (sixth_selection M hg hl hql ho hw hA hAcut hm hmu hGate)

theorem sixth_row_selection (M : Physical) (r : RoughSchedule.Row)
    (hr : r ∈ RoughSchedule.grid) (hrow : r.1 ≤ 534000)
    {A l m : ℝ}
    (hg : MicroGap (RoughSchedule.read r.1) l) (hl : 0.499986 ≤ l)
    (hql : l ≤ M.q)
    (hA : A ≤ RoughSchedule.read r.2.2.2.2+0.14999) (hAcut : A ≤ 0.423)
    (hm : 0 ≤ m) (hmu : m ≤ RoughSchedule.read r.2.2.1+micro)
    (hGate : Reserved.Gate M.root (RoughSchedule.read r.1) A 0.000003) :
    Nonempty (SixthSelection M (RoughSchedule.read r.1) (RoughSchedule.read r.2.2.1)
      (RoughSchedule.read r.2.2.2.2) l m (lossD (RoughSchedule.read r.1) l)) :=
  sixth_selection M hg hl hql (RoughSchedule.valid_grid r hr)
    (RoughSchedule.sixth_shape r hr hrow) hA hAcut hm hmu hGate

def clipReading (s d v : ℝ) : ℝ := max (s-d) (min s v)

namespace SixthSelection

variable {M : Physical} {H u s l m d : ℝ}

def peeledV (S : SixthSelection M H u s l m d) (P : Root) : Root := S.V \ P
def peeledB (S : SixthSelection M H u s l m d) (P' : Root) : Root := S.B \ P'
def peeledR (S : SixthSelection M H u s l m d) (P P' : Root) : Root :=
  M.root \ (S.peeledV P ∪ S.peeledB P')

lemma peeledV_sub (S : SixthSelection M H u s l m d) (P : Root) : S.peeledV P ⊆ M.root :=
  sdiff_subset.trans S.V_sub
lemma peeledB_sub (S : SixthSelection M H u s l m d) (P' : Root) : S.peeledB P' ⊆ M.root :=
  sdiff_subset.trans S.B_sub_root
lemma peeledR_sub (S : SixthSelection M H u s l m d) (P P' : Root) : S.peeledR P P' ⊆ M.root :=
  sdiff_subset

lemma peeled_disjoint (S : SixthSelection M H u s l m d) (P P' : Root) :
    Disjoint (S.peeledV P) (S.peeledB P') := by
  rw [disjoint_left]
  intro y hyV hyB
  exact disjoint_left.mp S.disjoint_VB (mem_sdiff.mp hyV).1 (mem_sdiff.mp hyB).1

lemma peeled_integer_product (S : SixthSelection M H u s l m d) (P P' : Root) :
    M.divisor (S.peeledV P) * M.divisor (S.peeledB P') * M.divisor (S.peeledR P P') = M.Q :=
  M.divisor_two_compl (S.peeledV_sub P) (S.peeledB_sub P') (S.peeled_disjoint P P')

lemma peeled_coprime (S : SixthSelection M H u s l m d) (P P' : Root) :
    Nat.Coprime (M.divisor (S.peeledV P)) (M.divisor (S.peeledB P')) :=
  M.coprime_divisor (S.peeled_disjoint P P')

lemma peeled_readings (S : SixthSelection M H u s l m d) (P P' : Root) :
    mass (S.peeledV P) = Real.log (M.divisor (S.peeledV P)) / Real.log M.x ∧
    mass (S.peeledB P') = Real.log (M.divisor (S.peeledB P')) / Real.log M.x ∧
    mass (S.peeledR P P') = Real.log (M.divisor (S.peeledR P P')) / Real.log M.x :=
  ⟨M.mass_of_subset (S.peeledV_sub P), M.mass_of_subset (S.peeledB_sub P'),
    M.mass_of_subset (S.peeledR_sub P P')⟩

lemma peeled_losses (S : SixthSelection M H u s l m d) (P P' : Root)
    (hp : ∀ p ∈ P, 0 ≤ p) (hp' : ∀ p ∈ P', 0 ≤ p) :
    s-d-mass P ≤ mass (S.peeledV P) ∧ mass (S.peeledV P) ≤ s ∧
    6*m/7-sixthE H u s l m-mass P' ≤ mass (S.peeledB P') ∧
    mass (S.peeledB P') ≤ 6*m/7 := by
  have hV := remove_divisors (fun p h' => M.root_nonneg p (S.V_sub h')) hp
    S.first.2.1 S.first.2.2.1
  have hB := remove_divisors (fun p h' => M.root_nonneg p (S.B_sub_root h')) hp'
    S.second.2.1 S.second.2.2.1
  exact ⟨hV.1, hV.2, hB.1, hB.2⟩

lemma clip_bounds (S : SixthSelection M H u s l m d) (P : Root) (hd : 0 ≤ d) :
    s-d ≤ clipReading s d (mass (S.peeledV P)) ∧
    clipReading s d (mass (S.peeledV P)) ≤ s := by
  unfold clipReading
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma relaxed (hw : RoughContinuous.Shape H u s)
    (hlH : l ≤ H) : RoughContinuous.Relaxed H s l m (sixthE H u s l m) :=
  RoughContinuous.actual_width hw hlH sixthE_width

lemma power (S : SixthSelection M H u s l m d) (P : Root)
    (hw : RoughContinuous.Shape H u s) (hlH : l ≤ H) (hd0 : 0 ≤ d)
    (hd : d ≤ (H-l)/3+4*micro)
    (hqu : M.q ≤ l+0.000004) (hm : m ≤ u+micro)
    {power : ℝ} (hp : SwitchSixthAudit.SwitchPower M.q m
      (clipReading s d (mass (S.peeledV P))) (sixthE H u s l m) s power) :
    power ≤ -0.000025 := by
  have hc := S.clip_bounds P hd0
  apply RoughContinuous.actual_power hw hlH hqu hm hc.2
  · have h := hc.1
    norm_num [micro] at hd ⊢
    linarith
  · exact sixthE_width
  · exact hp

end SixthSelection
end PrimeGap37.ExtT
