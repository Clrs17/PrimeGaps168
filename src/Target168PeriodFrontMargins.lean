import Target168PeriodFrontPeeling

/-! target168_periodfront_bilinear.md §§1–2, 5–6.
The full physical period, three costs and the dyadic and smooth cutoffs. -/
noncomputable section
namespace PrimeGap37.PeriodFront.Bilinear
open SAudit

def period (t γ σ v : ℝ) := 2*t-γ+σ+v

def three (t γ σ v b : ℝ) : Prop :=
  let h := 2*t-1+σ
  let u := period t γ σ v
  let P := u+h+v-γ
  let C := u/2+h+v-γ
  C+(b-P)/2 ≤ -0.000001 ∧
  C+(u-3*b)/4 ≤ -0.000285 ∧ C+(u-b)/4-P/2 ≤ -0.0075

structure Input (t γ σ v b : ℝ) : Prop where
  tl : 0.515 ≤ t
  tu : t ≤ 0.538654
  gl : 0.399993 ≤ γ
  gu : γ ≤ 0.5
  sl : 0.000002 ≤ σ
  su : σ ≤ 0.011832
  vh : 0.000002 ≤ v-(2*t-1+σ)
  bl : 0 ≤ b
  powers : three t γ σ v b

variable {H l a γ d e f t σ v b : ℝ} {dual : Bool}

theorem original (hc : Cell H l a γ d e f dual)
    (hql : l ≤ t) (hqu : t ≤ l+0.000004)
    (hs : 0.000002 ≤ σ) (hs' : σ ≤ e+0.000002)
    (hv : 0.000002 ≤ v-(2*t-1+σ)) (hv' : v-(2*t-1+σ) ≤ Excess dual d e)
    (hl : reserved γ σ (2*t-1+σ) v-f ≤ b) (hu : b ≤ reserved γ σ (2*t-1+σ) v) :
    Input t γ σ v b := by
  obtain ⟨h1,h2,h3,h4,_⟩ := continuous hc hqu (σ:=σ) (h:=2*t-1+σ) (v:=v)
    (by linarith) le_rfl (by linarith)
  have hw := (witness_size h3 h4).1
  have hp : 0.06 ≤ (2*t-γ+σ+v)+(2*t-1+σ)+v-γ := by linarith only [hc.ll,hql,hc.gu,hs,hv]
  exact ⟨hc.ll.trans hql,by linarith only [hc.Hu,hc.lu,hqu],
    by linarith only [hc.al,hc.gl],hc.gu,hs,by linarith only [hc.Hu,hc.ll,hc.eu,hs'],hv,
    by linarith only [hc.Hu,hc.ll,hc.fv,hw,hl],Window.all_three_powers h1 h2 hl hu hp⟩

theorem separation (z : Input t γ σ v b) :
    0.000002 ≤ γ-(2*t-1+σ)-v-b ∧
    0.06 ≤ period t γ σ v+(2*t-1+σ)+v-γ := by
  have hp := z.powers
  unfold three period at hp
  dsimp only at hp
  unfold period
  exact ⟨by linarith only [hp.1],by linarith only [z.tl,z.gu,z.sl,z.vh]⟩

def drift : ℝ := 0.0000000001

structure Box (t σ v b t' σ' v' b' : ℝ) : Prop where
  dt : |t'-t| ≤ 2*drift
  ds : |σ'-σ| ≤ 2*drift
  dv : |v'-v| ≤ 4*drift
  db : |b'-b| ≤ drift
  bp : 0 ≤ b'

variable {t' σ' v' b' : ℝ}

theorem shifted (z : Input t γ σ v b) (w : Box t σ v b t' σ' v' b') :
    let h' := 2*t'-1+σ'
    0.000002-10*drift ≤ v'-h' ∧
    0.000002-11*drift ≤ γ-h'-v'-b' ∧
    0.000002-2*drift ≤ σ' ∧
    γ-σ' ≤ 0.5-0.000001 ∧ t'-γ+σ' ≤ γ-0.23 ∧
    2*t'-γ+σ' ≤ 0.70 ∧ 3*h' < t'-0.20 ∧ period t' γ σ' v' ≤ 1 := by
  obtain ⟨ht1,ht2⟩ := abs_le.mp w.dt
  obtain ⟨hs1,hs2⟩ := abs_le.mp w.ds
  obtain ⟨hv1,hv2⟩ := abs_le.mp w.dv
  obtain ⟨_,hb2⟩ := abs_le.mp w.db
  have hb := w.bp
  have hd := (separation z).1
  rcases z with ⟨_,htu,hgl,hgu,hsl,hsu,hvh,_,_⟩
  dsimp only
  unfold period
  unfold drift at *
  repeat' apply And.intro
  all_goals linarith

theorem shifted_three (z : Input t γ σ v b) (w : Box t σ v b t' σ' v' b') :
    let h' := 2*t'-1+σ'
    let u' := period t' γ σ' v'
    let P' := u'+h'+v'-γ
    let C' := u'/2+h'+v'-γ
    C'+(b'-P')/2 ≤ -0.000001+26*drift ∧
    C'+(u'-3*b')/4 ≤ -0.000285+19*drift ∧
    C'+(u'-b')/4-P'/2 ≤ -0.0075+28*drift := by
  obtain ⟨ht1,ht2⟩ := abs_le.mp w.dt
  obtain ⟨hs1,hs2⟩ := abs_le.mp w.ds
  obtain ⟨hv1,hv2⟩ := abs_le.mp w.dv
  obtain ⟨hb1,hb2⟩ := abs_le.mp w.db
  have hp := z.powers
  unfold three period at hp
  dsimp only at hp ⊢
  unfold period
  unfold drift at *
  repeat' apply And.intro
  all_goals linarith

theorem all_costs (z : Input t γ σ v b) (w : Box t σ v b t' σ' v' b') :
    let h' := 2*t'-1+σ'
    let u' := period t' γ σ' v'
    let P' := u'+h'+v'-γ
    let C' := u'/2+h'+v'-γ
    let floor := -0.0000009
    drift+h'-v' < floor ∧ 3*drift+3*h'-t' < floor ∧
    2*drift < γ-h'-v'-b' ∧
    4*drift+C'+(b'-P')/2 < floor ∧
    4*drift+C'+(u'-3*b')/4 < floor ∧
    4*drift+C'+(u'-b')/4-P'/2 < floor := by
  have h1 := shifted z w
  have h2 := shifted_three z w
  dsimp only at h1 h2 ⊢
  unfold drift at *
  repeat' apply And.intro
  all_goals linarith

#print axioms original
#print axioms separation
#print axioms shifted
#print axioms shifted_three
#print axioms all_costs
end PrimeGap37.PeriodFront.Bilinear
