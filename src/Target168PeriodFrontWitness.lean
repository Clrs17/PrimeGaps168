import Target168PeriodFrontMargins
import Target168GateAuditReserved
import Target168RoughSchedule

/-! target168_periodfront_bilinear.md §1 and target168_periodfront_saudit.md §2.
Select the three actual disjoint sets before any square or frequency is chosen. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront.Bilinear
open SAudit PrimeGap37.MissingMacro PrimeGap37.MissingMacro.GateAudit

variable {Q V B : Root} {H A a u I γ d e f l : ℝ} {dual : Bool}

def secondTarget (Q V : Root) (γ e : ℝ) := mass Q-γ-mass V+e+0.000002

theorem pass_sets (w : Reserved.Window Q H A d e) (z : Cell H l a γ d e f dual)
    (hl : l ≤ mass Q) (hu : mass Q ≤ l+0.000004) :
    ∃ V B, Pass Q V (First dual (mass Q) γ) d ∧
      Pass (Q \ V) B (secondTarget Q V γ e) e := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := first_target z hl hu
  obtain ⟨V,hv⟩ := Reserved.first_pass w h1 h2
  have hvu := hv.2.2.1
  have hmass : mass (Q \ V)+mass V = mass Q := sum_sdiff hv.1
  have ht : 0 ≤ secondTarget Q V γ e := by unfold secondTarget; linarith
  have hs : 0.38 ≤ mass (Q \ V)-secondTarget Q V γ e := by unfold secondTarget; linarith
  obtain ⟨B,hb⟩ := Reserved.second_pass w hv ht (by linarith) hs
  exact ⟨V,B,hv,hb⟩

theorem reserve_actual (w : Reserved.Window Q H A d e) (z : Cell H l a γ d e f dual)
    (hl : l ≤ mass Q) (hu : mass Q ≤ l+0.000004)
    (hf : e ≤ f) (ha : A ≤ a-0.00005)
    (hv : Pass Q V (First dual (mass Q) γ) d)
    (hb : Pass (Q \ V) B (secondTarget Q V γ e) e) :
    ∃ C ⊆ ((Q \ V) \ B), Input (mass Q) γ (γ-mass ((Q \ V) \ B))
      (Joint dual (mass B)) (mass C) := by
  have hmV : mass (Q \ V)+mass V = mass Q := sum_sdiff hv.1
  have hmB : mass ((Q \ V) \ B)+mass B = mass (Q \ V) := sum_sdiff hb.1
  have hs0 : 0 ≤ mass V := sum_nonneg fun p hp => w.nonneg p (hv.1 hp)
  have hbb := hb.2.1
  have hbu := hb.2.2.1
  unfold secondTarget at hbb hbu
  let σ := γ-mass ((Q \ V) \ B)
  let h := 2*mass Q-1+σ
  let v := Joint dual (mass B)
  have hs : σ = mass V+mass B-mass Q+γ := by dsimp only [σ]; linarith
  obtain ⟨hs1,hs2,hv1,hv2⟩ := actual_excess (v₀:=mass B) (h:=h) z hv.2.1 hv.2.2.1
    hs0 (by linarith) hbu hs rfl
  have hv3 : v-h ≤ Excess dual d e := by dsimp only [v]; linarith
  obtain ⟨_,_,h1,h2,_⟩ := continuous z hu (σ:=σ) (v:=v) (h:=h)
    (by linarith) le_rfl (by linarith)
  obtain ⟨h3,h4⟩ := witness_size h1 h2
  have hp : A ≤ mass ((Q \ V) \ B)+f := by
    change γ-mass ((Q \ V) \ B) ≤ e+0.000002 at hs2
    linarith only [ha,z.gl,hs2,hf]
  have hur : reserved γ σ h v+0.09150 ≤ mass ((Q \ V) \ B) := by
    dsimp only [σ] at h4 ⊢
    linarith only [h4]
  obtain ⟨C,hc,hcl,hcu⟩ := Reserved.third_divisor w hv hb hf
    (by linarith only [hl,z.fv]) hp h3 hur
  exact ⟨C,hc,original z hl hu hs1 hs2 hv1 hv3 hcl hcu⟩

/-- The microcell width and the real gate imply parameters for the full period.
The three extracted sets depend solely on the original modulus and the cell. -/
theorem schedule_input (ho : RoughSchedule.ok H a u I)
    (w : Reserved.Window Q H A d e)
    (hl : 0.515 ≤ l) (hl' : l ≤ H) (hlq : l ≤ mass Q) (huq : mass Q ≤ l+0.000004)
    (hg : a-0.000007 ≤ γ) (hg' : γ ≤ 0.5)
    (hw : if dual then 0.46 ≤ γ else γ ≤ 0.46)
    (hd : d ≤ (H-l)/3+0.000004) (he : e ≤ (H-l)/2+0.000004)
    (hf : e ≤ H-l+0.000003) (ha : A ≤ a-0.00005) :
    ∃ V B C, Pass Q V (First dual (mass Q) γ) d ∧
      Pass (Q \ V) B (secondTarget Q V γ e) e ∧ C ⊆ ((Q \ V) \ B) ∧
      Input (mass Q) γ (γ-mass ((Q \ V) \ B)) (Joint dual (mass B)) (mass C) := by
  have z := RoughSchedule.higher (f:=H-l+0.000003) ho dual hl hl' hg hg' hw
    w.d0 w.de hd he rfl
  obtain ⟨V,B,hv,hb⟩ := pass_sets w z hlq huq
  obtain ⟨C,hc,hi⟩ := reserve_actual w z hlq huq hf ha hv hb
  exact ⟨V,B,C,hv,hb,hc,hi⟩

theorem first_order (w : Reserved.Window Q H A d e) :
    ∀ p ∈ Q, p ≤ d+0.000001 + below Q p := by
  intro p hp
  linarith only [Reserved.first_thin w p hp]

#print axioms pass_sets
#print axioms reserve_actual
#print axioms schedule_input
#print axioms first_order
#print axioms RoughSchedule.higher
#print axioms Reserved.third_divisor
end PrimeGap37.PeriodFront.Bilinear
