import Target168PeriodFrontDyadic
import Target168PeriodFrontFourSides

/-! target168_periodfront_opening.md §4.  The assignment precedes all choices
of comparison unit, phase and Fourier frequency.  W denotes the tiny prime product. -/
noncomputable section
open Finset PrimeGap186
open scoped SchwartzMap
namespace PrimeGap37.PeriodFront.Opening
open Bilinear SAudit PrimeGap37.MissingMacro PrimeGap37.MissingMacro.GateAudit

def assigned (x W : ℕ) (γ : ℝ) (dual : Bool) (m : ℕ) (p : ℕ × ℕ) : Prop :=
  m=p.1*p.2 ∧ p.1.Coprime p.2 ∧ p.1.Coprime W ∧
  ∃ r q v D : ℕ, m=r*q ∧ v∣q ∧ D∣r ∧
    p.1=q/(q.gcd W) ∧ p.2=r*(q.gcd W) ∧
    logAt x (q.gcd W) ≤ drift ∧ v/(v.gcd (q.gcd W))∣p.1 ∧ D∣p.2 ∧
    Input (logAt x m) γ (γ-logAt x r) (Joint dual (logAt x v)) (logAt x D)

variable {x W r q m v D : ℕ} {H A a u I γ d e l : ℝ} {dual : Bool}
  {U T : Finset ℕ} {F : ℕ → ℕ × ℕ}

theorem strip_integer (hx : 1<x) (hm : Squarefree m) (hw : logAt x (m.gcd W) ≤ drift)
    (h : m=r*q) (hv : v∣q) (hd : D∣r)
    (hi : Input (logAt x m) γ (γ-logAt x r) (Joint dual (logAt x v)) (logAt x D)) :
    assigned x W γ dual m (q/(q.gcd W), r*(q.gcd W)) := by
  let z := q.gcd W
  have hq : Squarefree q := (show Squarefree (r*q) from h ▸ hm).of_mul_right
  have hz : z∣q := Nat.gcd_dvd_left _ _
  have hz' : z∣m.gcd W := Nat.dvd_gcd
    (dvd_trans hz (by rw [h]; exact dvd_mul_left _ _)) (Nat.gcd_dvd_right _ _)
  have hp := Nat.pos_of_dvd_of_pos hz (Nat.pos_of_ne_zero hq.ne_zero)
  have hsmall := (logAt_mono hx hp (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left W (Nat.pos_of_ne_zero hm.ne_zero)) hz')).trans hw
  have he : m=q/z*(r*z) := by rw [h,mul_left_comm,Nat.div_mul_cancel hz]
  have hcop := Nat.coprime_of_squarefree_mul (show Squarefree (q/z*(r*z)) from he ▸ hm)
  have hc : (q/z).Coprime W := by
    apply Nat.dvd_one.mp
    rw [← hcop.coprime_mul_left_right.gcd_eq_one]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd hz))
        (Nat.gcd_dvd_right _ _))
  obtain ⟨hd',hv',_⟩ := moving_piece hq hv hz hd
  exact ⟨he,hcop,hc,r,q,v,D,h,hv,hd,rfl,rfl,hsmall,hv',hd',hi⟩

theorem assign_schedule (hx : 1<x) (ho : RoughSchedule.ok H a u I)
    (hl : 0.515 ≤ l) (hl' : l ≤ H) (hg : a-0.000007 ≤ γ) (hg' : γ ≤ 0.5)
    (hw : if dual then 0.46 ≤ γ else γ ≤ 0.46)
    (hd : d ≤ (H-l)/3+0.000004) (he : e ≤ (H-l)/2+0.000004)
    (hf : e ≤ H-l+0.000003) (ha : A ≤ a-0.00005)
    (hU : ∀ m ∈ U, Squarefree m ∧ logAt x (m.gcd W) ≤ drift ∧
      Reserved.Window (marks x m) H A d e ∧ l ≤ logAt x m ∧ logAt x m ≤ l+0.000004) :
    ∃ F : ℕ → ℕ × ℕ, ∀ m ∈ U, assigned x W γ dual m (F m) := by
  have hex : ∀ m, ∃ p, m ∈ U → assigned x W γ dual m p := by
    intro m
    by_cases hm : m ∈ U
    · obtain ⟨hs,hsmall,g,hlo,hhi⟩ := hU m hm
      obtain ⟨r,q,v,D,heq,_,hv,hD,hi⟩ :=
        schedule_integer hx hs ho g hl hl' hlo hhi hg hg' hw hd he hf ha
      exact ⟨_,fun _ => strip_integer hx hs hsmall heq hv hD hi⟩
    · exact ⟨(0,0),fun h => False.elim (hm h)⟩
  choose F hF using hex
  exact ⟨F,hF⟩

theorem assigned_injective (hf : ∀ m ∈ U, assigned x W γ dual m (F m)) :
    Set.InjOn F U := by
  intro m hm n hn he
  rw [(hf m hm).1,(hf n hn).1,he]

theorem selected_series {G a₀ : ℕ} (hG : 0<G) (ha : a₀.Coprime G)
    (hU : ∀ m ∈ U, assigned x W γ dual m (F m)) (ht : T ⊆ U) (hd : ∀ m ∈ T, m∣G)
    {M : ℝ} {ψ : 𝓢(ℝ,ℂ)} {sm : Finset ℕ} {w : ℕ → ℝ}
    (hM : 0<M) (hc : HasCompactSupport ψ) (hs : sampled sm w M ψ)
    (α β : ℕ →₀ ℂ) (hm : α.support ⊆ sm) (hw : ∀ m ∈ sm, 0 ≤ w m)
    (hw' : ∀ m ∈ α.support, 1 ≤ w m) :
    ∃ b ∈ primitiveResidues G, ∃ z : ℕ × ℕ → ℂ,
      (∀ p ∈ T.image F, ‖z p‖ = 1) ∧
      Summable (fun h => contrast (spectrum (T.image F) β z M ψ a₀ h) a₀ b) ∧
      (∑ m ∈ T, ‖fullDiscrepancy (finiteConvolution α β) m a₀‖) ≤
        centre α β (T.image F) a₀ +
        Real.sqrt ((((T.image F).image Prod.snd).card:ℝ) * (∑ m ∈ α.support, ‖α m‖ ^ 2) *
          (∑' h, contrast (spectrum (T.image F) β z M ψ a₀ h) a₀ b).re) := by
  have hS : ∀ p ∈ T.image F, p.1.Coprime p.2 ∧ p.1*p.2 ∣ G := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
    exact ⟨(hU m (ht hm)).2.1,by rw [← (hU m (ht hm)).1]; exact hd m hm⟩
  obtain ⟨b,hb,z,hz,hsum,h⟩ := opening_series hG ha hS hM hc hs α β hm hw hw'
  refine ⟨b,hb,z,hz,hsum,le_trans (le_of_eq ?_) h⟩
  rw [sum_image ((assigned_injective hU).mono (coe_subset.mpr ht))]
  refine sum_congr rfl fun m hm' => ?_
  rw [← (hU m (ht hm')).1]

#print axioms strip_integer
#print axioms assign_schedule
#print axioms assigned_injective
#print axioms selected_series
end PrimeGap37.PeriodFront.Opening

