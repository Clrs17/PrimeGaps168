import Target168PreHighReceipt
import Target168PreThreeScale
import Target168PreThreeCaps
import Target168PreThreeFibre
import Target168PreRowsProfile
import Target168PreRowsSYLabels
/-! Three unhit axes on the original mesh, frozen scalar c, all
Möbius signs. The enlarged window is charged separately at the two
endpoints. Only the stated primitive estimates are external. -/
open Finset Filter
open scoped Classical FourierTransform SchwartzMap
noncomputable section
namespace PrimeGap37.PreThree
open PreTV PreX PreDiv
set_option maxHeartbeats 2800000

open ExtT Helmert GateAuditFrozen RoughChoice PreU
open GateAuditCenter (Test)
open RoughSchedule (read)
open PrePoisson UnifiedError
open ExtV PreMoving PreSecond PreRegular PreShared
open RoughInner (wt)
variable {X j k : ℕ} {T : Test}

theorem cube_payment (hl : ExtY.Legal T j k) (i : Box.Owner)
    (hr : (actualRow T).1 ≤ 534000) (r e A : ℕ)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ) :
    ∀ᶠ X : ℕ in atTop, ∀ (ω : ExtY.Colour X (Mass.W H X) i) (a : ℕ),
    ExtY.Projects (root X) ω a →
    ∀ (l : ℝ) (Q : Finset ℕ) (R u v w : ℕ) (D : Finset ShortTag) (c : ℝ),
      Q.Nonempty → Q ⊆ middleModuli i j k X l → 0.499986 ≤ l →
      32 ≤ R → (R:ℝ) ≤ (Real.log X)^e → |c| ≤ (Real.log X)^r →
      D.Nonempty → (∀ z ∈ D, ∀ p ∈ z.1, p.Prime) →
      (∀ z ∈ D, 0 < shortN z ∧ liveLabel X R u v w (shortN z) ∧
        wt X (shortN z) ≤ read (actualRow T).2.2.1+micro) →
      (∀ m : ℝ, 0 ≤ m → m ≤ read (actualRow T).2.2.1+micro →
        SYPrimitive X 2 2 ((X:ℝ)^m) (litLoss X) (shortLabels D).card ∧
        ∀ d : ℕ, 0 < d → d ≤ X →
          SY828 (Icc 1 ⌊2*(X:ℝ)^m⌋₊) ((X:ℝ)^m) d (litLoss X)) →
      (∀ t : Triple, P t ≤ X^3 → PreSecond.CRT t a) →
      (∑ q ∈ Q, weight q * |discrepancy (Icc 1 (3*X)) (signedCube R u v w D c) q a|) ≤
        3*((X:ℝ)/(Real.log X)^A) := by
  obtain ⟨b,hb⟩ := PreCurve.curve_three e
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let J : ℕ := 10000000000
  filter_upwards [physical_payment hl i hr 3 (r+b*3) A J le_rfl
    (by norm_num : (0:ℝ)<8) hK hw hf hρ, full_l1 r, PreCurve.curve_X (J+2) 0 e, hb,
    PreProfile.profile b (by norm_num : (0:ℝ)<16),
    hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop 32] with
    X pay hsum hJ hB hpr hlogX hX
  intro ω a ha l Q R u v w D c hQ hq hl' hR hR' hc hD hp hd hsy hcrt
  have hr' : 1 ≤ R := by omega
  have hn : (shortLabels D).Nonempty := by
    obtain ⟨z,hz⟩ := hD
    exact ⟨⟨shortN z,(hd z hz).1⟩,(mem_shortLabels D _).mpr ⟨z,hz,rfl⟩⟩
  have hh : ∀ n ∈ shortLabels D, liveLabel X R u v w n.val ∧
      wt X n.val ≤ read (actualRow T).2.2.1+micro := by
    intro n h
    obtain ⟨z,hz,he⟩ := (mem_shortLabels D _).mp h
    rw [← he]
    exact (hd z hz).2
  obtain ⟨m,hm,hu,hN,hlo,hhi⟩ := actual_M (by omega : 2 ≤ X) hr' _ hn hh
  obtain ⟨hprim,hsel⟩ := hsy m hm hu
  have hfc : ∀ y ∈ ({realAxis hr' u,realAxis hr' v,realAxis hr' w} : Finset FreeAxis),
      ∀ d : ℕ, d ≤ 3 → SchwartzMap.seminorm ℝ d d (𝓕 y.F) ≤ Real.log X ^ b := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> exact hB _ R hr' hR'
  have hd' : ∀ n ∈ shortLabels D, ‖shortAlpha D c n‖ ≤ |c| * ExtH.tau n ^ 3 :=
    fun n _ => alpha_bound D c n hp
  have hft (t : ℝ) (d : ℕ) : ‖(realAxis hr' d).ft t‖ ≤ Real.log X ^ b :=
    (ft_max _ _).trans (hB d R hr' hR' 0 (by norm_num))
  refine pay ω a ha l m Q (Icc 1 (3*X)) (signedCube R u v w D c) (shortLabels D)
    (shortAlpha D c) (realAxis hr' u) (realAxis hr' v) (realAxis hr' w)
    ((Real.log X)^b) |c| hQ hq hl' hm hu ?_ (fun _ _ => as_ordered hr' D c
      (fun z hz => (hd z hz).1)) ?_ (hsum _ _ _ hc (fun n hn => (hN n hn).2) hd')
    (one_le_pow₀ hlogX) (abs_nonneg _) ?_ hN
    (fun t => ⟨hft t _,hft t _,hft t _⟩) hd' hlo hprim
    (PreRegular.selected_labels (fun n hn => (hN n hn).1) hsel) ?_ hcrt
  · exact fun n h _ h₁ _ h₂ _ h₃ => slab_support hR n.property (hh n h).1 h₁ h₂ h₃
  · intro y hy
    obtain ⟨h₁,h₂⟩ := centres hX hr' hm hhi y hy
    refine ⟨h₁,h₂,?_⟩
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> exact hJ _ R hr' hR'
  · rw [pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) _)
  exact fun _ hx _ => hpr hx hhi hfc

#print axioms cube_payment
end PrimeGap37.PreThree
end
