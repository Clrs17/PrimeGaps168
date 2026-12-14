import Target168PreRowsRowBound
/-! One physical sign shell with actual T selectors. The packet fixes
the reference sizes. Different samples may come from different original
moduli; only the common radix x, parameters, b and g are used for 8.28. -/
noncomputable section
open Finset
namespace PrimeGap37.PreMoving
open PreRows PreRegular PreShared ExtT ExtV PreTV
variable {N D : ℕ} {ι : Type*} {H u s l m R L T B P Q : ℝ}
  {Y : Physical} (S : SixthSelection Y H u s l m (lossD H l)) (a : Packet)
set_option maxHeartbeats 3600000

def gNat : ℕ+ := ⟨Leg.g S a.h a.partner,Leg.g_pos _ _ _⟩

def lifted (z : ActualSample S a) : Prop :=
  ∃ (Z : Physical) (F : SixthSelection Z H u s l m (lossD H l))
    (h : Fourier) (r : ℕ+), Z.x = Y.x ∧ h.b Z = a.h.b Y ∧
    Leg.g F h r = Leg.g S a.h a.partner ∧ Leg.U F h r = z.u.val

theorem supply (z : ActualSample S a) (hz : lifted S a z) (hg : MicroGap H l) (hm : 0 ≤ m) :
    ∃ d, available ((Y.x:ℝ)^m)
      ((a.h.b Y:ℝ)*(Leg.g S a.h a.partner:ℝ)*(Y.x:ℝ)^(sixthE H u s l m)*
        ((Y.x:ℝ)^m)^(-(6:ℝ)/7)) (f z) (modulus z) d := by
  obtain ⟨Z,F,h,r,hx,hb,hg',hu⟩ := hz
  have h := tv_available F h r z hu hg' (congrArg Nat.cast hb) hm (second_nonneg hg u s m)
  rwa [hx] at h

variable {I : Finset ι} {σ : ι → ActualSample S a}
  {ρ : ∀ i, UnitAt (modulus (σ i))} {τ : ∀ i, UnitAt (modulus (reverse (σ i)))}
  {j : Coherent} {α : ℕ → ℂ} {n : Fin N → ℕ}

abbrev AtScale (I : Finset ι) (σ : ι → ActualSample S a)
    (ρ : ∀ i, UnitAt (modulus (σ i))) (τ : ∀ i, UnitAt (modulus (reverse (σ i))))
    (j : Coherent) (α : ℕ → ℂ) (n : Fin N → ℕ) (R L T B P Q : ℝ) (D : ℕ) :=
  Inputs I σ ρ τ j α n ((Y.x:ℝ)^vExp S a) ((Y.x:ℝ)^uExp S a)
    (Czero S a) ((Y.x:ℝ)^wExp S a) ((Y.x:ℝ)^m) Y.x R L T B P Q D

theorem single_global (A : AtScale S a I σ ρ τ j α n R L T B P Q D)
    (h : ∀ i ∈ I, lifted S a (σ i)) (hg : MicroGap H l) (hm : 0 ≤ m) :
    TVGlobal S a I σ (first (a.h.b Y) (gNat S a).val α n σ ρ)
      (second (a.h.b Y) α n σ τ) (sharedL (gNat S a) (Leg.e S a.h a.partner a.c) j n)
      (constants L T P Q ((Y.x:ℝ)^m) D A.hL) (cap S a) := by
  obtain ⟨hv,_,hw,he,hes,_⟩ := tv_scales S a
  have hx := base_pos Y
  have hb : (Y.x:ℝ)^(datum S a).B = a.h.b Y := index_rpow Y (a.h.b_pos Y)
  have hG : (Y.x:ℝ)^(datum S a).G = Leg.g S a.h a.partner := index_rpow Y (Leg.g_pos _ _ _)
  have hW : (Y.x:ℝ)^wExp S a = (Leg.g S a.h a.partner:ℝ)*(Y.x:ℝ)^vExp S a := by
    rw [hw,hv,Leg.w,Nat.cast_mul,mul_comm]
  have hc : 0 < Czero S a := div_pos a.Cpos (Real.rpow_pos_of_pos hx _)
  have hC : a.C = (Leg.e S a.h a.partner a.c:ℝ)*Czero S a := by
    rw [← he,Czero,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne']
  have hM := Real.one_le_rpow (base_gt_one Y).le hm
  dsimp only [TVGlobal,cap,hRatio]
  rw [he,hes,hb,hG]
  exact rows_bound (G := gNat S a) A (Leg.e_pos S a.h a.partner a.c) (a.h.b_pos Y) hC
    (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hx _) hc
    hM hW (Real.rpow_pos_of_pos hx _) (fun i hi => supply S a _ (h i hi) hg hm)

theorem single_paid (A : AtScale S a I σ ρ τ j α n R L T B P Q D)
    (h : ∀ i ∈ I, lifted S a (σ i)) (hg : MicroGap H l) (hm : 0 ≤ m)
    (hq : Y.q ≤ l+0.000004) (hu : m ≤ u+micro) (hw : RoughContinuous.Shape H u s)
    {η : ℝ} (hη : 0 < η)
    (hx0 : (Real.sqrt (2*2*loss (eight (constants L T P Q ((Y.x:ℝ)^m) D A.hL))) *
      2^(1/12:ℝ))^(1/η) ≤ Y.x) :
    shellContribution S a I σ (first (a.h.b Y) (gNat S a).val α n σ ρ)
      (second (a.h.b Y) α n σ τ) (sharedL (gNat S a) (Leg.e S a.h a.partner a.c) j n) ≤
      (Y.x:ℝ)^(-saving - RoughPeel.paid (datum S a).A (datum S a).B (datum S a).P
        (datum S a).G (datum S a).E (datum S a).Es (datum S a).z + η) := by
  have h' : TVRanges S a I σ 2 2 := ⟨by norm_num,by norm_num,
    fun i hi => (A.shell.win i hi).s,fun i hi => (A.shell.win i hi).u,
    fun i hi => (A.shell.win i hi).v⟩
  exact sectors_paid S a I σ _ _ _ _ 2 2 (single_global S a A h hg hm) h' hη hx0 hg hq hu hw

end PrimeGap37.PreMoving
end
