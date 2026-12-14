import Target168PreRowsInputs
/-! The physical-shell estimate: supply norms and all three sector
bounds to PreHit.rows_ready. No hypothesis on the integrated traces. -/
noncomputable section
open Finset
namespace PrimeGap37.PreMoving
open PreRows PreRegular PreShared PreHit PreW
variable {N e b D : ℕ} {ι : Type*} {V U C0 W M x R L T B P Q C δ : ℝ}
  {G : ℕ+} {I : Finset ι} {σ : ι → Sample G.val e}
  {ρ : ∀ i, UnitAt (modulus (σ i))}
  {τ : ∀ i, UnitAt (modulus (reverse (σ i)))}
  {j : Coherent} {α : ℕ → ℂ} {m : Fin N → ℕ}
set_option maxHeartbeats 3000000

theorem short_translated (h : Function.Injective m) (hs : ∀ i, 0 < m i ∧ (m i:ℝ) ≤ 2*M) :
    translated m 2 M := by
  refine ⟨h,0,fun i => ?_⟩
  rw [Int.cast_zero,zero_add]
  exact ⟨Nat.cast_nonneg _,(hs i).2⟩

abbrev first (b g : ℕ) (α : ℕ → ℂ) (m : Fin N → ℕ)
    (σ : ι → Sample g e) (ρ : ∀ i, UnitAt (modulus (σ i))) (i : ι) :=
  scaleX (diag b g α m (group (σ i))) (vector m σ ρ) i

variable (a : Inputs I σ ρ τ j α m V U C0 W M x R L T B P Q D)
include a

theorem shared_bound (he : 0 < e) (hM : 1 ≤ M) (hW : W=G.val*V) :
    ∀ s ∈ shared I σ, let r := s.val*G.val/e
      meanCost G (sharedL G e j m) s ≤
        shellFee L T P Q M D * (e:ℝ)^5 * ((r:ℝ)^3*M^4 + (r:ℝ)^2*M^6) := by
  have hp (i : ι) (hi : i ∈ I) : ((σ i).s.val:ℝ)*G.val ≤ x^R := by
    apply le_trans _ a.hW
    rw [hW,mul_left_comm (2:ℝ),mul_comm ((σ i).s.val:ℝ)]
    exact mul_le_mul_of_nonneg_left (a.shell.win i hi).s (by positivity)
  intro s hs
  have h : ((9:ℝ)^6)^e.primeFactors.card*P ≤ shellFee L T P Q M D := by
    obtain ⟨i,hi,_⟩ := mem_image.mp hs
    have hb := a.hB
    have h' := prime_cost a.omega (σ i).sq (by rw [Nat.cast_mul]; exact hp i hi)
      (σ i).edvd (by norm_num : (1:ℝ) ≤ 9^6) (by unfold base; linarith)
    rw [mul_comm]
    exact le_max_of_le_right (le_max_of_le_left (mul_le_mul_of_nonneg_left h' a.hP))
  rw [shared_mean]
  have ht := short_translated a.inj a.short
  exact PreShared.hmean G I σ he j m m ht ht hM hp a.prim h s hs

def constants (L T P Q M : ℝ) (D : ℕ) (hL : 1 ≤ L) :=
  costs (rowFee L) (shellFee L T P Q M D) (rowFee_nn hL) (shellFee_nn L T P Q M D)

theorem rows_bound (he : 0 < e) (hb : 0 < b) (hC : C=e*C0)
    (hw : 0 < W) (hv : 0 < V) (hu : 0 < U) (hc : 0 < C0) (hM : 1 ≤ M)
    (hW : W=G.val*V) (hd : 0 < δ)
    (hs : ∀ i ∈ I, ∃ d, available M ((b:ℝ)*G.val*δ*M^(-(6:ℝ)/7))
      (f (σ i)) (modulus (σ i)) d) :
    Global I σ (first b G.val α m σ ρ) (second b α m σ τ) (sharedL G e j m)
      C0 (U/W) V U W M e (es e G.val)
      (hit M C W C0 (U/W) + flat M C0 U (U/W) + regular M C0 U W b G.val e δ)
      (constants L T P Q M D a.hL) := by
  have hm := zero_lt_one.trans_le hM
  have hg : (0:ℝ) < G.val := by exact_mod_cast G.property
  have hZ : V*(U/W)^2=U^2/W/G.val := by rw [hW]; field_simp
  have hf : 0 ≤ flat M C0 U (U/W) := by unfold flat; positivity
  have hr : 0 ≤ regular M C0 U W b G.val e δ := by unfold regular; positivity
  refine rows_ready G I σ (vector m σ ρ) (second b α m σ τ) (diag b G.val α m)
    (sharedL G e j m) a.shell.inj he hC hw hv hu hc hm hW rfl (rowFee_nn a.hL)
    (shellFee_nn L T P Q M D) (le_max_left _ _) hf hr a.shell.win a.shell.wc
    (fun i hi => (two_norms a b hm i hi).1) (fun i hi => (two_norms a b hm i hi).2)
    (fun k _ i => diagonal_bound a b k i) (shared_bound a he hM hW)
    (flat_bound a G.property he hv hu hc hw hm) ?_
  have h := selected_paid a.shell m a.inj G.property he hv hu hc hw
    (div_pos hu hw) hm (Nat.cast_pos.mpr hb) hd hZ a.hQ a.sel hs
  exact h.trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hr)

end PrimeGap37.PreMoving
end
