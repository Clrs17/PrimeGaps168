import Target168PeriodFrontProduct
import IncidenceSmoothSeparation

/-! target168_periodfront_window.md §§3,6. The slow phase in (5) is separated
by an actual fixed Schwartz profile and the existing 182 Fourier theorem. -/
noncomputable section
open Finset PrimeGap182Audit MeasureTheory
open scoped SchwartzMap FourierTransform ContDiff
namespace PrimeGap37.PeriodFront.Window

theorem chirp_profile : ∃ G : 𝓢(ℝ,ℂ), ∀ t : ℝ, |t|≤2 →
    G t = incidenceRealChar (t^2/2) := by
  let b : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let f : ℝ → ℂ := fun t => (b t:ℂ)
  let g : ℝ → ℂ := fun t => incidenceRealChar (t^2/2)
  have hc : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun t : ℝ =>
      Complex.exp ((2*Real.pi*(t^2/2):ℝ)*Complex.I))
    have hpoly : ContDiff ℝ ∞ (fun t : ℝ => 2*Real.pi*(t^2/2)) := by fun_prop
    exact ((Complex.ofRealCLM.contDiff.comp hpoly).mul contDiff_const).cexp
  have hfg : HasCompactSupport (f*g) := hc.mul_right
  refine ⟨hfg.toSchwartzMap (hf.mul hg),?_⟩
  intro t ht
  have hb : b t=1 := b.one_of_mem_closedBall
    (by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht)
  change (b t:ℂ)*g t=g t
  rw [hb,Complex.ofReal_one,one_mul]

theorem chirp_identity (G : 𝓢(ℝ,ℂ)) (hG : ∀ t : ℝ, |t|≤2 → G t=incidenceRealChar (t^2/2))
    {s t : ℝ} (hs : |s|≤1) (ht : |t|≤1) :
    incidenceRealChar (s*t) =
    incidenceRealChar (-(s^2/2))*incidenceRealChar (-(t^2/2))*G (s+t) := by
  rw [hG _ ((abs_add_le _ _).trans (by linarith)), ← incidenceRealChar_add,
      ← incidenceRealChar_add]
  congr 1
  ring

theorem slow_eq (M d g : ℕ) (n : ℤ) {X : ℝ} (hx : 0<X) :
    slow M d g n = incidenceRealChar (((g:ℝ)*X/((M:ℝ)*d))*((n:ℝ)/X)) := by
  have he : ((g:ℝ)*X/((M:ℝ)*d))*((n:ℝ)/X) = (n:ℝ)*g/((M:ℝ)*d) := by
    simp only [div_eq_mul_inv]
    linear_combination (n:ℝ)*g*((M:ℝ)*d)⁻¹ * (mul_inv_cancel₀ hx.ne')
  rw [he]
  change Complex.exp _ = Complex.exp ((2*Real.pi*((n:ℝ)*g/((M:ℝ)*d)):ℝ)*Complex.I)
  congr 1
  push_cast
  ring

section
variable {M : ℕ} [NeZero M]
local notation "F" => ZMod M
local notation "ψ" => (ZMod.stdAddChar : AddChar (ZMod M) ℂ)

def base (A : F) (z : ℕ × ℕ) (n : ℤ) : ℂ :=
  J A z.1 n * ψ (-(n:F)*z.2*(z.1:F)⁻¹)

def vector (M : ℕ) [NeZero M] (S : Finset ℤ) (a : ℤ → ℂ) (b : ZMod M) :=
  (∑ n ∈ S, a n*ZMod.stdAddChar (b*(n:ZMod M))) / (Real.sqrt M:ℂ)

theorem base_sum (A : F) (z : ℕ × ℕ) (hz : z.1.Coprime M) (S : Finset ℤ) (a : ℤ → ℂ) :
    (∑ b : F, R A z.1 z.2 b * vector M S a b) = ∑ n ∈ S, a n * base A z n := by
  simp only [vector,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [show (∑ b : F, R A z.1 z.2 b*(a n*ψ (b*n))) =
      a n*(∑ b : F, R A z.1 z.2 b*ψ (b*n)) by
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring]
  rw [mul_div_assoc,row_dft _ _ _ _ ((ZMod.isUnit_iff_coprime _ _).mpr hz),base]
  ring

def integerRow (z : ℕ × ℕ) : ℤ × ℤ := (z.1,z.2)

theorem integerRow_inj : Function.Injective integerRow := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [integerRow] using h

theorem base_window (hK : AllIncidenceRankFourBounds) (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ q : ℕ, ∀ [NeZero q], Squarefree q →
      ∀ A : ZMod q, IsUnit A → ∀ D E : ℝ, 0<D → 0<E →
      ∀ T : Finset (ℕ × ℕ), (∀ z ∈ T, z.1.Coprime q ∧ (z.1:ℝ) ≤ D ∧ (z.2:ℝ) ≤ E) →
      ∀ S : Finset ℤ, Set.InjOn (fun n : ℤ => (n:ZMod q)) (S:Set ℤ) →
      ∀ a : ℤ → ℂ, (∑ z ∈ T, ‖∑ n ∈ S, a n * base A z n‖^2) ≤
        C * incidenceWindowScale η q D E * ∑ n ∈ S, ‖a n‖^2 := by
  obtain ⟨C,hC,h⟩ := finite_window hK η hη
  refine ⟨C,hC,?_⟩
  intro q _ hq A hA D E hD hE T ht S hs a
  have hh : ∀ z ∈ T.image integerRow, |(z.1:ℝ)| ≤ D ∧ |(z.2:ℝ)| ≤ E := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    simpa [integerRow] using (ht _ hw).2
  have hb := h q hq A hA D E hD hE _ hh (vector q S a)
  rw [sum_image integerRow_inj.injOn,show (∑ b : ZMod q, ‖vector q S a b‖^2)=
    ∑ n ∈ S, ‖a n‖^2 from column_norm S a hs] at hb
  refine le_trans (le_of_eq ?_) hb
  refine sum_congr rfl fun z hz => ?_
  rw [← base_sum A z (ht _ hz).1]
  simp [integerRow]

def theta (M : ℕ) (X : ℝ) (z : ℕ × ℕ) := (z.2:ℝ)*X/((M:ℝ)*z.1)

def packet (X : ℝ) (A : F) (a : ℤ → ℂ) (z : ℕ × ℕ) (n : ℤ) :=
  a n * incidenceRealChar (-(((n:ℝ)/X)^2/2)) * base A z n

theorem row_chirp (X : ℝ) (hx : 0<X) (A : F) (a : ℤ → ℂ)
    (G : 𝓢(ℝ,ℂ)) (hG : ∀ t : ℝ, |t|≤2 → G t=incidenceRealChar (t^2/2))
    (S : Finset ℤ) (hs : ∀ n ∈ S, |(n:ℝ)|≤X)
    (z : ℕ × ℕ) (hz : z.1.Coprime M) (ht : |theta M X z|≤1) :
    ‖applied A z.1 z.2 S a‖ =
    ‖∑ n ∈ S, packet X A a z n * G (theta M X z+(n:ℝ)/X)‖ := by
  have hc : applied A z.1 z.2 S a = incidenceRealChar (-(theta M X z^2/2)) *
      ∑ n ∈ S, packet X A a z n * G (theta M X z+(n:ℝ)/X) := by
    rw [applied_eq A hz,mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn' : |(n:ℝ)/X|≤1 := by rw [abs_div,abs_of_pos hx]; exact (div_le_one hx).mpr (hs n hn)
    unfold theta at ht ⊢
    rw [slow_eq _ _ _ _ hx, chirp_identity G hG ht hn']
    unfold packet base
    ring
  rw [hc,norm_mul,incidenceRealChar_norm,one_mul]

end
set_option maxHeartbeats 800000 in
theorem separated_window (hK : AllIncidenceRankFourBounds) (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ q : ℕ, ∀ [NeZero q], Squarefree q →
      ∀ A : ZMod q, IsUnit A → ∀ D E X : ℝ, 0<D → 0<E → 0<X →
      ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, z.1.Coprime q ∧ (z.1:ℝ) ≤ D ∧ (z.2:ℝ) ≤ E ∧ |theta q X z|≤1) →
      ∀ S : Finset ℤ, Set.InjOn (fun n : ℤ => (n:ZMod q)) (S:Set ℤ) →
      (∀ n ∈ S, |(n:ℝ)|≤X) →
      ∀ a : ℤ → ℂ, (∑ z ∈ T, ‖applied A z.1 z.2 S a‖^2) ≤
        C * incidenceWindowScale η q D E * ∑ n ∈ S, ‖a n‖^2 := by
  obtain ⟨C,hC,h⟩ := base_window hK η hη
  obtain ⟨G,hG⟩ := chirp_profile
  let B := (∫ t : ℝ, ‖(𝓕 G : 𝓢(ℝ,ℂ)) t‖)^2
  have hB : 0≤B := sq_nonneg _
  refine ⟨(B+1)*C,by positivity,?_⟩
  intro q _ hq A hA D E X hD hE hx T ht S hs hn a
  let K := C * incidenceWindowScale η q D E * ∑ n ∈ S, ‖a n‖^2
  have hscale : 0 ≤ incidenceWindowScale η q D E := by unfold incidenceWindowScale; positivity
  have hKn : 0≤K := by unfold K; positivity
  let Z : T → S → ℂ := fun z n => packet X A a z.val n.val
  let u : T → ℝ := fun z => theta q X z.val
  let v : S → ℝ := fun n => (n.val:ℝ)/X
  have hresp (w : S → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
      incidenceVectorEnergy (fun z : T => ∑ n : S, Z z n*w n) ≤ K := by
    let a' : ℤ → ℂ := fun n =>
      a n * incidenceRealChar (-(((n:ℝ)/X)^2/2)) * (if h : n∈S then w ⟨n,h⟩ else 0)
    have ha' : (∑ n ∈ S, ‖a' n‖^2) ≤ ∑ n ∈ S, ‖a n‖^2 := by
      refine sum_le_sum fun n hmem => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simp only [a',dite_eq_left hmem,norm_mul,incidenceRealChar_norm,mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (hw _)
    have hv := h q hq A hA D E hD hE T
      (fun z hz => ⟨(ht z hz).1,(ht z hz).2.1,(ht z hz).2.2.1⟩) S hs a'
    refine le_trans (le_of_eq ?_) (hv.trans (mul_le_mul_of_nonneg_left ha' (by positivity)))
    unfold incidenceVectorEnergy
    rw [← Finset.sum_coe_sort T (fun z => ‖∑ n ∈ S, a' n * base A z n‖^2)]
    refine sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_coe_sort S (fun n => a' n * base A z.val n)]
    congr 2
    refine sum_congr rfl fun n _ => ?_
    simp only [a',Z,packet,dite_eq_left n.property]
    ring
  have hb := incidenceSchwartz_separation_energy Z u v G K hKn hresp
  refine le_trans (le_of_eq ?_) (hb.trans ?_)
  · unfold incidenceVectorEnergy
    rw [← Finset.sum_coe_sort T (fun z => ‖applied A z.1 z.2 S a‖^2)]
    refine sum_congr rfl fun z _ => ?_
    rw [row_chirp X hx A a G hG S hn z.val (ht _ z.property).1 (ht _ z.property).2.2.2,
      ← Finset.sum_coe_sort S (fun n => packet X A a z.val n * G (theta q X z.val+(n:ℝ)/X))]
  · change B * K ≤ _
    calc
      _ ≤ (B+1)*K := by nlinarith
      _ = _ := by unfold K; ring

#print axioms chirp_profile
#print axioms chirp_identity
#print axioms slow_eq
#print axioms base_sum
#print axioms integerRow_inj
#print axioms base_window
#print axioms row_chirp
#print axioms separated_window
#print axioms PrimeGap182Audit.incidenceSchwartz_separation_energy
end PrimeGap37.PeriodFront.Window

