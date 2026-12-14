import Target168PreSSignedDebit
import Target168PreUXMarkSW

/-! Marked single tests in rough_inverse §§3–6. The marked bin b
is an additional key, common to both legs, and the very same fibre is
attached to the post-crossing coefficient. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreTag
open PeriodFront.Outer (supported shortSW convolve_comm)
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open GateAuditCenter (Test)
open RoughLabel (a lam zeta)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
variable {k x R b c e j l : ℕ} {i : Owner} {o : Bool}

theorem height_single (k : ℕ) : height (.single k) = a k := by
  rw [height_row]
  rfl

theorem tag_head (hk : k < 18) :
    ∀ᶠ x : ℕ in atTop, ∀ R b : ℕ, b ∈ tags k x R → ∀ d, 0 < d →
      |tagHead k x R b d| ≤ PreX.divisorWeight 1 (Real.log x) d := by
  obtain ⟨C,hc,h⟩ := slot_cap hk
  filter_upwards [eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop C)] with x hx hL
  intro R b hb d hd
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
  rw [PreX.divisorWeight,pow_one,pow_one]
  exact (h x hx _ (prime_weights hx hk hp R).2 d).trans
    (hL.trans (le_mul_of_one_le_left (hc.le.trans hL) (PreX.tau_one hd)))

theorem attach_bound {V : Finset ℕ} {f : ℕ → ℝ} {P : ℝ} {n : ℕ}
    (hn : 0 < n) (hP : 0 ≤ P) (hf : ∀ d, d ∣ n → |f d| ≤ P) :
    |attachP V f n| ≤ PreUX.tau n*P := by
  rw [attachP,←sum_filter]
  have hs : V.filter (fun p => p ∣ n) ⊆ n.divisors := fun _ h =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hn.ne'⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun p hp => hf _ (Nat.div_dvd_of_dvd (mem_filter.mp hp).2))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) hP

theorem tagged_axis {Z : ℝ} {n : ℕ} (hL : 1 ≤ Real.log x) (hn : 0 < n) :
    |attachP (fibre k x R b) (frozenAfter Z R c) n| ≤
      PreX.divisorWeight 3 (Real.log x) n := by
  refine (attach_bound hn zero_le_one (fun d _ => by unfold frozenAfter; split <;> norm_num)).trans ?_
  rw [PreX.divisorWeight]
  have ht := PreX.tau_one hn
  exact mul_le_mul (by simpa only [pow_one,PreX.tau,PreUX.tau] using pow_le_pow_right₀ ht (show 1 ≤ 3 by decide))
    (one_le_pow₀ hL) zero_le_one (by positivity)

def first (k x R b c : ℕ) := frozenHead (tagHead k x R b) ((x:ℝ)^lam k) ((x:ℝ)^a k) R c
def second (k x R b c : ℕ) := attachP (fibre k x R b) (frozenAfter ((x:ℝ)^lam k) R c)
def index (k : ℕ) (i : Owner) (x R b : ℕ) :=
  keys i x R (tagHead k x R b) ((x:ℝ)^lam k) ((x:ℝ)^a k)
def entry (k x R b u : ℕ) :=
  box R x (first k x R b (decode u).1) (second k x R b (decode u).1) (decode u).2

def family (k : ℕ) (i : Owner) (x R : ℕ) := (tags k x R).sigma (index k i x R)
def accuracy (e : ℕ) := (e+4)*4

theorem count (k : ℕ) (i : Owner) (e : ℕ) (hk : k < 18) :
    ∀ᶠ x : ℕ in atTop, 12 ≤ resolution e x ∧
      ((family k i x (resolution e x)).card:ℝ) ≤ Real.log x ^ accuracy e := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop 12),eventually_ge_atTop 1] with x hlog hx
  have h := resolution_size (x:=x) e hlog
  have hz : (x:ℝ)^lam k ≤ x := (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx : (1:ℝ) ≤ x) (show lam k ≤ 1 by
      unfold RoughLabel.lam; linarith [(ExtQ.a_bounds hk).1])).trans_eq (Real.rpow_one _)
  have hs (R : ℕ) : (family k i x R).card ≤ cap R x ^ 4 := by
    rw [family,card_sigma]
    refine (sum_le_sum fun b _ => key_count i (tagHead k x R b) ((x:ℝ)^a k) R hz).trans ?_
    rw [sum_const,smul_eq_mul,show cap R x ^ 4 = cap R x * cap R x ^ 3 by ring]
    exact Nat.mul_le_mul_right _ (tag_count k x R)
  refine ⟨h.1,?_⟩
  rw [accuracy,pow_mul]
  exact le_trans (by exact_mod_cast hs (resolution e x)) (pow_le_pow_left₀ (Nat.cast_nonneg _) h.2 _)

abbrev Tag := ℕ × Witness
def live (k : ℕ) (i : Owner) (e : ℕ) (o : Bool) (x : ℕ) (w : Tag) : Prop :=
  let R := resolution e x
  w.1 ∈ tags k x R ∧ w.2.key ∈ index k i x R w.1 ∧
  w.2.y ∈ slab R x (decode w.2.key).2.1 ∧
  w.2.z ∈ slab R x (decode w.2.key).2.2 ∧
  w.2.y*w.2.z ∈ interval i x ∧
  first k x R w.1 (decode w.2.key).1 w.2.y ≠ 0 ∧
  (if o then w.2.z ≤ w.2.y else w.2.y < w.2.z)

theorem witness {t : Σ _ : ℕ, ℕ} (h : t ∈ family k i x (resolution e x)) :
    ∃ (o : Bool) (w : Tag), live k i e o x w ∧ w.1=t.1 ∧ w.2.key=t.2 := by
  obtain ⟨hb,hc⟩ := mem_sigma.mp h
  obtain ⟨y,hy,z,hz,hm,hf⟩ := (mem_filter.mp (decoded hc).2).2
  rcases le_or_gt z y with hh|hh
  · exact ⟨true,⟨t.1,t.2,y,z⟩,⟨hb,hc,hy,hz,hm,hf,hh⟩,rfl,rfl⟩
  exact ⟨false,⟨t.1,t.2,y,z⟩,⟨hb,hc,hy,hz,hm,hf,hh⟩,rfl,rfl⟩

variable {w : Tag}

theorem cell_size (hk : k < 18) (hx : 168 ≤ x) (h : live k i e o x w) :
    (x:ℝ)/4 ≤ M x w.2*N x w.2 ∧ M x w.2*N x w.2 ≤ 4*x ∧
    (x:ℝ)^(a k) ≤ M x w.2 ∧ (x:ℝ)^(a k) ≤ N x w.2 ∧ N x w.2 ≤ (x:ℝ)^(1/2:ℝ) ∧
    markScale o x w.2 ≤ w.2.y ∧ (w.2.y:ℝ) ≤ 2*markScale o x w.2 ∧
    restScale o x w.2 ≤ w.2.z ∧ (w.2.z:ℝ) ≤ 2*restScale o x w.2 := by
  obtain ⟨_,_,_,_,hm,hf,ho⟩ := h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := scales (a:=a k) hx hm
    (by linarith [(ExtQ.a_bounds hk).2]) hf
  refine ⟨by unfold M N; linarith,by unfold M N; linarith,h3,h1,h2,?_⟩
  have h7 : short x w.2.y w.2.z ≤ min (w.2.y:ℝ) w.2.z := min_le_left _ _
  cases o
  · have h8 : (w.2.y:ℝ) ≤ w.2.z := by exact_mod_cast (show w.2.y < w.2.z from ho).le
    simp only [markScale,restScale,Bool.false_eq_true,↓reduceIte,M,N,long,max_eq_right h8]
    rw [min_eq_left h8] at h6 h7
    exact ⟨h7,h6,le_rfl,by linarith [Nat.cast_nonneg (α:=ℝ) w.2.z]⟩
  have h8 : (w.2.z:ℝ) ≤ w.2.y := by exact_mod_cast (show w.2.z ≤ w.2.y from ho)
  simp only [markScale,restScale,↓reduceIte,M,N,long,max_eq_left h8]
  rw [min_eq_right h8] at h6 h7
  exact ⟨le_rfl,by linarith [Nat.cast_nonneg (α:=ℝ) w.2.y],h7,h6⟩

#print axioms PreUX.marked_sw
#print axioms tag_head
#print axioms attach_bound
#print axioms tagged_axis
#print axioms count
#print axioms witness
#print axioms cell_size
end PrimeGap37.PreTag
end
