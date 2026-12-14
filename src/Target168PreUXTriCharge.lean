import Target168PreUXTriPair
import Target168PreUXTriPrice
import Target168PreWeaken
import Target168PreSigned
import Target168PreUXTriWalls
import Target168PreRowsTriBound
/-! Two resolutions and both outer boundary charges, at the true shift. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreThree
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreTV PreX PreDiv
open ExtT Helmert GateAuditFrozen RoughChoice PreU
open RoughSchedule (read)
open PrePoisson UnifiedError
open ExtV PreMoving PreSecond PreRegular PreShared
set_option maxHeartbeats 1200000
variable {x A R j k : ℕ} {i : Owner} {T : Test} {s : TriKey}

def firstIndex (b : ℕ) := degree 4 b 39
def triLoss (b : ℕ) := (firstIndex b+4)*15
def secondIndex (b : ℕ) := degree 6 b (39+triLoss b)+1
def coarseSize (b x : ℕ) := resolution (firstIndex b) x
def fineSize (b x : ℕ) := resolution (secondIndex b) x

def actualSY (T : Test) (i : Owner) (b x : ℕ) :=
  ∀ s ∈ activeTriples T i x (coarseSize b x), ∀ t ∈ smoothKeys x (fineSize b x),
  (kept T i x (coarseSize b x) (fineSize b x) s t).Nonempty →
  longPairs T x (fineSize b x) t →
    shortInput T x (kept T i x (coarseSize b x) (fineSize b x) s t)

theorem mesh_min (e : ℕ) (hl : 44 ≤ Real.log x) : 44 ≤ resolution e x := by
  have h1 : 1 ≤ Real.log x := by linarith
  have h2 := (le_self_pow₀ h1 (by omega : e+2 ≠ 0)).trans (resolution_ge e x)
  exact_mod_cast hl.trans h2

theorem mesh_max (e : ℕ) (hl : 44 ≤ Real.log x) :
    (resolution e x:ℝ) ≤ Real.log x^(e+4) := by
  have h := (resolution_size e (by linarith : 12 ≤ Real.log x)).2
  exact (Nat.cast_le.mpr (show resolution e x ≤ PreUX.cap (resolution e x) x by
    unfold PreUX.cap; omega)).trans h

theorem coarse_cap (T : Test) (i : Owner) (b : ℕ) (hl : 44 ≤ Real.log x) :
    ((activeTriples T i x (coarseSize b x)).card:ℝ) ≤ 12*Real.log x^(triLoss b) := by
  have h := (resolution_size (firstIndex b) (by linarith : 12 ≤ Real.log x)).2
  have h' := tri_count T i x (coarseSize b x)
  rw [triLoss,pow_mul]
  refine (Nat.cast_le.mpr h').trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h _) (by norm_num)

theorem hit_top (hl : ExtY.Legal T j k) (hr : ¬(actualRow T).1 ≤ 534000) :
    triCore T x = fun _ => 0 := by
  cases T with
  | inner | last => exact (hr (show 524960 ≤ 534000 by decide)).elim
  | single l =>
    have h : ∀ n ∈ range 15, (actualRow (.single n)).1 ≤ 534000 := by decide
    have h' : 15 ≤ l := le_of_not_gt fun hh => hr (h l (mem_range.mpr hh))
    cases l with
    | zero => omega
    | succ l => exact funext fun m => core_top h' hl.2.2.2.1 x m

#print axioms coarse_cap
#print axioms hit_top
end PrimeGap37.PreUX

namespace PrimeGap37.PreUX
open PreThree
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreX
open ExtT Helmert GateAuditFrozen RoughChoice PreU
open UnifiedError
set_option maxHeartbeats 1200000
variable {x A j k : ℕ} {i : Owner} {T : Test}

theorem sum_coarse_charge (T : Test) (i : Owner) (b j k a : ℕ)
    (hL : 44 ≤ Real.log x) (f : TriKey → ℕ → ℝ) {C : ℝ} (hC : 0 < C)
    (hf : ∀ s ∈ activeTriples T i x (coarseSize b x),
      (∑ q ∈ moduli i j k x, weight q *
        |discrepancy (ExtY.interval i x) (f s) q a|) ≤ C*x/(Real.log x)^(39+triLoss b)) :
    (∑ q ∈ moduli i j k x, weight q * |discrepancy (ExtY.interval i x)
      (fun m => ∑ s ∈ activeTriples T i x (coarseSize b x), f s m) q a|) ≤
      12*C*x/(Real.log x)^39 := by
  have h1 : 0 < Real.log x := by linarith
  refine (collect_discrepancies _ _ f i j k x a hf).trans
    ((mul_le_mul_of_nonneg_right (coarse_cap T i b hL) (by positivity)).trans_eq ?_)
  rw [pow_add]
  field_simp

theorem tri_triangle (T : Test) (i : Owner) (x A q a : ℕ)
    (h : ∀ m ∈ ExtY.interval i x, coarseTriple T i x A m =
      (∑ s ∈ activeTriples T i x A, hitColumn T i x A s m) +
      ∑ s ∈ activeTriples T i x A, unhitColumn T i x A s m) :
    |discrepancy (ExtY.interval i x) (triCore T x) q a| ≤
      (|discrepancy (ExtY.interval i x)
        (fun m => ∑ s ∈ activeTriples T i x A, hitColumn T i x A s m) q a| +
       |discrepancy (ExtY.interval i x)
        (fun m => ∑ s ∈ activeTriples T i x A, unhitColumn T i x A s m) q a|) +
      (absoluteError (ExtY.interval i x) (triHard T i x A false) q a +
       absoluteError (ExtY.interval i x) (triHard T i x A true) q a +
       absoluteError (ExtY.interval i x) (triSoft T i x A) q a +
       absoluteError (ExtY.interval i x) (triBad T i x A) q a) := by
  have he : discrepancy (ExtY.interval i x) (triCore T x) q a =
      (discrepancy (ExtY.interval i x)
        (fun m => ∑ s ∈ activeTriples T i x A, hitColumn T i x A s m) q a +
       discrepancy (ExtY.interval i x)
        (fun m => ∑ s ∈ activeTriples T i x A, unhitColumn T i x A s m) q a) +
      (discrepancy (ExtY.interval i x) (triHard T i x A false) q a +
       discrepancy (ExtY.interval i x) (triHard T i x A true) q a +
       discrepancy (ExtY.interval i x) (triSoft T i x A) q a +
       discrepancy (ExtY.interval i x) (triBad T i x A) q a) := by
    simp only [PreX.discrepancy_eq,←sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    rw [coarse_identity,h m hm]
    simp only [mul_add]
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_discrepancy_le_absoluteError ..))
  exact (abs_add_le _ _).trans (add_le_add
    (abs_discrepancy_le_absoluteError ..) (abs_discrepancy_le_absoluteError ..))

#print axioms sum_coarse_charge
#print axioms tri_triangle
end PrimeGap37.PreUX

end
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreThree
open ExtP (labelProd)
open GateAuditCenter (Test)
open Helmert GateAuditFrozen RoughChoice UnifiedError
open Helmert.Box (Owner)
open PreX (degree weight moduli ProgressionMoment divisorWeight)
set_option maxHeartbeats 1800000
variable {T : Test} {j k : ℕ}

def cubeEdge (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (m : ℕ) :=
  unhitColumn T i x A s m - unhitCubes T i x A R s m

def overhang (i : Owner) (x : ℕ) := Icc 1 (3*x) \ ExtY.interval i x

theorem cube_identity (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey)
    (m : ℕ) (hm : m ∈ Icc 1 (3*x)) :
    (if m ∈ ExtY.interval i x then unhitColumn T i x A s m else 0) =
    unhitCubes T i x A R s m +
    (if m ∈ ExtY.interval i x then cubeEdge T i x A R s m else 0) -
    (if m ∈ overhang i x then unhitCubes T i x A R s m else 0) := by
  by_cases h : m ∈ ExtY.interval i x <;> simp [overhang,cubeEdge,hm,h]

theorem cube_cost (hl : ExtY.Legal T j k) (ha : height T ≤ 0.43662)
    (i : Owner) (b F : ℕ) (K : ℝ) (hk : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ProgressionMoment x 6 b K →
    ∀ A R : ℕ, 44 ≤ A → 44 ≤ R → Real.log x^(degree 6 b F+3) ≤ R →
    ∀ s ∈ activeTriples T i x A,
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
      (∑ q ∈ moduli i j k x, weight q *
        absoluteError (ExtY.interval i x) (cubeEdge T i x A R s) q a) ≤ x/(Real.log x)^F ∧
      (∑ q ∈ moduli i j k x, weight q *
        absoluteError (overhang i x) (unhitCubes T i x A R s) q a) ≤ x/(Real.log x)^F := by
  filter_upwards [PreX.fine_paid T i j k hl 6 b F 1 K 44 hk (by norm_num),
    PreX.slip_paid T i j k hl 6 b F K 132 hk (by norm_num),
    coarse_edge hl ha i (degree 6 b F+1+1),triCoeff_bound hl i,
    eventually_ge_atTop 168,(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (max 6 (2*triCap T)))] with x hf hs he hc hx hL
  intro hp A R hA hR hD s h ω a hw
  obtain ⟨h6,hC⟩ := max_le_iff.mp (show max 6 (2*triCap T) ≤ Real.log x from hL)
  have hl' : 1 ≤ Real.log x := by linarith
  have hC' : 2*|triCoeff T i x A s| ≤ Real.log x := by linarith [hc A s]
  constructor
  · refine hf hp R hD (triEnds x A s) (ExtY.interval i x) (cubeEdge T i x A R s) ?_ (interval_le hx)
      (fun _ hm => edge_bound hC' hl' hx (by omega) hm) (he A R hA hR s h) ω a hw
    rw [pow_one]
    exact (Nat.cast_le.mpr (triEnds_count x A s)).trans (by simpa using h6)
  refine hs hp R ((pow_le_pow_right₀ hl' (by omega)).trans hD) (overhang i x) (unhitCubes T i x A R s)
    sdiff_subset (fun _ hm => (mem_sdiff.mp hm).2) ?_ ?_ ω a hw
  · intro m hm
    have h1 := (mem_Icc.mp (mem_sdiff.mp hm).1).1
    refine (cubes_abs (by omega : 1 ≤ x) (by omega : 1 ≤ R) h1 T i A s).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith [abs_nonneg (triCoeff T i x A s)] :
      |triCoeff T i x A s| ≤ Real.log x) (le_self_pow₀ hl' (by decide : 6 ≠ 0))) (by unfold tau; positivity)
  exact fun _ hm => slip_source hx hR (mem_sdiff.mp hm).1

#print axioms cube_identity
#print axioms cube_cost
end PrimeGap37.PreUX

end
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreThree
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreTV PreX PreDiv
open ExtT Helmert GateAuditFrozen RoughChoice PreU
open RoughSchedule (read)
open PrePoisson UnifiedError
open ExtV PreMoving PreSecond PreRegular PreShared
set_option maxHeartbeats 1200000
variable {x A R j k : ℕ} {i : Owner} {T : Test} {s : TriKey}

theorem cube_triangle (T : Test) (i : Owner) (A R : ℕ) (s : TriKey)
    (hx : 168 ≤ x) (q a : ℕ) :
    |discrepancy (ExtY.interval i x) (unhitColumn T i x A s) q a| ≤
      |discrepancy (Icc 1 (3*x)) (unhitCubes T i x A R s) q a| +
      absoluteError (ExtY.interval i x) (cubeEdge T i x A R s) q a +
      absoluteError (overhang i x) (unhitCubes T i x A R s) q a := by
  have he : discrepancy (ExtY.interval i x) (unhitColumn T i x A s) q a =
      discrepancy (Icc 1 (3*x)) (unhitCubes T i x A R s) q a +
      discrepancy (ExtY.interval i x) (cubeEdge T i x A R s) q a -
      discrepancy (overhang i x) (unhitCubes T i x A R s) q a := by
    have h : overhang i x ⊆ Icc 1 (3*x) := sdiff_subset
    have h' : ExtY.interval i x ⊆ Icc 1 (3*x) := interval_le hx
    rw [←restrict_disc h',←restrict_disc h',←restrict_disc h]
    simp only [PreX.discrepancy_eq,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    rw [cube_identity T i x A R s m hm,mul_sub,mul_add]
  rw [he]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add le_rfl (abs_discrepancy_le_absoluteError ..)))
    (abs_discrepancy_le_absoluteError ..))

theorem unhit_key_paid (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : ExtY.Legal T j k) (i : Owner) (hr : (actualRow T).1 ≤ 534000)
    (b : ℕ) (B : ℝ) (hB : 0 < B)
    {K : ℝ} (hK : 0 ≤ K) (hw : PreFlat.WeilTwo) (hf : PreFlat.FKM K)
    {ρ : Triple → ℂ} (hρ : Removed ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ProgressionMoment x 12 b B → actualSY T i b x →
    ∀ (ω : ExtY.Colour x (Mass.W H x) i) (a : ℕ), ExtY.Projects (root x) ω a →
    (∀ t : Triple, P t ≤ x^3 → PreSecond.CRT t a) →
    ∀ s ∈ activeTriples T i x (coarseSize b x),
    (∑ q ∈ moduli i j k x, weight q *
      |discrepancy (ExtY.interval i x) (unhitColumn T i x (coarseSize b x) s) q a|) ≤
        C*x/(Real.log x)^(39+triLoss b) := by
  obtain ⟨C,hC,hp⟩ := unhit_cubes_paid hDK hl i hr (secondIndex b+4) (triLoss b) hK hw hf hρ
  refine ⟨C+1+1,by positivity,?_⟩
  filter_upwards [hp,cube_cost hl (height_cap hl hr) i b (39+triLoss b) B hB,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 44),eventually_ge_atTop 168] with x h1 h2 hL hx
  intro hM hS ω a hω hcrt s hs
  have ha : 44 ≤ coarseSize b x := mesh_min _ hL
  have hc : 44 ≤ fineSize b x := mesh_min _ hL
  have h3 := h1 ω a hω (coarseSize b x) (fineSize b x) ha (by omega)
    (mesh_max _ hL) s hs (hS s hs) hcrt
  obtain ⟨h4,h5⟩ := h2 (hM.weaken (by decide)) _ _ ha hc
    (resolution_ge (secondIndex b) x) s hs ω a hω
  rw [add_mul,add_mul,one_mul,add_div,add_div]
  refine le_trans ?_ (add_le_add (add_le_add h3 h4) h5)
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [←mul_add,←mul_add]
  exact mul_le_mul_of_nonneg_left (cube_triangle T i _ _ s hx q a)
    (by unfold PreX.weight; positivity)

#print axioms cube_triangle
#print axioms unhit_key_paid
end PrimeGap37.PreUX
