import Target168PreUXTriGrid
import Target168PreThreeFibre
import Target168PreThreeFine
/-! Expand the three genuine free axes on the 186 smooth mesh.
On the shifted window the original coarse tests remain in force.
Each selected Möbius product is retained with its own sign. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open ExtP (Three labelProd)
open PreThree
set_option maxHeartbeats 1800000
variable {x A R m n u v w d e f j k : ℕ} {T : Test} {z : TripleTag} {i : Owner} {s : TriKey}
variable {y : ShortTag} {a l J : ℝ}
abbrev Coords := ℕ × ℕ × ℕ
variable {b t : Coords}

def shortArm (T : Test) (x A : ℕ) (s : TriKey) (p q : Fin 3) :=
  shortSet x (height T) (1-2*height T) (tagJoint A x s p q)

def shortPool (T : Test) (i : Owner) (x A : ℕ) (s : TriKey) : Finset ShortTag :=
  seedPool i x A s ×ˢ shortArm T x A s 1 2 ×ˢ shortArm T x A s 0 2 ×ˢ shortArm T x A s 0 1

def smoothKeys (x R : ℕ) := mesh x R ×ˢ mesh x R ×ˢ mesh x R
def gridPoints (R : ℕ) (b : Coords) :=
  axisSet R b.1 ×ˢ axisSet R b.2.1 ×ˢ axisSet R b.2.2
def gridWeight (R : ℕ) (b t : Coords) :=
  sample R b.1 t.1 * sample R b.2.1 t.2.1 * sample R b.2.2 t.2.2
def rejoin (y : ShortTag) (t : Coords) :=
  rawTriple y.1 (y.2.1*t.1) (y.2.2.1*t.2.1) (y.2.2.2*t.2.2)
def represented (y : ShortTag) (t : Coords) := shortN y*(t.1*t.2.1*t.2.2)

theorem smooth_count (x R : ℕ) : (smoothKeys x R).card = (mesh x R).card^3 := by
  simp only [smoothKeys,card_product]; ring
theorem grid_axis (hR : 1 ≤ R) (h : sample R j n ≠ 0) : n ∈ axisSet R j :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨sample_pos hR h,Nat.le_floor (present hR h).2.le⟩,h⟩

theorem show_one (hx : 1 ≤ x) (hR : 1 ≤ R) (hu : u ∈ Icc 1 (2*x))
    (hd : d ∈ shortSet x a l J) :
    (if d ∣ u then mob d else 0) =
    ∑ j ∈ mesh x R, ∑ n ∈ axisSet R j, if d*n = u then mob d * sample R j n else 0 := by
  have h0 := short_pos hd
  by_cases h : d ∣ u
  · rw [ite_eq_left h]
    have he : mob d = ∑ j ∈ mesh x R, mob d * sample R j (u/d) := by
      rw [←mul_sum,(partition hx hR).2.2 _ (axis_cap hu h),mul_one]
    refine he.trans (sum_congr rfl fun j _ => ?_)
    rw [sum_eq_single (u/d)]
    · rw [ite_eq_left (Nat.mul_div_cancel' h)]
    · intro n _ hne
      exact ite_eq_right fun g => hne (Nat.eq_of_mul_eq_mul_left h0 (g.trans (Nat.mul_div_cancel' h).symm))
    intro hn
    rw [ite_eq_left (Nat.mul_div_cancel' h),
      show sample R j (u/d) = 0 from Classical.byContradiction fun g => hn (grid_axis hR g),mul_zero]
  rw [ite_eq_right h]
  symm
  exact sum_eq_zero fun _ _ => sum_eq_zero fun n _ => ite_eq_right fun g => h ⟨n,g.symm⟩

theorem sum_three (U V W : Finset ℕ) (f g h : ℕ → ℝ) :
    (∑ u ∈ U, f u) * (∑ v ∈ V, g v) * (∑ w ∈ W, h w) =
      ∑ t ∈ U ×ˢ V ×ˢ W, f t.1 * g t.2.1 * h t.2.2 := by
  rw [sum_product,sum_mul,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_product,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]

theorem mesh_three (x R : ℕ) (f g h : ℕ → ℕ → ℝ) :
    (∑ j ∈ mesh x R, ∑ u ∈ axisSet R j, f j u) *
    (∑ j ∈ mesh x R, ∑ v ∈ axisSet R j, g j v) *
    (∑ j ∈ mesh x R, ∑ w ∈ axisSet R j, h j w) =
    ∑ b ∈ smoothKeys x R, ∑ t ∈ gridPoints R b,
      f b.1 t.1 * g b.2.1 t.2.1 * h b.2.2 t.2.2 := by
  rw [sum_three]
  exact sum_congr rfl fun _ _ => sum_three _ _ _ _ _ _

theorem rejoin_eq (y : ShortTag) (t : Coords) (z : TripleTag) :
    rejoin y t = z ↔ y.1 = z.1 ∧ y.2.1*t.1 = z.2 0 ∧ y.2.2.1*t.2.1 = z.2 1 ∧
    y.2.2.2*t.2.2 = z.2 2 := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl,rfl,rfl⟩
  rintro ⟨h1,h2,h3,h4⟩
  rw [rejoin,h1,h2,h3,h4,raw_eta]

theorem tri_terms (hx : 168 ≤ x) (hR : 1 ≤ R)
    (hm : m ∈ ExtY.interval i x) (hz : z ∈ coreTags x A m s) (T : Test) (c : ℝ) :
    c * unhit3 x A (labelProd z.1) (height T) (1-2*height T) (z.2 0) (z.2 1) (z.2 2) =
    ∑ y ∈ shortPool T i x A s, ∑ b ∈ smoothKeys x R, ∑ t ∈ gridPoints R b,
      if rejoin y t = z then c * sign3 y * gridWeight R b t else 0 := by
  have hu (k : Fin 3) := (mem_filter.mp (mem_filter.mp
    (core_strong (window_bounds hm hx).2 hz k)).1).1
  rw [shortPool,sum_product,sum_eq_single_of_mem _ (core_seed hm hz)]
  · rw [unhit3,←tagJoint_eq hz,←tagJoint_eq hz,←tagJoint_eq hz]
    simp only [unhit_divisors,parts,sum_filter]
    rw [sum_three,mul_sum]
    refine sum_congr rfl fun D hD => ?_
    obtain ⟨hd,he,hf⟩ := show D.1 ∈ shortArm T x A s 1 2 ∧ D.2.1 ∈ shortArm T x A s 0 2 ∧
        D.2.2 ∈ shortArm T x A s 0 1 from by simpa only [mem_product] using hD
    have hx' : 1 ≤ x := by omega
    rw [show_one hx' hR (hu 0) hd,show_one hx' hR (hu 1) he,show_one hx' hR (hu 2) hf,
      mesh_three,mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [rejoin_eq]
    by_cases h1 : D.1*t.1=z.2 0 <;> by_cases h2 : D.2.1*t.2.1=z.2 1 <;>
      by_cases h3 : D.2.2*t.2.2=z.2 2 <;> simp [sign3,gridWeight,h1,h2,h3]
    ring
  intro S _ hne
  refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ?_
  exact ite_eq_right fun he => hne ((rejoin_eq _ _ _).mp he).1

def exactSample (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (m : ℕ) : ℝ :=
  ∑ b ∈ smoothKeys x R, ∑ y ∈ shortPool T i x A s, ∑ t ∈ gridPoints R b,
    if rejoin y t ∈ coreTags x A m s then triCoeff T i x A s * sign3 y * gridWeight R b t else 0

theorem unhit_sample (hx : 168 ≤ x) (hR : 1 ≤ R) (hm : m ∈ ExtY.interval i x)
    (T : Test) (A : ℕ) (s : TriKey) :
    unhitColumn T i x A s m = exactSample T i x A R s m := by
  rw [unhitColumn,triLine,exactSample]
  refine Eq.trans (sum_congr rfl fun z hz => tri_terms hx hR hm hz T _) ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by simp

#print axioms show_one
#print axioms mesh_three
#print axioms rejoin_eq
#print axioms tri_terms
#print axioms unhit_sample
end PrimeGap37.PreUX

end


/-! Keep exactly those short labels of a coarse block and a smooth
triple which meet the original shifted window and the coarse indicators.
Only the final integer product test is imposed in the enlarged cube.
The discrepancy between the two is supported on explicit boundaries. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open ExtP (Three labelProd)
open PreThree
set_option maxHeartbeats 1800000
variable {x A R m n u v w d e f j k : ℕ} {T : Test} {z : TripleTag} {i : Owner} {s : TriKey}
variable {y : ShortTag} {a l J : ℝ} {b t : Coords}

def meets (i : Owner) (x A R : ℕ) (s : TriKey) (b : Coords) (y : ShortTag) :=
  ∃ t ∈ gridPoints R b, ∃ m ∈ ExtY.interval i x, rejoin y t ∈ coreTags x A m s

def kept (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (b : Coords) :=
  (shortPool T i x A s).filter (meets i x A R s b)

def unhitCubes (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (m : ℕ) :=
  ∑ b ∈ smoothKeys x R, signedCube R b.1 b.2.1 b.2.2 (kept T i x A R s b) (triCoeff T i x A s) m

theorem free_product (y : ShortTag) (t : Coords) :
    labelProd (rejoin y t).1 * ((rejoin y t).2 0 * (rejoin y t).2 1 * (rejoin y t).2 2) =
      represented y t := by
  change labelProd y.1 * (y.2.1 * t.1 * (y.2.2.1 * t.2.1) * (y.2.2.2 * t.2.2)) =
    labelProd y.1 * y.2.1 * y.2.2.1 * y.2.2.2 * (t.1*t.2.1*t.2.2)
  ring

theorem rejoin_prod (h : rejoin y t ∈ coreTags x A m s) : represented y t = m :=
  (free_product y t).symm.trans (trip_prod h)

theorem grid_t (h : t ∈ gridPoints R b) :
    t.1 ∈ axisSet R b.1 ∧ t.2.1 ∈ axisSet R b.2.1 ∧ t.2.2 ∈ axisSet R b.2.2 := by
  simpa only [gridPoints,mem_product] using h

theorem grid_data (h : t ∈ gridPoints R b) : sample R b.1 t.1 ≠ 0 ∧
    sample R b.2.1 t.2.1 ≠ 0 ∧ sample R b.2.2 t.2.2 ≠ 0 := by
  obtain ⟨h1,h2,h3⟩ := grid_t h
  exact ⟨(mem_filter.mp h1).2,(mem_filter.mp h2).2,(mem_filter.mp h3).2⟩

theorem grid_nonneg (hR : 1 ≤ R) (b t : Coords) : 0 ≤ gridWeight R b t :=
  mul_nonneg (mul_nonneg (bump_bound hR _).1 (bump_bound hR _).1) (bump_bound hR _).1

theorem in_pool (h : y ∈ shortPool T i x A s) :
    y.1 ∈ seedPool i x A s ∧ y.2.1 ∈ shortArm T x A s 1 2 ∧
      y.2.2.1 ∈ shortArm T x A s 0 2 ∧ y.2.2.2 ∈ shortArm T x A s 0 1 := by
  simpa only [shortPool,mem_product] using h

theorem pool_data (h : y ∈ shortPool T i x A s) :
    (∀ p ∈ y.1, p.Prime) ∧ 0 < shortN y := by
  obtain ⟨h1,h2,h3,h4⟩ := in_pool h
  have hp := (seed_info h1).1
  have hq : 0 < labelProd y.1 := prod_pos fun p h => (hp p h).pos
  exact ⟨hp,Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq (short_pos h2)) (short_pos h3)) (short_pos h4)⟩

theorem kept_data (hx : 168 ≤ x) (h : y ∈ kept T i x A R s b) :
    (∀ p ∈ y.1, p.Prime) ∧ 0 < shortN y ∧ liveLabel x R b.1 b.2.1 b.2.2 (shortN y) := by
  obtain ⟨hy,t,ht,m,hm,hz⟩ := mem_filter.mp h
  obtain ⟨h1,h2,h3⟩ := grid_data ht
  obtain ⟨hp,hv⟩ := pool_data hy
  refine ⟨hp,hv,t.1,t.2.1,t.2.2,h1,h2,h3,?_⟩
  have hv' := window_bounds hm hx
  rw [←rejoin_prod hz] at hv'
  exact hv'

theorem kept_parts (hy : y ∈ shortPool T i x A s)
    (hz : rejoin y t ∈ coreTags x A m s) :
    let z := rejoin y t
    let P := labelProd y.1
    let a := height T
    let l := 1-2*a
    y.2.1 ∈ parts x a l (anchor A x P (z.2 1) (z.2 2)) (z.2 0) ∧
    y.2.2.1 ∈ parts x a l (anchor A x P (z.2 0) (z.2 2)) (z.2 1) ∧
    y.2.2.2 ∈ parts x a l (anchor A x P (z.2 0) (z.2 1)) (z.2 2) := by
  obtain ⟨_,hd,he,hf⟩ := in_pool hy
  unfold shortArm at hd he hf
  rw [tagJoint_eq hz] at hd he hf
  exact ⟨mem_filter.mpr ⟨hd,dvd_mul_right _ _⟩,mem_filter.mpr ⟨he,dvd_mul_right _ _⟩,
    mem_filter.mpr ⟨hf,dvd_mul_right _ _⟩⟩

theorem cube_expansion (T : Test) (i : Owner) (x A R : ℕ) (s : TriKey) (m : ℕ) :
    unhitCubes T i x A R s m =
      ∑ b ∈ smoothKeys x R, ∑ y ∈ shortPool T i x A s, ∑ t ∈ gridPoints R b,
        if meets i x A R s b y ∧ represented y t = m then
          triCoeff T i x A s * sign3 y * gridWeight R b t else 0 := by
  refine sum_congr rfl fun b _ => ?_
  rw [signedCube,kept,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : meets i x A R s b y
  · simp [h,gridPoints,sum_product,cube,mul_sum,mul_ite,represented,gridWeight,eq_comm]
  simp [h]

theorem exact_on (hm : m ∈ ExtY.interval i x) (h : t ∈ gridPoints R b)
    (hz : rejoin y t ∈ coreTags x A m s) : meets i x A R s b y ∧ represented y t = m :=
  ⟨⟨t,h,m,hm,hz⟩,rejoin_prod hz⟩

theorem reverse_on (hm : 0 < m) (hy : y ∈ shortPool T i x A s) (he : represented y t = m)
    (hs : ∀ j, (rejoin y t).2 j ∈ strongSlab A x (s.2 j)) :
    rejoin y t ∈ coreTags x A m s :=
  core_make hm (in_pool hy).1 (hs 0) (hs 1) (hs 2) ((free_product y t).trans he)

#print axioms free_product
#print axioms pool_data
#print axioms kept_data
#print axioms kept_parts
#print axioms cube_expansion
#print axioms exact_on
#print axioms reverse_on
end PrimeGap37.PreUX

namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open ExtP (Three labelProd)
open PreThree
set_option maxHeartbeats 1800000
variable {x A R m n u v w d e f j k : ℕ} {T : Test} {z : TripleTag} {i : Owner} {s : TriKey}
variable {y : ShortTag} {a l J : ℝ} {b t : Coords}

def freeRange (x : ℕ) (a : ℝ) (u : ℕ) :=
  (x:ℝ)^(1-2*a)/4 < u ∧ (u:ℝ) < (x:ℝ)^a

theorem free_axis (hx : 0 < x) (hA : 4 ≤ A) {P : ℕ} (hp : P ∈ Icc 1 (2*x))
    (hv : v ∈ Icc 1 (2*x)) (hw : w ∈ Icc 1 (2*x)) (hm : x ≤ P*(u*v*w))
    (hv' : (P:ℝ)*v < (x:ℝ)^a) (hw' : (P:ℝ)*w < (x:ℝ)^a)
    (hu' : (P:ℝ)*u < (x:ℝ)^a) (hd : d ∈ parts x a l (anchor A x P v w) u)
    (he : u = d*n) : freeRange x a n := by
  have h := actual_free_length hx hA hp hv hw hm hv' hw' hu' hd
  rw [show u/d = n from he.symm ▸ Nat.mul_div_cancel_left n (short_pos (mem_filter.mp hd).1)] at h
  exact h

theorem original_free (hl : ExtY.Legal T j k) (hx : 168 ≤ x) (hA : 44 ≤ A)
    (hs : s ∈ activeTriples T i x A) (hy : y ∈ shortPool T i x A s)
    (hm : m ∈ ExtY.interval i x) (hz : rejoin y t ∈ coreTags x A m s) :
    freeRange x (height T) t.1 ∧ freeRange x (height T) t.2.1 ∧ freeRange x (height T) t.2.2 := by
  obtain ⟨hp,hu,he,h1,_,_,hg⟩ := active_geometry hl hx hA hs hm hz
  obtain ⟨hd,hf,hh⟩ := kept_parts hy hz
  rw [←he] at h1
  have hx' : 0 < x := by omega
  have hA' : 4 ≤ A := by omega
  refine ⟨free_axis hx' hA' hp (hu 1) (hu 2) h1 (hg 1) (hg 2) (hg 0) hd rfl,
    free_axis hx' hA' hp (hu 0) (hu 2) ?_ (hg 0) (hg 2) (hg 1) hf rfl,
    free_axis hx' hA' hp (hu 0) (hu 1) ?_ (hg 0) (hg 1) (hg 2) hh rfl⟩
  · exact h1.trans_eq (by ring)
  exact h1.trans_eq (by ring)

def centerRange (x R j : ℕ) :=
  (x:ℝ)^(0.125:ℝ) ≤ center R j ∧ center R j ≤ (x:ℝ)^(0.5:ℝ)

theorem center_range (hx : 1 < x) (h8 : (8:ℝ) ≤ (x:ℝ)^(0.001:ℝ)) (hR : 1 ≤ R)
    (ha : a ≤ 0.43662) (hu : sample R j u ≠ 0) (hr : freeRange x a u) :
    centerRange x R j := by
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have h1 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ (x:ℝ)^(0.125:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ (x:ℝ)^a by positivity)
  rw [←Real.rpow_add (by positivity)] at h1 h2
  have h3 := h1.trans (Real.rpow_le_rpow_of_exponent_le hx'.le
    (show (0.001:ℝ)+0.125 ≤ 1-2*a by linarith))
  have h4 := h2.trans (Real.rpow_le_rpow_of_exponent_le hx'.le
    (show (0.001:ℝ)+a ≤ 0.5 by linarith))
  obtain ⟨h5,h6⟩ := sample_size hR hu
  exact ⟨by linarith [hr.1],by linarith [hr.2,Nat.cast_nonneg (α:=ℝ) u]⟩

theorem kept_centers (hl : ExtY.Legal T j k) (ha : height T ≤ 0.43662) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ A R : ℕ, 44 ≤ A → 1 ≤ R →
    ∀ s ∈ activeTriples T i x A, ∀ b : Coords, (kept T i x A R s b).Nonempty →
      centerRange x R b.1 ∧ centerRange x R b.2.1 ∧ centerRange x R b.2.2 := by
  filter_upwards [eventually_ge_atTop 168,((tendsto_rpow_atTop
    (by norm_num : (0:ℝ) < 0.001)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 8)] with x hx h8
  rintro A R hA hR s hs b ⟨y,hy⟩
  obtain ⟨hy,t,ht,m,hm,hz⟩ := mem_filter.mp hy
  obtain ⟨hu,hv,hw⟩ := original_free hl hx hA hs hy hm hz
  obtain ⟨h1,h2,h3⟩ := grid_data ht
  exact ⟨center_range (by omega) h8 hR ha h1 hu,center_range (by omega) h8 hR ha h2 hv,
    center_range (by omega) h8 hR ha h3 hw⟩

#print axioms original_free
#print axioms center_range
#print axioms kept_centers
end PrimeGap37.PreUX
