import Target168GateAuditIntegers
section


/-! target168_gateaudit_price.md §15. The finite dual checks needed
to pass from a facet certificate to the actual barycentric cells. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)


def plane (u v : cube (n+1)) := ∑ j, u j * v j

structure FacetCell (n : ℕ) where
  v : vertices n
  l : vertices n
  norm : normalized v
  check : ∀ i j, plane (l i) (v j) = if j = i then 1 else 0
  back : ∀ i j, (∑ r, l r i * v r j) = if i = j then 1 else 0

def loc (c : FacetCell n) (z : cube (n+1)) := fun i => plane (c.l i) z
def cellContains (c : FacetCell n) (z : cube (n+1)) := ∀ i, 0 ≤ loc c z i
def path (y z : cube (n+1)) (t : ℝ) := fun i => (1-t)*y i + t*z i

theorem plane_path (u y z : cube (n+1)) (t : ℝ) :
    plane u (path y z t) = (1-t)*plane u y + t*plane u z := by
  simp only [plane,path,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem loc_path (c : FacetCell n) (y z : cube (n+1)) (i : Fin (n+1)) (t : ℝ) :
    loc c (path y z t) i = (1-t)*loc c y i + t*loc c z i := plane_path _ _ _ _

theorem loc_path_cont (c : FacetCell n) (y z : cube (n+1)) (i : Fin (n+1)) :
    Continuous (fun t => loc c (path y z t) i) := by
  simp_rw [loc_path]
  fun_prop

theorem path_start (y z : cube (n+1)) : path y z 0 = y := by ext; simp [path]
theorem path_end (y z : cube (n+1)) : path y z 1 = z := by ext; simp [path]

theorem plane_avg (u w : cube (n+1)) (v : vertices n) :
    plane u (average w v) = ∑ r, w r * plane u (v r) := by
  simp only [plane,average,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem loc_avg (c : FacetCell n) (w : cube (n+1)) :
    loc c (average w c.v) = w := by
  funext i
  simp [loc,plane_avg,c.check]

theorem avg_loc (c : FacetCell n) (z : cube (n+1)) :
    average (loc c z) c.v = z := by
  funext j
  simp only [average,loc,plane,sum_mul]
  rw [sum_comm]
  have e (i : Fin (n+1)) :
      (∑ r, c.l r i * z i * c.v r j) = z i * (if i = j then 1 else 0) := by
    rw [←c.back,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp [e]

theorem recover_plane (c : FacetCell n) (u z : cube (n+1)) :
    plane u z = ∑ r, loc c z r * plane u (c.v r) := by
  simpa only [avg_loc] using plane_avg u (loc c z) c.v

theorem loc_mass (c : FacetCell n) (z : cube (n+1)) :
    (∑ r, loc c z r) = ∑ i, z i := by
  have hz := congrArg (fun v : cube (n+1) => ∑ j, v j) (avg_loc c z)
  change (∑ j, ∑ r, loc c z r * c.v r j) = _ at hz
  rw [sum_comm] at hz
  simpa only [←mul_sum,c.norm _,mul_one] using hz

theorem holds_in_shell {c : FacetCell n} (y : cube n) (hc : cellContains c (finish y)) :
    y ∈ shell c.v := by
  have he := (loc_mass c (finish y)).trans (finish_sum y)
  refine ⟨firstN _,standard_bary he hc,?_⟩
  funext i
  rw [chart,finish_firstN he,avg_loc]
  simp only [finish,append,Fin.snoc_castSucc]

#print axioms plane_path
#print axioms loc_path
#print axioms loc_path_cont
#print axioms path_start
#print axioms path_end
#print axioms plane_avg
#print axioms loc_avg
#print axioms avg_loc
#print axioms recover_plane
#print axioms loc_mass
#print axioms holds_in_shell
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §15. A segment from a fixed point
hits no codimension-two intersections for almost every endpoint. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)


theorem plane_null {u v : cube (n+1)} (hv : plane u v ≠ 0) :
    ∀ᵐ y : cube n, plane u (finish y) ≠ 0 := by
  by_cases h : ∃ i j, u i ≠ u j
  · apply ae_iff.mpr
    simp only [not_not]
    exact snoc_affine_boundary_null u 0 h
  push Not at h
  have hu : u 0 ≠ 0 := by
    intro hz
    apply hv
    unfold plane
    exact sum_eq_zero fun i _ => by rw [h i 0,hz,zero_mul]
  exact .of_forall fun y => by
    have he : plane u (finish y) = u 0 := by
      calc
        _ = ∑ i, u 0 * finish y i := sum_congr rfl fun i _ => by rw [h i 0]
        _ = _ := by rw [←mul_sum,finish_sum,mul_one]
    rwa [he]

def transverse (c : FacetCell n) (y z : cube (n+1)) :=
  ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t →
    loc c (path y z t) i = 0 → loc c (path y z t) j ≠ 0

theorem cross_plane (c : FacetCell n) (y z : cube (n+1)) (i j : Fin (n+1)) :
    plane (fun r => loc c y i * c.l j r - loc c y j * c.l i r) z =
      loc c y i * loc c z j - loc c y j * loc c z i := by
  unfold loc plane
  simp only [sub_mul,sum_sub_distrib]
  rw [mul_sum,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem transverse_pair (c : FacetCell n) (y : cube (n+1)) (i j : Fin (n+1)) :
    ∀ᵐ x : cube n, i ≠ j → ∀ t : ℝ, 0 < t →
        loc c (path y (finish x) t) i = 0 → loc c (path y (finish x) t) j ≠ 0 := by
  by_cases h : i = j
  · exact .of_forall (fun _ he => (he h).elim)
  by_cases hi : loc c y i = 0
  · have hv : plane (c.l i) (c.v i) ≠ 0 := by simp [c.check]
    filter_upwards [plane_null hv] with x hx
    intro _ t ht ei
    rw [loc_path,hi,mul_zero,zero_add] at ei
    exact (hx ((mul_eq_zero.mp ei).resolve_left ht.ne')).elim
  let u : cube (n+1) := fun r => loc c y i * c.l j r - loc c y j * c.l i r
  have hv : plane u (c.v j) ≠ 0 := by
    rw [show plane u (c.v j) = _ from cross_plane c y (c.v j) i j]
    simpa only [loc,c.check,ite_true,ite_eq_right (Ne.symm h),mul_zero,mul_one,sub_zero] using hi
  filter_upwards [plane_null hv] with x hx
  intro _ t ht ei ej
  apply hx
  rw [show plane u (finish x) = _ from cross_plane c y (finish x) i j]
  rw [loc_path] at ei ej
  apply (mul_eq_zero.mp (show t * (loc c y i * loc c (finish x) j -
      loc c y j * loc c (finish x) i) = 0 from ?_)).resolve_left ht.ne'
  linear_combination loc c y i * ej - loc c y j * ei

theorem transverse_ae (c : FacetCell n) (y : cube (n+1)) :
    ∀ᵐ z : cube n, transverse c y (finish z) :=
  eventually_all.mpr (fun i => eventually_all.mpr (transverse_pair c y i))

#print axioms plane_null
#print axioms cross_plane
#print axioms transverse_pair
#print axioms transverse_ae
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §15. An interior face is checked by
the common vertices and one strict opposite-side test. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open SwitchFiveIntegral (measurableSet_simplex isCompact_simplex volume_simplex setIntegral_affine)


def wall (H : Set (cube (n+1))) (c : FacetCell n) (i : Fin (n+1)) :=
  ∃ u ∈ H, ∀ j ≠ i, plane u (c.v j) = 0

def nearFace (c d : FacetCell n) (i j : Fin (n+1)) :=
  (∀ r ≠ i, ∃ s ≠ j, c.v r = d.v s) ∧
  (∀ s ≠ j, ∃ r ≠ i, d.v s = c.v r) ∧
  loc d (c.v i) j < 0

def glued {α : Type} (H : Set (cube (n+1))) (C : α → FacetCell n) :=
  ∀ a i, wall H (C a) i ∨ ∃ b j, nearFace (C a) (C b) i j

def weakRoom (H : Set (cube (n+1))) (p : cube (n+1)) := ∀ u ∈ H, 0 ≤ plane u p
def openRoom (H : Set (cube (n+1))) (p : cube (n+1)) := ∀ u ∈ H, 0 < plane u p

theorem room_path {H : Set (cube (n+1))} {y z : cube (n+1)} {t : ℝ}
    (hy : weakRoom H y) (hz : openRoom H z) (ht : 0 < t) (hle : t ≤ 1) :
    openRoom H (path y z t) := by
  intro u hu
  rw [plane_path]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hle) (hy u hu))
    (mul_pos ht (hz u hu))

variable {c d : FacetCell n} {i j : Fin (n+1)} {p : cube (n+1)}

theorem plane_wall (u : cube (n+1)) (h : ∀ r ≠ i, plane u (c.v r) = 0) :
    plane u p = loc c p i * plane u (c.v i) := by
  rw [recover_plane c u p]
  exact sum_eq_single_of_mem i (mem_univ _) fun r _ hri => by rw [h r hri,mul_zero]

theorem wall_ne {H : Set (cube (n+1))} (hw : wall H c i) (hp : openRoom H p) :
    loc c p i ≠ 0 := by
  obtain ⟨u,hu,hw⟩ := hw
  intro he
  have h := hp u hu
  rw [plane_wall u hw,he,zero_mul] at h
  exact lt_irrefl _ h

theorem other_side (h : nearFace c d i j) (z : cube (n+1)) :
    loc d z j = loc c z i * loc d (c.v i) j := by
  refine plane_wall (d.l j) ?_
  intro r hr
  obtain ⟨s,hs,he⟩ := h.1 r hr
  rw [he,d.check,ite_eq_right hs]

theorem common_pos (h : nearFace c d i j) (hi : loc c p i = 0)
    (hp : ∀ r ≠ i, 0 < loc c p r) (s : Fin (n+1)) (hs : s ≠ j) :
    0 < loc d p s := by
  obtain ⟨r,hr,he⟩ := h.2.1 s hs
  change 0 < plane (d.l s) p
  rw [recover_plane c]
  apply sum_pos'
  · intro a _
    by_cases ha : a = i
    · rw [ha,hi,zero_mul]
    obtain ⟨b,_,he'⟩ := h.1 a ha
    rw [he',d.check]
    exact mul_nonneg (hp a ha).le (by split <;> norm_num)
  refine ⟨r,mem_univ _,?_⟩
  rw [←he,d.check,ite_eq_left rfl,mul_one]
  exact hp r hr

theorem covers_two (h : nearFace c d i j)
    (hc : ∀ r ≠ i, 0 < loc c p r) (hd : ∀ s ≠ j, 0 < loc d p s) :
    cellContains c p ∨ cellContains d p := by
  rcases le_total 0 (loc c p i) with he|he
  · left
    intro r
    by_cases hr : r = i
    · exact hr.symm ▸ he
    exact (hc r hr).le
  right
  intro s
  by_cases hs : s = j
  · rw [hs,other_side h]
    exact mul_nonneg_of_nonpos_of_nonpos he h.2.2.le
  exact (hd s hs).le

#print axioms room_path
#print axioms plane_wall
#print axioms wall_ne
#print axioms other_side
#print axioms common_pos
#print axioms covers_two
end
end PrimeGap37.GateAuditSpectrum

end
