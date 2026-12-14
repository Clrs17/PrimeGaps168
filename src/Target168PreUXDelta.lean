import Target168PreUXMiddleRange
import Target168PreUXCost

/-! Uniform piecewise Lipschitz control for the literal middle,
P and Q labels. Constants do not depend on modulus, box or x. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX

structure Near (δ M u v : ℝ) : Prop where
  left : |u| ≤ M
  right : |v| ≤ M
  diff : |u-v| ≤ M*δ

namespace Near
variable {δ M N u v w z : ℝ}

theorem nonneg (h : Near δ M u v) : 0 ≤ M := (abs_nonneg u).trans h.left

theorem weaken (h : Near δ M u v) (hd : 0 ≤ δ) (hl : M ≤ N) : Near δ N u v :=
  ⟨h.left.trans hl,h.right.trans hl,h.diff.trans (mul_le_mul_of_nonneg_right hl hd)⟩

theorem const (u : ℝ) (hd : 0 ≤ δ) : Near δ |u| u u :=
  ⟨le_rfl,le_rfl,by rw [sub_self,abs_zero]; positivity⟩

theorem zero (hd : 0 ≤ δ) (hm : 0 ≤ M) : Near δ M 0 0 := by
  exact (const 0 hd).weaken hd (by simpa using hm)

theorem add (h : Near δ M u v) (g : Near δ N w z) : Near δ (M+N) (u+w) (v+z) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.left g.left),
    (abs_add_le _ _).trans (add_le_add h.right g.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.diff g.diff)

theorem neg (h : Near δ M u v) : Near δ M (-u) (-v) := by
  refine ⟨by simpa using h.left,by simpa using h.right,?_⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact h.diff

theorem sub (h : Near δ M u v) (g : Near δ N w z) : Near δ (M+N) (u-w) (v-z) :=
  h.add g.neg

theorem mul (h : Near δ M u v) (g : Near δ N w z) : Near δ (2*M*N) (u*w) (v*z) := by
  have hm := h.nonneg
  have hn := g.nonneg
  have hh : M*N ≤ 2*M*N := by nlinarith
  refine ⟨by rw [abs_mul]; exact (mul_le_mul h.left g.left (abs_nonneg _) hm).trans hh,
    by rw [abs_mul]; exact (mul_le_mul h.right g.right (abs_nonneg _) hm).trans hh,?_⟩
  rw [show u*w-v*z = (u-v)*w+v*(w-z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul h.diff g.left (abs_nonneg _) ((abs_nonneg _).trans h.diff))
    (mul_le_mul h.right g.diff (abs_nonneg _) hm)).trans_eq ?_
  ring

theorem max_zero (h : Near δ M u v) : Near δ M (max u 0) (max v 0) := by
  have ha := abs_le.mp h.left
  have hb := abs_le.mp h.right
  have hc := abs_le.mp h.diff
  have hu : max u 0 = u ∨ max u 0 = 0 := max_choice _ _
  have hv : max v 0 = v ∨ max v 0 = 0 := max_choice _ _
  have h1 := le_max_left u 0
  have h2 := le_max_left v 0
  have h3 := le_max_right u 0
  have h4 := le_max_right v 0
  constructor <;> rw [abs_le] <;> rcases hu with hu|hu <;>
    rcases hv with hv|hv <;> constructor <;> linarith [h.nonneg]

theorem div_const (h : Near δ M u v) (c : ℝ) (hd : 0 ≤ δ) :
    Near δ (2*M*|c⁻¹|) (u/c) (v/c) := by
  simp only [div_eq_mul_inv]
  exact h.mul (const _ hd)

theorem inv (h : Near δ M u v) (hd : 0 ≤ δ) (hu : 0.004 ≤ u) (hv : 0.004 ≤ v) :
    Near δ (250+M*250^2) u⁻¹ v⁻¹ := by
  have h1 : 0 < u := by linarith
  have h2 : 0 < v := by linarith
  have hm := h.nonneg
  have hl : |u⁻¹| ≤ 250 := by
    rw [abs_of_pos (by positivity),inv_le_iff_one_le_mul₀ h1]; linarith
  have hr : |v⁻¹| ≤ 250 := by
    rw [abs_of_pos (by positivity),inv_le_iff_one_le_mul₀ h2]; linarith
  refine ⟨hl.trans (by linarith),hr.trans (by linarith),?_⟩
  rw [show u⁻¹-v⁻¹ = (v-u)*u⁻¹*v⁻¹ by field_simp,abs_mul,abs_mul,abs_sub_comm v u]
  refine (mul_le_mul (mul_le_mul h.diff hl (abs_nonneg _) (by positivity))
    hr (abs_nonneg _) (by positivity)).trans ?_
  linarith

theorem total {ι : Type*} {s : Finset ι} {U V : ι → ℝ} (hd : 0 ≤ δ) (hm : 0 ≤ M)
    (h : ∀ i ∈ s, Near δ M (U i) (V i)) (hc : (s.card:ℝ) ≤ N) :
    Near δ (N*M) (∑ i ∈ s, U i) (∑ i ∈ s, V i) := by
  refine ⟨(bound_by_card _ _ fun i hi => (h i hi).left).trans
    (mul_le_mul_of_nonneg_right hc hm),
    (bound_by_card _ _ fun i hi => (h i hi).right).trans (mul_le_mul_of_nonneg_right hc hm),?_⟩
  rw [←sum_sub_distrib,mul_assoc]
  exact (bound_by_card _ _ fun i hi => (h i hi).diff).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

theorem branch {P Q : Prop} [Decidable P] [Decidable Q] (hd : 0 ≤ δ) (hm : 0 ≤ M)
    (e : P ↔ Q) (h : P → Near δ M u v) :
    Near δ M (if P then u else 0) (if Q then v else 0) := by
  by_cases hp : P
  · rw [ite_eq_left hp,ite_eq_left (e.mp hp)]; exact h hp
  rw [ite_eq_right hp,ite_eq_right (mt e.mpr hp)]
  exact zero hd hm

#print axioms mul
#print axioms inv
#print axioms total
#print axioms branch
end Near
end PrimeGap37.PreUX

end

/-! Transport the actual slots by a bijection, including subsets,
strict tests and erasures. In particular the upper test is genuinely
at 1-a and is not moved to a complementary subset. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughLabel (a lam zeta edge small)
open RoughInner (wt mass)
variable {x k p : ℕ} {δ : ℝ} {F D : Finset ℕ} {e : ℕ ↪ ℕ}

def faces : Finset ℝ := {0.089,0.2,0.4} ∪
  (range 18).biUnion (fun k => {a k,lam k,edge k,zeta k,1-a k})

theorem face_row (hk : k < 18) :
    a k ∈ faces ∧ lam k ∈ faces ∧ edge k ∈ faces ∧ zeta k ∈ faces ∧ 1-a k ∈ faces := by
  have h : {a k,lam k,edge k,zeta k,1-a k} ⊆ faces :=
    fun _ hu => mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨k,mem_range.mpr hk,hu⟩))
  exact ⟨h (by simp),h (by simp),h (by simp),h (by simp),h (by simp)⟩

def subsetEmb (e : ℕ ↪ ℕ) : Finset ℕ ↪ Finset ℕ := ⟨map e,map_injective e⟩

theorem subsets (e : ℕ ↪ ℕ) (F : Finset ℕ) :
    (F.map e).powerset = F.powerset.map (subsetEmb e) := by
  rw [map_eq_image,powerset_image,map_eq_image]
  exact congrArg (fun f => F.powerset.image f) (funext (fun S => (map_eq_image e S).symm))

theorem all_map {P : ℕ → Prop} : (∀ p ∈ F.map e, P p) ↔ (∀ p ∈ F, P (e p)) := by
  constructor
  · exact fun h _ hp => h _ (mem_map.mpr ⟨_,hp,rfl⟩)
  intro h p hp
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
  exact h q hq

theorem ex_map {P : ℕ → Prop} : (∃ p ∈ F.map e, P p) ↔ (∃ p ∈ F, P (e p)) := by
  simp only [Finset.mem_map]
  grind

theorem subset_map_all {P : Finset ℕ → Prop} :
    (∀ D ⊆ F.map e, P D) ↔ (∀ D ⊆ F, P (D.map e)) := by
  constructor
  · exact fun h D hD => h _ (map_subset_map.mpr hD)
  intro h D hD
  have h' := mem_powerset.mpr hD
  rw [subsets] at h'
  obtain ⟨U,hU,rfl⟩ := mem_map.mp h'
  exact h U (mem_powerset.mp hU)

structure SameFaces (x : ℕ) (δ : ℝ) (e : ℕ ↪ ℕ) (F : Finset ℕ) : Prop where
  pos : 0 ≤ δ
  count : F.card ≤ 11
  slots : ∀ p ∈ F, Near δ 2 (wt x p) (wt x (e p))
  low : ∀ D ⊆ F, ∀ y ∈ faces, mass x D < y ↔ mass x (D.map e) < y
  high : ∀ D ⊆ F, ∀ y ∈ faces, y < mass x D ↔ y < mass x (D.map e)

namespace SameFaces
variable (h : SameFaces x δ e F)
include h

theorem restrict (hd : D ⊆ F) : SameFaces x δ e D :=
  ⟨h.pos,(card_le_card hd).trans h.count,fun p hp => h.slots p (hd hp),
    fun U hU => h.low U (hU.trans hd),fun U hU => h.high U (hU.trans hd)⟩

theorem tag (hp : p ∈ F) {z : ℝ} (hz : z ∈ faces) : wt x p < z ↔ wt x (e p) < z := by
  simpa [mass] using h.low {p} (singleton_subset_iff.mpr hp) z hz

theorem above (hp : p ∈ F) {z : ℝ} (hz : z ∈ faces) : z < wt x p ↔ z < wt x (e p) := by
  simpa [mass] using h.high {p} (singleton_subset_iff.mpr hp) z hz

theorem lower (hk : k < 18) :
    (∀ p ∈ F, lam k ≤ wt x p) ↔ (∀ p ∈ F.map e, lam k ≤ wt x p) := by
  rw [all_map]
  exact forall_congr' fun p => forall_congr' fun hp =>
    by simpa only [not_lt] using not_congr (h.tag hp (face_row hk).2.1)

theorem test (hk : k < 18) : small k x F ↔ small k x (F.map e) :=
  h.low _ Subset.rfl _ (face_row hk).1

theorem near_mass : Near δ (11*2) (mass x F) (mass x (F.map e)) := by
  rw [mass,mass,sum_map]
  exact Near.total h.pos (by norm_num) h.slots (by exact_mod_cast h.count)

#print axioms restrict
#print axioms lower
#print axioms test
#print axioms near_mass
end SameFaces
end PrimeGap37.PreUX

end

/-! Integer-level gates in the actual test functions. Every upper
inequality is preserved with its original strictness. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX.SameFaces
open RoughLabel (a lam zeta edge small minimalThree removable admissible colour three)
open RoughInner (mass wt)
variable {x k : ℕ} {δ : ℝ} {F U V : Finset ℕ} {e : ℕ ↪ ℕ}
variable (h : SameFaces x δ e F)
include h

theorem gap_face (hk : k < 18) :
    (∀ D ⊆ F, small k x D ∨ 1-a k < mass x D) ↔
    (∀ D ⊆ F.map e, small k x D ∨ 1-a k < mass x D) := by
  conv_rhs => rw [subset_map_all]
  exact forall_congr' fun D => forall_congr' fun hD =>
    or_congr ((h.restrict hD).test hk) (h.high D hD _ (face_row hk).2.2.2.2)

theorem minimal (hk : k < 18) :
    minimalThree k x F ↔ minimalThree k x (F.map e) := by
  unfold minimalThree
  rw [card_map,all_map]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun _ => ?_
  rw [←map_erase]
  exact (h.restrict (erase_subset _ _)).test hk

theorem removed (hk : k < 18) :
    removable k x F ↔ removable k x (F.map e) := by
  unfold removable
  rw [ex_map]
  refine exists_congr fun p => and_congr_right fun hp => ?_
  rw [←map_erase]
  exact and_congr (h.tag hp (face_row hk).2.2.2.1) ((h.restrict (erase_subset _ _)).test hk)

theorem allowed (hk : k < 18) (hU : SameFaces x δ e U) (hV : SameFaces x δ e V) :
    admissible k x U V F ↔ admissible k x (U.map e) (V.map e) (F.map e) := by
  have he := (face_row hk).2.2.1
  simp only [admissible,map_nonempty,min_lt_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (hU.test hk) (and_congr (hV.test hk) (and_congr (h.test hk)
      (or_congr Iff.rfl (or_congr (hU.low _ Subset.rfl _ he)
      (or_congr (hV.low _ Subset.rfl _ he) (h.low _ Subset.rfl _ he)))))))))

theorem colour_eq (hk : k < 18) (hU : SameFaces x δ e U) (hV : SameFaces x δ e V) :
    colour k x U V F = colour k x (U.map e) (V.map e) (F.map e) := by
  simp only [colour,h.allowed hk hU hV]

theorem three_eq (hk : k < 18) : three k x F = three k x (F.map e) := by
  unfold three
  rw [subsets,sum_map]
  refine sum_congr rfl fun A hA => ?_
  change _ = ∑ B ∈ (F.map e \ A.map e).powerset,
      colour k x (A.map e) B ((F.map e \ A.map e) \ B)
  rw [←Finset.map_sdiff,subsets,sum_map]
  refine sum_congr rfl fun B hB => ?_
  change _ = colour k x (A.map e) (B.map e) ((F \ A).map e \ B.map e)
  rw [←Finset.map_sdiff]
  exact (h.restrict (sdiff_subset.trans sdiff_subset)).colour_eq hk
    (h.restrict (mem_powerset.mp hA)) (h.restrict ((mem_powerset.mp hB).trans sdiff_subset))

theorem group_count {t : ℝ} (ht : t ∈ faces) :
    (groupList x t F).card = (groupList x t (F.map e)).card := by
  have he : groupList x t (F.map e) = (groupList x t F).map (subsetEmb e) := by
    unfold groupList
    rw [subsets,Finset.filter_map,Finset.map_inj]
    refine filter_congr fun A hA => ?_
    change (t ≤ mass x (A.map e) ∧ t ≤ mass x (F.map e \ A.map e)) ↔ _
    rw [←Finset.map_sdiff]
    exact and_congr (by simpa only [not_lt] using not_congr (h.low _ (mem_powerset.mp hA) _ ht).symm)
      (by simpa only [not_lt] using not_congr (h.low (F \ A) sdiff_subset _ ht).symm)
  rw [he,card_map]

#print axioms gap_face
#print axioms minimal
#print axioms removed
#print axioms three_eq
#print axioms group_count
end PrimeGap37.PreUX.SameFaces

end

/-! Fixed constants for the actual affine terms and inversion,
including the discontinuous high-row single-prime edge. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughLabel (a lam edge single inversion coeff mark lowCharge alphaBeta)
open RoughInner (wt mass)
variable {x k p : ℕ} {δ : ℝ} {F D : Finset ℕ} {e : ℕ ↪ ℕ}

def oneCap (k : ℕ) :=
  |coeff k 0| + 2*|5*coeff k 1| *(2+|(0.3:ℝ)|) +
    2*|5*coeff k 2| *(2+|edge k|) + |coeff k 3|
def invCap (k : ℕ) := 2*(1 + 11*oneCap k)
def lowCap (k : ℕ) :=
  |(alphaBeta[k-1]!).1 / (100:ℝ)| +
    2*|(alphaBeta[k-1]!).2 / (100:ℝ) / (5*a k-2)| *(11*2+|(3:ℝ)/5|) + |(6:ℝ)|
def markCap (k : ℕ) := lowCap k + ∑ j ∈ range 9, |coeff k j|

theorem sign_cap (r : ℕ) (hd : 0 ≤ δ) : Near δ 1 ((-1:ℝ)^r) ((-1:ℝ)^r) := by
  simpa using Near.const ((-1:ℝ)^r) hd

theorem oneCap_pos (k : ℕ) : 0 ≤ oneCap k := by unfold oneCap; positivity
theorem invCap_pos (k : ℕ) : 0 ≤ invCap k := by unfold invCap; have := oneCap_pos k; positivity
theorem lowCap_pos (k : ℕ) : 0 ≤ lowCap k := by unfold lowCap; positivity
theorem markCap_pos (k : ℕ) : 0 ≤ markCap k :=
  add_nonneg (lowCap_pos _) (sum_nonneg fun _ _ => abs_nonneg _)

namespace SameFaces
variable (h : SameFaces x δ e F)
include h

theorem atom (hk : k < 18) (hp : p ∈ F) :
    Near δ (oneCap k) (single k (wt x p)) (single k (wt x (e p))) := by
  unfold single
  by_cases h5 : k ≤ 5
  · simp only [ite_eq_left h5]; exact Near.zero h.pos (oneCap_pos _)
  simp only [ite_eq_right h5]
  have h1 := h.slots p hp
  have hc := h.pos
  exact (((Near.const _ hc).add ((Near.const _ hc).mul (h1.sub (Near.const _ hc)))).add
    ((Near.const _ hc).mul (h1.sub (Near.const _ hc)).max_zero)).add
      (Near.branch hc (abs_nonneg _) (h.tag hp (face_row hk).2.2.1)
        (fun _ => Near.const _ hc))

theorem invert (hk : k < 18) :
    Near δ (invCap k) (inversion k x F) (inversion k x (F.map e)) := by
  unfold inversion
  rw [card_map,sum_map]
  have hh := Near.total h.pos (oneCap_pos k) (fun i hi => h.atom hk (p:=i) hi) (s:=F) (N:=11) (by exact_mod_cast h.count)
  have h1 : Near δ 1 1 1 := by simpa using Near.const (1:ℝ) h.pos
  simpa only [invCap,mul_one] using (sign_cap F.card h.pos).mul (h1.sub hh)

theorem low_near (k : ℕ) :
    Near δ (lowCap k) (lowCharge k x F) (lowCharge k x (F.map e)) := by
  have hc := h.pos
  exact ((Near.const _ hc).add ((Near.const _ hc).mul
    (h.near_mass.sub (Near.const _ hc)))).sub (Near.const _ hc)

theorem mark_near (hk : k < 18) :
    Near δ (markCap k) (mark k x F) (mark k x (F.map e)) := by
  unfold mark
  have hc := h.pos
  have hm := markCap_pos k
  by_cases h5 : k ≤ 5
  · simp only [ite_eq_left h5]
    exact Near.branch hc hm (h.minimal hk) fun _ =>
      (h.low_near k).weaken hc (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
  simp only [ite_eq_right h5,card_map]
  refine Near.branch hc hm (and_congr Iff.rfl (and_congr Iff.rfl (h.removed hk))) fun h' => ?_
  have hh : F.card + 3 ∈ range 9 := mem_range.mpr (by omega)
  exact (Near.const _ hc).weaken hc ((single_le_sum (f:=fun j => |coeff k j|)
    (fun _ _ => abs_nonneg _) hh).trans (le_add_of_nonneg_left (lowCap_pos k)))

#print axioms atom
#print axioms invert
#print axioms low_near
#print axioms mark_near
end SameFaces
end PrimeGap37.PreUX
