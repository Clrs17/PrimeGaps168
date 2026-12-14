import Mathlib.Analysis.Real.Pi.Bounds
import PrimeGaps186
import Target168HelmHighLoss
import Target168HelmProjection
import Target168Helmert
import Target168Extract186

section


/-!
  research/dhl38/target168_helmcert_method.md §§1,4.
  These finite statements concern the actual 37-axis Helmert tensors and the
  numerical implication for the two multipliers in target168_helmcert_price.json.
  Arb/C input enclosures and Song--Yue harmonic limits are separate inputs.
-/

open Finset
open scoped InnerProductSpace

namespace PrimeGap37.Helmert

noncomputable section

def synthesis {N : ℕ} (A : Finset Tag) (c : Tag → ℝ) (x : Point N) : ℝ :=
  ∑ j ∈ A, c j * tensor j x

theorem erase_synthesis {N L : ℕ} (A : Finset Tag)
    (ha : ∀ j ∈ A, valid N L j) (c : Tag → ℝ) (i : Fin 37) (x : Point N) :
    ∑ a : Fin N, synthesis A c (Function.update x i a) = 0 := by
  unfold synthesis
  rw [sum_comm]
  exact sum_eq_zero fun j hj => by rw [← mul_sum, erase_tensor (ha j hj), mul_zero]

theorem synthesis_energy {N L : ℕ} (A : Finset Tag)
    (ha : ∀ j ∈ A, valid N L j) (c : Tag → ℝ) :
    ∑ x : Point N, (synthesis A c x)^2 = ∑ j ∈ A, c j ^ 2 := by
  classical
  have one (j : Tag) (hj : j ∈ A) :
      ∑ x : Point N, tensor j x * synthesis A c x = c j := by
    simp only [synthesis, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ l ∈ A, c l * (if j = l then (1 : ℝ) else 0) := by
        refine sum_congr rfl fun l hl => ?_
        simp_rw [mul_left_comm (tensor j _) (c l)]
        rw [← mul_sum, tensor_pair (ha j hj) (ha l hl)]
      _ = _ := by simp [hj]
  simp only [sq]
  conv_lhs => enter [2, x, 1]; unfold synthesis
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun j hj => by rw [← mul_sum, one j hj]

theorem synthesis_monotone {N L : ℕ} {A B : Finset Tag} (hs : B ⊆ A)
    (ha : ∀ j ∈ A, valid N L j) (c : Tag → ℝ) :
    ∑ x : Point N, (synthesis B c x)^2 ≤ ∑ x : Point N, (synthesis A c x)^2 := by
  rw [synthesis_energy A ha, synthesis_energy B (fun j hj => ha j (hs hj))]
  exact sum_le_sum_of_subset_of_nonneg hs fun j _ _ => sq_nonneg (c j)

theorem synthesis_tail {N L : ℕ} {A B : Finset Tag} (hs : B ⊆ A)
    (ha : ∀ j ∈ A, valid N L j) (c w : Tag → ℝ) {r : ℝ}
    (h : ∀ j ∈ A \ B, (c j)^2 ≤ r^2*(w j)^2) :
    ∑ x : Point N, (synthesis A c x - synthesis B c x)^2 ≤
      r^2 * ∑ j ∈ A, w j ^ 2 := by
  have sub : A \ B ⊆ A := sdiff_subset
  have diff (x : Point N) :
      synthesis A c x - synthesis B c x = synthesis (A \ B) c x := by
    unfold synthesis
    rw [← sum_sdiff_eq_sub hs]
  simp_rw [diff, synthesis_energy (A \ B) (fun j hj => ha j (sub hj))]
  calc
    _ ≤ ∑ j ∈ A \ B, r^2 * (w j)^2 := sum_le_sum h
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg sub fun j _ _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem actual_cut_index (s : ℕ) :
    ((1379373467 / 40960000000000 : ℝ) * ((s : ℝ)+37) ≤ 0.49999) ↔ s ≤ 14810 := by
  constructor
  · intro h
    by_contra! hn
    have ht : (14811 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 14811 ≤ s by omega)
    linarith
  · intro h
    have ht : (s : ℝ) ≤ 14810 := by exact_mod_cast h
    linarith

theorem actual_support (A : Finset Tag)
    (ha : ∀ j ∈ A, valid 2952 14810 j) (c : Tag → ℝ) (x : Point 2952)
    (hx : synthesis A c x ≠ 0) :
    (1379373467 / 40960000000000 : ℝ) * ∑ i, (((x i).val : ℝ) + 1) ≤ 0.49999 := by
  have hu : (∑ i, ((x i).val + 1)) ≤ 14847 := by
    by_contra! hn
    apply hx
    refine sum_eq_zero fun j hj => ?_
    have hz : tensor j x = 0 := by
      by_contra h
      exact hn.not_ge (physical_support (ha j hj) h)
    rw [hz, mul_zero]
  have cast : ∑ i, (((x i).val : ℝ)+1) ≤ 14847 := by exact_mod_cast hu
  linarith

theorem support_slacks :
    (2 * (0.49999 + 0.000005 : ℝ) = 0.99999) ∧
    (2 * (0.49999 : ℝ) < 1) ∧
    (2952 * (1379373467 / 40960000000000 : ℝ) < 0.1) := by norm_num

#print axioms erase_synthesis
#print axioms synthesis_energy
#print axioms synthesis_monotone
#print axioms synthesis_tail
#print axioms actual_cut_index
#print axioms actual_support
#print axioms support_slacks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem full_to_effective (F PF Z : H) {v : ℝ} (hv : ‖F-PF‖^2 ≤ v) :
    ⟪F-PF,Z⟫_ℝ^2 ≤ v*‖Z‖^2 := by
  have c := abs_real_inner_le_norm (F-PF) Z
  have a := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 c
  rw [sq_abs, mul_pow] at a
  exact a.trans (mul_le_mul_of_nonneg_right hv (sq_nonneg _))

theorem cut_loss (F Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hz : ‖Z₀-Z‖ ≤ 0.000000617*0.967) :
    ⟪F,Z₀-Z⟫_ℝ ≤ 0.000000596640 := by
  have h : ‖F‖ ≤ 1.000001 := by nlinarith
  exact ((le_abs_self _).trans (abs_real_inner_le_norm F (Z₀-Z))).trans
    ((mul_le_mul h hz (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem denominator_change (F PF Z₀ Z : H) {m g e v d r : ℝ}
    (hm : m ≤ ⟪F,Z₀⟫_ℝ) (hg : ‖Z‖^2 ≤ g) (he : ⟪F,Z₀-Z⟫_ℝ ≤ e)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ v*‖Z‖^2) (hv0 : 0 ≤ v) (hd : v*g ≤ d^2)
    (hd0 : 0 ≤ d) (hr : 0 ≤ r) :
    2*r*(m-e-d)-r^2*g ≤ ‖PF‖^2 - ‖PF-r • Z‖^2 := by
  have hh := hv.trans ((mul_le_mul_of_nonneg_left hg hv0).trans hd)
  have upper : ⟪F-PF,Z⟫_ℝ ≤ d := by nlinarith
  rw [inner_sub_right] at he
  rw [inner_sub_left] at upper
  have lower : m-e-d ≤ ⟪PF,Z⟫_ℝ := by linarith
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith [mul_le_mul_of_nonneg_left lower (show 0 ≤ 2*r by positivity),
    mul_le_mul_of_nonneg_left hg (sq_nonneg r)]

theorem original_absolute_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.000000617*0.967)
    (hm : 0.00076036468 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00076034569)
    (hv : ‖F-PF‖^2 ≤ 0.000027259501) :
    0.00049873405 < ‖PF‖^2 - ‖PF-(0.80989547 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000143967511) hm hg
    (cut_loss _ _ _ hF hZ) (full_to_effective _ _ _ hv) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  norm_num

theorem conditioned_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.000000617*0.967)
    (hm : 0.00076036468 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00076034569)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ 0.000009338603 * ‖Z‖^2) :
    0.00060012774 < ‖PF‖^2 - ‖PF-(0.88841587 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000084264860) hm hg
    (cut_loss _ _ _ hF hZ) hv (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num

theorem fine_conditioned_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.000000617*0.967)
    (hm : 0.00076036468 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00076034569)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ 0.000008655007 * ‖Z‖^2) :
    0.00060572486 < ‖PF‖^2 - ‖PF-(0.89254919 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000081122114) hm hg
    (cut_loss _ _ _ hF hZ) hv (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num

#print axioms full_to_effective
#print axioms cut_loss
#print axioms denominator_change
#print axioms original_absolute_credit
#print axioms conditioned_credit
#print axioms fine_conditioned_credit

end
end PrimeGap37.Helmert
end

section


/-!
  target168_helmcert_method.md §11. These are the actual 2952 cells of
  each of the 37 owners, with counting norm after the common rescaling.
-/

open Finset
namespace PrimeGap37.Helmert.Box
noncomputable section

abbrev Owner := Fin 37
abbrev Slot := Fin 2952
abbrev Grid := Point 2952
abbrev Table := Grid → ℝ

def δ (x y : Slot) : ℝ := if x=y then 1 else 0
def q (x y : Slot) : ℝ := -(2952:ℝ)⁻¹ + δ x y
def kernel (x y : Grid) : ℝ := ∏ i, q (x i) (y i)
def proj (f : Table) (x : Grid) : ℝ := ∑ y, kernel x y * f y
def keep (S : Finset Owner) (x : Grid) : (Sᶜ : Finset Owner) → Slot := fun i => x i
def erase (S : Finset Owner) (f : Table) (w : (Sᶜ : Finset Owner) → Slot) : ℝ :=
  ∑ x, if keep S x = w then f x else 0
def energy (S : Finset Owner) (f : Table) : ℝ :=
  ((2952:ℝ)⁻¹)^S.card * ∑ w, (erase S f w)^2
def null (z : Table) : Prop :=
  ∀ (i : Owner) (x : Grid), ∑ a, z (Function.update x i a) = 0

theorem q_symm (x y : Slot) : q x y = q y x := by
  simp [q,δ,eq_comm]

theorem q_idem (x y : Slot) : ∑ t, q x t * q y t = q x y := by
  simp only [q, add_mul, mul_add, sum_add_distrib]
  simp [δ, mul_ite, ite_mul, eq_comm]

theorem kernel_symm (x y : Grid) : kernel x y = kernel y x :=
  prod_congr rfl fun _ _ => q_symm _ _

theorem kernel_idem (x y : Grid) :
    ∑ t, kernel x t * kernel y t = kernel x y := by
  simp only [kernel, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (u : Slot) => q (x i) u * q (y i) u)]
  simp_rw [q_idem]

theorem proj_idem (f : Table) (x : Grid) : proj (proj f) x = proj f x := by
  simp only [proj, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul]
  exact congrArg (· * f y) (by simpa only [kernel_symm _ y] using kernel_idem x y)

theorem proj_pair (f g : Table) :
    ∑ x, proj f x * g x = ∑ y, f y * proj g y := by
  simp only [proj, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [kernel_symm x y]
  ring

theorem proj_norm (f : Table) :
    ∑ x, (proj f x)^2 = ∑ x, f x * proj f x := by
  simpa only [sq, proj_idem] using proj_pair f (proj f)

theorem keep_iff (S : Finset Owner) (x y : Grid) :
    keep S x = keep S y ↔ ∀ i, i ∉ S → x i = y i := by
  constructor
  · intro he i hi
    exact congrFun he ⟨i, mem_compl.mpr hi⟩
  · intro h
    exact funext fun i => h i (mem_compl.mp i.property)

theorem coincide (S : Finset Owner) (x y : Grid) :
    (∏ i ∈ univ \ S, δ (x i) (y i)) = if keep S x = keep S y then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun i hi => ite_eq_left ((keep_iff S x y).mp h i (mem_sdiff.mp hi).2)
  · rw [keep_iff] at h
    push Not at h
    obtain ⟨i,hi,ne⟩ := h
    exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,hi⟩) (ite_eq_right ne)

theorem kernel_expand (x y : Grid) : kernel x y =
    ∑ S ∈ (univ : Finset Owner).powerset, (-1:ℝ)^S.card * ((2952:ℝ)⁻¹)^S.card *
      (if keep S x = keep S y then 1 else 0) := by
  unfold kernel q
  rw [Finset.prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const, coincide, ← mul_pow, neg_one_mul]

theorem proj_expand (f : Table) (x : Grid) : proj f x =
    ∑ S ∈ (univ : Finset Owner).powerset, (-1:ℝ)^S.card * ((2952:ℝ)⁻¹)^S.card *
      erase S f (keep S x) := by
  simp only [proj, kernel_expand, sum_mul, erase, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun y _ => ?_
  simp [mul_assoc, eq_comm]

theorem erase_pair (f : Table) (S : Finset Owner) :
    ∑ x, f x * erase S f (keep S x) = ∑ w, (erase S f w)^2 := by
  conv_rhs =>
    simp only [sq]
    arg 2
    ext w
    lhs
    unfold erase
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun w x =>
     if keep S x = w then f x * erase S f w else 0)]
  simp

theorem alternating (f : Table) :
    ∑ x, (proj f x)^2 = ∑ S ∈ (univ : Finset Owner).powerset, (-1:ℝ)^S.card * energy S f := by
  rw [proj_norm]
  simp only [proj_expand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  unfold energy
  rw [← erase_pair, mul_sum, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem alternating_counts (f : Table) (w : ℕ → ℝ)
    (h : ∀ S : Finset Owner, energy S f = w S.card) :
    ∑ x, (proj f x)^2 = ∑ k ∈ range 38, (Nat.choose 37 k : ℝ)*((-1:ℝ)^k*w k) := by
  rw [alternating]
  simp_rw [h]
  rw [sum_powerset]
  simp_rw [sum_powersetCard _ _ (fun k => (-1:ℝ)^k*w k)]
  simp [nsmul_eq_mul]

def switch (i : Owner) : Equiv.Perm (Grid × Slot) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem erase_null {z : Table} (hz : null z) {S : Finset Owner} (hs : S.Nonempty)
    (w : (Sᶜ : Finset Owner) → Slot) : erase S z w = 0 := by
  obtain ⟨i,hi⟩ := hs
  have he (x : Grid) (a : Slot) : keep S (Function.update x i a) = keep S x := by
    refine (keep_iff _ _ _).mpr fun j hj => ?_
    exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
  have h := Equiv.sum_comp (switch i) (fun p => if keep S p.1 = w then z p.1 else (0:ℝ))
  simp only [Fintype.sum_prod_type,switch,Equiv.coe_fn_mk,he] at h
  have hh (x : Grid) :
      (∑ a, if keep S x = w then z (Function.update x i a) else (0:ℝ)) = 0 := by
    by_cases hxy : keep S x = w
    · simp only [hxy, ite_true]
      exact hz i x
    · simp [hxy]
  simp_rw [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold erase
  rw [← mul_sum, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)

theorem null_fixed {z : Table} (hz : null z) (x : Grid) : proj z x = z x := by
  rw [proj_expand, sum_eq_single (∅ : Finset Owner)]
  · have same (y : Grid) : keep ∅ y = keep ∅ x ↔ y=x := by
      rw [keep_iff]
      simp [funext_iff]
    simp [erase,same]
  · intro S _ hs
    rw [erase_null hz (nonempty_iff_ne_empty.mpr hs),mul_zero]
  · simp

theorem null_pair (f z : Table) (hz : null z) :
    ∑ x, proj f x * z x = ∑ y, f y * z y := by
  rw [proj_pair]
  simp_rw [null_fixed hz]

theorem null_bound (f z : Table) (hz : null z) :
    (∑ x, f x * z x)^2 ≤ (∑ x, (proj f x)^2) * ∑ x, (z x)^2 := by
  rw [← null_pair f z hz]
  exact sum_mul_sq_le_sq_mul_sq univ (proj f) z

theorem credit_upper (f g z : Table) (hz : null z)
    (ha : ∑ x, (proj f x)^2 ≤ 0.00333215)
    (hv : (∑ x, (f x - g x) * z x)^2 ≤ 0.000008655007 * ∑ x, (z x)^2) :
    2 * (∑ x, g x * z x) - ∑ x, (z x)^2 < 0.00368049 := by
  let B := ∑ x, (z x)^2
  have hb : 0 ≤ B := by unfold B; positivity
  have hs : (Real.sqrt B)^2 = B := Real.sq_sqrt hb
  have hf := (null_bound f z hz).trans (mul_le_mul_of_nonneg_right ha hb)
  have hh : (∑ x, f x * z x)^2 ≤ (0.057725 * Real.sqrt B)^2 := by
    refine hf.trans ?_
    rw [mul_pow, hs]
    exact mul_le_mul_of_nonneg_right (by norm_num) hb
  have hv' : (∑ x, (f x - g x) * z x)^2 ≤ (0.002942 * Real.sqrt B)^2 := by
    refine hv.trans ?_
    rw [mul_pow, hs]
    exact mul_le_mul_of_nonneg_right (by norm_num) hb
  have a := sq_le_sq.mp hh
  have b := sq_le_sq.mp hv'
  rw [abs_of_nonneg (by positivity : 0 ≤ 0.057725 * Real.sqrt B)] at a
  rw [abs_of_nonneg (by positivity : 0 ≤ 0.002942 * Real.sqrt B)] at b
  simp only [sub_mul, sum_sub_distrib] at b
  change 2 * (∑ x, g x * z x) - B < _
  linarith [(abs_le.mp a).2, (abs_le.mp b).1, sq_nonneg (Real.sqrt B - 0.060667)]

theorem owner_perm (S T : Finset Owner) (h : S.card = T.card) :
    ∃ e : Equiv.Perm Owner, ∀ i, i ∈ S ↔ e i ∈ T := by
  let e : S ≃ T := Finset.equivOfCardEq h
  have c : Fintype.card {i : Owner // i ∉ S} = Fintype.card {i : Owner // i ∉ T} := by
    rw [Fintype.card_subtype_compl (· ∈ S), Fintype.card_subtype_compl (· ∈ T)]
    simp [h]
  let g := Fintype.equivOfCardEq c
  refine ⟨(Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr e g).trans (Equiv.sumCompl (· ∈ T))), fun i => ?_⟩
  by_cases t : i ∈ S
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos t]
    exact iff_of_true t (e ⟨i,t⟩).property
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg t]
    exact iff_of_false t (g ⟨i,t⟩).property

def permute (e : Equiv.Perm Owner) : Equiv.Perm Grid where
  toFun x := fun i => x (e i)
  invFun x := fun i => x (e.symm i)
  left_inv := by intro x; ext i; simp
  right_inv := by intro x; ext i; simp

theorem energy_permute (f : Table) (hf : ∀ (e : Equiv.Perm Owner) x, f (permute e x) = f x)
    (S T : Finset Owner) (h : S.card = T.card) : energy S f = energy T f := by
  obtain ⟨e,he⟩ := owner_perm S T h
  have hk (x y : Grid) :
      keep S (permute e x) = keep S (permute e y) ↔ keep T x = keep T y := by
    rw [keep_iff, keep_iff]
    constructor
    · intro a i hi
      obtain ⟨j,rfl⟩ := e.surjective i
      exact a j (mt (he j).mp hi)
    · exact fun a i hi => a (e i) (mt (he i).mpr hi)
  unfold energy
  rw [h, ← erase_pair, ← erase_pair]
  apply congrArg (_ * ·)
  rw [← Equiv.sum_comp (permute e) (fun x => f x * erase S f (keep S x))]
  refine sum_congr rfl fun x _ => ?_
  rw [hf]
  apply congrArg (f x * ·)
  unfold erase
  rw [← Equiv.sum_comp (permute e) (fun y => if keep S y = keep S (permute e x) then f y else 0)]
  simp only [hk,hf]

#print axioms q_symm
#print axioms q_idem
#print axioms kernel_symm
#print axioms kernel_idem
#print axioms proj_idem
#print axioms proj_pair
#print axioms proj_norm
#print axioms keep_iff
#print axioms coincide
#print axioms kernel_expand
#print axioms proj_expand
#print axioms erase_pair
#print axioms alternating
#print axioms alternating_counts
#print axioms erase_null
#print axioms null_fixed
#print axioms null_pair
#print axioms null_bound
#print axioms credit_upper
#print axioms owner_perm
#print axioms energy_permute

end
end PrimeGap37.Helmert.Box
end

section


/-!
  target168_helmcert_rigidity.md §§1–3.
  The angular signatures, 8-cell representatives and integral left inverse
  are taken from target168_helmcert_rigidity.py. No native_decide is used.
-/

open Finset
namespace PrimeGap37.Helmert.Rigidity
noncomputable section
abbrev Row := Fin 22

def sig : Row → List ℕ := ![[],
  [2],
  [3],
  [4],
  [2,2],
  [5],
  [2,3],
  [6],
  [2,4],
  [3,3],
  [2,2,2],
  [7],
  [2,5],
  [3,4],
  [2,2,3],
  [8],
  [2,6],
  [3,5],
  [4,4],
  [2,2,4],
  [2,3,3],
  [2,2,2,2]]

def part : Row → List ℕ := ![[1,1,1,1,1,1,1,1],
  [2,1,1,1,1,1,1,0],
  [3,1,1,1,1,1,0,0],
  [4,1,1,1,1,0,0,0],
  [2,2,1,1,1,1,0,0],
  [5,1,1,1,0,0,0,0],
  [2,3,1,1,1,0,0,0],
  [6,1,1,0,0,0,0,0],
  [2,4,1,1,0,0,0,0],
  [3,3,1,1,0,0,0,0],
  [2,2,2,1,1,0,0,0],
  [7,1,0,0,0,0,0,0],
  [2,5,1,0,0,0,0,0],
  [3,4,1,0,0,0,0,0],
  [2,2,3,1,0,0,0,0],
  [8,0,0,0,0,0,0,0],
  [2,6,0,0,0,0,0,0],
  [3,5,0,0,0,0,0,0],
  [4,4,0,0,0,0,0,0],
  [2,2,4,0,0,0,0,0],
  [2,3,3,0,0,0,0,0],
  [2,2,2,2,0,0,0,0]]

def eval (i j : Row) : ℕ :=
  ((sig j).map (fun m => ((part i).map (fun x => x^m)).sum)).prod

def left : Row → Row → ℤ := ![![16777216,-58720256,29360128,-13762560,55050240,5505024,-36700160,-1720320,10321920,4587520,-13762560,368640,-2064384,-1720320,6881280,-40320,215040,172032,80640,-645120,-573440,430080],
  ![-7340032,26607616,-12386304,5304320,-26664960,-1949696,17203200,571648,-4623360,-2150400,7311360,-118656,892416,797440,-3655680,13068,-91616,-79744,-38220,339360,313600,-255360],
  ![3670016,-13533184,7569408,-3834880,12902400,1627136,-9461760,-532672,2822400,1290240,-3118080,118048,-583296,-508480,1666560,-13132,61432,51744,24780,-160440,-145600,87360],
  ![-1720320,6451200,-3512320,1839040,-6370560,-805504,4426240,268464,-1352400,-544320,1713600,-60032,293664,212800,-883680,6769,-33012,-22624,-10115,90300,73920,-61110],
  ![860160,-3225600,1182720,-346080,3615360,71232,-2069760,-7672,474600,245280,-1179360,0,-79632,-85120,576240,0,7672,8400,4235,-51870,-51520,50715],
  ![688128,-2623488,1347584,-623840,2714880,247072,-1926400,-77560,553560,262080,-735840,17080,-113232,-102480,398160,-1960,12040,10696,5040,-37800,-36400,22680],
  ![-573440,2186240,-931840,292880,-2405760,-61040,1617280,6300,-405300,-231840,693840,0,69720,88480,-372120,0,-6300,-8680,-4620,33180,35280,-22260],
  ![-215040,833280,-389760,152880,-912240,-49392,631680,13272,-170520,-93520,265440,-2744,31248,37520,-139440,322,-3024,-3752,-2030,13440,12880,-10500],
  ![161280,-624960,238560,-81060,724500,19320,-413280,-2380,107940,42840,-254520,0,-21000,-15400,123480,0,2380,1680,770,-13020,-10360,13230],
  ![71680,-277760,129920,-33040,304080,3920,-246400,0,54600,52080,-70560,0,-5880,-21560,42000,0,0,1960,1260,-2520,-5040,1260],
  ![-26880,104160,-21840,2310,-134190,0,48720,0,-4620,-2520,60900,0,0,0,-26880,0,0,0,0,2310,2520,-3990],
  ![46080,-181440,73920,-23520,211680,6048,-134400,-1288,31080,19040,-70560,232,-5040,-7280,38640,-28,448,728,420,-3360,-3920,2520],
  ![-32256,127008,-40992,11760,-156240,-3024,77280,420,-15540,-5040,63000,0,3192,840,-33600,0,-420,-168,0,2940,3360,-2520],
  ![-26880,105840,-43120,10360,-123480,-1120,85120,0,-17640,-15680,37800,0,1680,6440,-21000,0,0,-560,-420,1680,2240,-1260],
  ![13440,-52920,12600,-1260,68460,0,-28560,0,2520,1680,-30240,0,0,0,15960,0,0,0,0,-1260,-1680,1260],
  ![-5040,20160,-6720,1680,-25200,-336,13440,56,-2520,-1680,10080,-8,336,560,-5040,1,-28,-56,-35,420,560,-630],
  ![3360,-13440,3360,-840,17640,168,-6720,-28,1260,280,-8400,0,-168,0,3360,0,28,0,0,-420,-280,840],
  ![2688,-10752,3584,-560,13440,112,-7840,0,840,1120,-5040,0,-168,-280,3360,0,0,56,0,0,-560,0],
  ![1260,-5040,1680,-420,6300,0,-3360,0,840,560,-2520,0,0,-280,840,0,0,0,35,-210,0,315],
  ![-1260,5040,-840,210,-6930,0,1680,0,-420,0,3780,0,0,0,-840,0,0,0,0,210,0,-630],
  ![-1120,4480,-1120,0,-5880,0,2800,0,0,-280,2520,0,0,0,-1680,0,0,0,0,0,280,0],
  ![105,-420,0,0,630,0,0,0,0,0,-420,0,0,0,0,0,0,0,0,0,0,105]]

theorem cells : ∀ i : Row, (part i).length = 8 ∧ (part i).sum = 8 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem inverse_int : ∀ i j : Row,
    (List.ofFn fun k : Row => left i k * (eval k j : ℤ)).sum =
      if i = j then (40320 : ℤ) else 0 := by
  decide +kernel

theorem inverse (i j : Row) :
    ∑ k, (left i k : ℝ) * (eval k j : ℝ) = if i = j then (40320:ℝ) else 0 := by
  have h := inverse_int i j
  rw [Fin.sum_ofFn] at h
  split_ifs at * <;> exact_mod_cast h

theorem independent (x : Row → ℝ) (h : ∀ i, ∑ j, (eval i j : ℝ) * x j = 0) :
    ∀ j, x j = 0 := by
  intro i
  have zero : (∑ k, (left i k : ℝ) * ∑ j, (eval k j : ℝ) * x j) = 0 := by
    simp [h]
  simp only [mul_sum, ← mul_assoc] at zero
  rw [sum_comm] at zero
  simp_rw [← sum_mul, inverse] at zero
  simp at zero
  exact zero

def step : ℝ := 1379373467 / 40960000000000

theorem high_cells (r : ℕ) (hr : r ≤ 8154) :
    (0.26720 < ((r:ℝ)+36)*step ∧ (r:ℝ)*step < 0.27540) ↔ 7899 ≤ r := by
  have h : (r:ℝ) ≤ 8154 := by exact_mod_cast hr
  unfold step
  constructor
  · intro a
    by_contra! h'
    have hn : (r:ℝ) ≤ 7898 := by exact_mod_cast (show r ≤ 7898 by omega)
    linarith
  · intro a
    have h' : (7899:ℝ) ≤ r := by exact_mod_cast a
    constructor <;> linarith

theorem filler_totals (r a : ℕ) (hl : 7899 ≤ r) (hu : r ≤ 8154)
    (ha : a=0 ∨ a=3100 ∨ a=3800) :
    0 < r-8-a ∧ r-8-a ≤ 27*302 := by omega

theorem layer_windows :
    (2952 < 3069 ∧ 3071 < 3100 ∧ 3100 < 3698) ∧
    (3698 < 3759 ∧ 3761 < 3800 ∧ 3800 < 3880) ∧
    0.14 < 0.26720 - 3761*step ∧ step/96 < 0.0001 ∧ (3:ℝ)*0.0026 < 0.14 := by
  unfold step
  norm_num

#print axioms cells
#print axioms inverse_int
#print axioms inverse
#print axioms independent
#print axioms high_cells
#print axioms filler_totals
#print axioms layer_windows

end
end PrimeGap37.Helmert.Rigidity

end

section


/-!
  target168_helmcert_method.md §6. The 21-translate Chebyshev filter.
  The support cutoff and both tail regimes are in physical units.
-/

open Finset Real Polynomial.Chebyshev
open scoped InnerProductSpace

namespace PrimeGap37.Helmert.Wide
noncomputable section

def scale : ℝ := 1 / cos (π * 0.026 * 100 / 85)

def p112 (x : ℝ) : ℝ := (T ℝ 112).eval x

def kernel (x : ℝ) : ℝ :=
  (p112 (scale * cos (π*x*100/85)))^2 / (p112 scale)^2

def phi (s : ℝ) : ℝ :=
  ∑ i ∈ range 21, exp (-22 * (s - (0.231 + 0.012*i))) *
    kernel (s - (0.231 + 0.012*i))

theorem square_formula (x : ℝ) :
    1 + (T ℝ 224).eval x = 2 * (p112 x)^2 := by
  rw [show (224:ℤ) = 2*112 by norm_num, T_mul, Polynomial.eval_comp, T_two]
  simp [p112]

theorem lower_scale : 1.004 ≤ scale := by
  have hp := Real.pi_gt_three
  have hpos : 0 < cos (π * 0.026 * 100 / 85) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos : cos (π * 0.026 * 100 / 85) ≤ cos 0.09 :=
    cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
  have h := le_of_abs_le (cos_bound (show |(0.09 : ℝ)| ≤ 1 by norm_num))
  rw [abs_of_pos (by norm_num : (0 : ℝ)<0.09)] at h
  unfold scale
  rw [le_div_iff₀ hpos]
  linarith

theorem p112_mono {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) :
    p112 x ≤ p112 y := by
  have hy := hx.trans h
  have ht : arcosh x ≤ arcosh y :=
    (arcosh_le_arcosh (by linarith) (by linarith)).mpr h
  have b := arcosh_nonneg hx
  have c := arcosh_nonneg hy
  unfold p112
  rw [← cosh_arcosh hx, ← cosh_arcosh hy, T_real_cosh, T_real_cosh, cosh_le_cosh,
    abs_mul, abs_mul, abs_of_nonneg b, abs_of_nonneg c]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem p112_large : 10000 ≤ p112 scale := by
  have hc : cosh (log 1.093) ≤ scale := by
    rw [cosh_log (by norm_num)]
    exact le_trans (by norm_num) lower_scale
  refine le_trans ?_ (p112_mono (one_le_cosh _) hc)
  unfold p112
  rw [T_real_cosh, cosh_eq]
  have h : exp (((112 : ℤ) : ℝ) * log 1.093) = (1.093:ℝ)^112 := by
    simpa using (exp_nat_mul (log (1.093 : ℝ)) 112).trans
      (congrArg (fun t : ℝ => t^112) (exp_log (by norm_num : (0:ℝ) < 1.093)))
  rw [h]
  linarith [exp_pos (-(((112 : ℤ) : ℝ) * log 1.093))]

theorem p112_bound (x : ℝ) (h : |x| ≤ scale) : |p112 x| ≤ p112 scale := by
  rcases le_total |x| 1 with h1|h1
  · exact (abs_eval_T_real_le_one _ h1).trans ((by norm_num : (1:ℝ) ≤ 10000).trans p112_large)
  have he : |p112 x| = |p112 (abs x)| := by
    rcases le_total 0 x with h0|h0
    · rw [abs_of_nonneg h0]
    rw [abs_of_nonpos h0]
    simp [p112, T_eval_neg, abs_mul]
  rw [he, abs_of_nonneg (show 0 ≤ p112 |x| from zero_le_one.trans (one_le_eval_T_real _ h1))]
  exact p112_mono h1 h

theorem unit_kernel (x : ℝ) : 0 ≤ kernel x ∧ kernel x ≤ 1 := by
  have hc : 0 ≤ scale := by linarith [lower_scale]
  have hp := p112_large
  unfold kernel
  constructor
  · positivity
  have h : |scale * cos (π*x*100/85)| ≤ scale := by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (abs_cos_le_one _)
  rw [div_le_iff₀ (by positivity), one_mul]
  exact sq_le_sq.mpr ((p112_bound _ h).trans (le_abs_self _))

theorem side_kernel {x : ℝ} (hl : 0.026 ≤ x) (hu : x ≤ 0.85-0.026) :
    kernel x ≤ 0.00000001 := by
  have hp := Real.pi_pos
  have hpos : 0 < cos (π * 0.026 * 100 / 85) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hy : π*0.026*100/85 ≤ π*x*100/85 := by
    linarith [mul_le_mul_of_nonneg_left hl hp.le]
  have hz : π*x*100/85 ≤ π-(π*0.026*100/85) := by
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  have ub := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hy
  have lb := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hz
  rw [cos_pi_sub] at lb
  have h : |scale * cos (π*x*100/85)| ≤ 1 := by
    rw [scale, one_div, inv_mul_eq_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
    exact abs_le.mpr ⟨lb,ub⟩
  have s : |p112 (scale * cos (π*x*100/85))| ≤ 1 := abs_eval_T_real_le_one _ h
  have g := p112_large
  unfold kernel
  rw [div_le_iff₀ (by positivity)]
  have hsq : (p112 (scale * cos (π*x*100/85)))^2 ≤ 1^2 := by
    exact sq_le_sq.mpr (by simpa using s)
  have gs := pow_le_pow_left₀ (by norm_num) g 2
  linarith

theorem exp_tail : exp (-22 * (0.85-0.026)) ≤ 0.0000000137 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (le_trans (by norm_num) exp_one_gt_d9.le) 18
  rw [← exp_nat_mul] at h
  have he : 1.128 ≤ exp 0.128 := by linarith [add_one_le_exp (0.128:ℝ)]
  have hlo := mul_le_mul h he (by norm_num) (exp_pos _).le
  rw [← exp_add] at hlo
  rw [show -22 * (0.85-0.026 : ℝ) = -((18:ℕ)*1+0.128) by norm_num,
    exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

theorem translate_bound {x : ℝ} (hx : 0.026 ≤ x) :
    |exp (-22*x) * kernel x| ≤ 0.0000000137 := by
  rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (unit_kernel _).1)]
  rcases le_total x (0.85-0.026) with h|h
  · have he : exp (-22*x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact (mul_le_of_le_one_left (unit_kernel _).1 he).trans <|
      (side_kernel hx h).trans (by norm_num)
  · exact (mul_le_of_le_one_right (exp_pos _).le (unit_kernel _).2).trans <|
      (exp_le_exp.mpr (by linarith : -22*x ≤ -22*(0.85-0.026))).trans exp_tail

theorem cutoff_tail {s : ℝ} (hs : 0.49999 ≤ s) : |phi s| ≤ 0.00000029 := by
  unfold phi
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range 21, (0.0000000137 : ℝ) := by
      refine sum_le_sum fun i hi => translate_bound ?_
      have h : (i:ℝ) ≤ 20 := by exact_mod_cast (show i ≤ 20 by
        have := mem_range.mp hi
        omega)
      linarith
    _ ≤ _ := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num

#print axioms square_formula
#print axioms lower_scale
#print axioms p112_mono
#print axioms p112_large
#print axioms p112_bound
#print axioms unit_kernel
#print axioms side_kernel
#print axioms exp_tail
#print axioms translate_bound
#print axioms cutoff_tail

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem wide_cut_loss (F Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hz : ‖Z₀-Z‖ ≤ 0.00000029*0.614) :
    ⟪F,Z₀-Z⟫_ℝ ≤ 0.000000178061 := by
  have h : ‖F‖ ≤ 1.000001 := by nlinarith
  exact ((le_abs_self _).trans (abs_real_inner_le_norm F (Z₀-Z))).trans
    ((mul_le_mul h hz (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem wide_original_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.00000029*0.614)
    (hm : 0.000990105 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.0009900635)
    (hv : ‖F-PF‖^2 ≤ 0.000027259501) :
    0.00068853084 < ‖PF‖^2 - ‖PF-(0.83393111 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000164282188) hm hg
    (wide_cut_loss _ _ _ hF hZ) (full_to_effective _ _ _ hv) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))
  norm_num

theorem wide_conditioned_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.00000029*0.614)
    (hm : 0.000990105 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.0009900635)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ 0.000009338603 * ‖Z‖^2) :
    0.00080684525 < ‖PF‖^2 - ‖PF-(0.9027419 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000096155135) hm hg
    (wide_cut_loss _ _ _ hF hZ) hv (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num

theorem wide_fine_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.00000029*0.614)
    (hm : 0.000990105 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.0009900635)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ 0.000008655007 * ‖Z‖^2) :
    0.00081333308 < ‖PF‖^2 - ‖PF-(0.9063641 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000092568929) hm hg
    (wide_cut_loss _ _ _ hF hZ) hv (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num

#print axioms wide_cut_loss
#print axioms wide_original_credit
#print axioms wide_conditioned_credit
#print axioms wide_fine_credit

end
end PrimeGap37.Helmert.Wide
end

section


/-!
  target168_helmcert_method.md §13. Graded decomposition of the actual
  2952^37 grid. The distinguished axis set takes the constant component.
-/

open Finset
namespace PrimeGap37.Helmert.Near
noncomputable section
open Box (Owner Slot Grid Table q δ energy keep erase)

def branch (S : Finset Owner) (i : Owner) (x y : Slot) : ℝ :=
  if i ∈ S then (2952:ℝ)⁻¹ else q x y
def layer (S : Finset Owner) (x y : Grid) : ℝ := ∏ i, branch S i (x i) (y i)
def component (S : Finset Owner) (f : Table) (x : Grid) : ℝ :=
  ∑ y, layer S x y * f y
def level (S : Finset Owner) (f : Table) : ℝ := ∑ x, (component S f x)^2
def masks := (univ : Finset Owner).powerset

theorem branch_idem (S : Finset Owner) (i : Owner) (x y : Slot) :
    ∑ t, branch S i x t * branch S i y t = branch S i x y := by
  by_cases h : i ∈ S
  · simp [branch, h]
  · simpa [branch, h] using Box.q_idem x y

theorem layer_idem (S : Finset Owner) (x y : Grid) :
    ∑ t, layer S t x * layer S t y = layer S x y := by
  have sym (a b : Grid) : layer S a b = layer S b a := by
    exact prod_congr rfl fun i _ => by simp only [branch, Box.q_symm (a i) (b i)]
  conv_lhs =>
    arg 2
    ext t
    rw [sym t x, sym t y]
  simp only [layer, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (u : Slot) => branch S i (x i) u * branch S i (y i) u)]
  simp_rw [branch_idem]

theorem layer_pair (S : Finset Owner) (f g : Table) :
    ∑ t, component S f t * component S g t =
      ∑ x, ∑ y, f x * g y * layer S x y := by
  simp only [component, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← layer_idem, mul_sum]
  exact sum_congr rfl fun t _ => by ring

theorem layer_split (S : Finset Owner) (x y : Grid) :
    layer S x y = ((2952:ℝ)⁻¹)^S.card * ∏ i ∈ univ \ S, q (x i) (y i) := by
  unfold layer
  rw [← prod_sdiff (subset_univ S), mul_comm]
  congr 1
  · exact (prod_congr rfl fun i hi => by simp [branch,hi]).trans
      (prod_const (s:=S) (b:=((2952:ℝ)⁻¹)))
  · exact prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2

theorem weighted_kernel (x y : Grid) (t : ℝ) :
    ∑ S ∈ masks, t^S.card * layer S x y =
      ∑ S ∈ masks, (t-1)^S.card * ((2952:ℝ)⁻¹)^S.card *
        (if keep S x = keep S y then 1 else 0) := by
  have h (i : Owner) :
      t*(2952:ℝ)⁻¹ + q (x i) (y i) = (t-1)*(2952:ℝ)⁻¹ + δ (x i) (y i) := by
    unfold q
    ring
  calc
    _ = ∏ i, (t*(2952:ℝ)⁻¹ + q (x i) (y i)) := by
      rw [Finset.prod_add]
      exact sum_congr rfl fun S _ => by rw [layer_split,prod_const,mul_pow,mul_assoc]
    _ = _ := by
      simp_rw [h]
      rw [Finset.prod_add]
      exact sum_congr rfl fun S _ => by rw [prod_const,mul_pow,Box.coincide]

theorem layer_total (x y : Grid) :
    ∑ S ∈ masks, layer S x y = if x=y then 1 else 0 := by
  have h : ∏ i, ((2952:ℝ)⁻¹ + q (x i) (y i)) =
      if x=y then (1:ℝ) else 0 := by
    simp only [q,add_neg_cancel_left]
    split_ifs with h
    · subst y
      simp [δ]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  rw [Finset.prod_add] at h
  simpa only [masks,layer_split,prod_const] using h

theorem component_pair (f g : Table) :
    ∑ S ∈ masks, ∑ t, component S f t * component S g t = ∑ x, f x * g x := by
  simp_rw [layer_pair]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp [← mul_sum,layer_total]

theorem level_total (f : Table) : ∑ S ∈ masks, level S f = ∑ x, (f x)^2 := by
  simpa only [level,sq] using component_pair f f

theorem level_identity (f : Table) (t : ℝ) :
    ∑ S ∈ masks, t^S.card * level S f =
    ∑ S ∈ masks, (t-1)^S.card * energy S f := by
  have h (S : Finset Owner) : energy S f =
      ((2952:ℝ)⁻¹)^S.card * ∑ x, f x * erase S f (keep S x) := by
    rw [Box.erase_pair]
    rfl
  simp only [level,sq,layer_pair,h,Box.erase,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = f x * f y * ∑ S ∈ masks, t^S.card * layer S x y := by
      rw [mul_sum]
      exact sum_congr rfl fun S _ => by ring
    _ = _ := by
      rw [weighted_kernel,mul_sum]
      refine sum_congr rfl fun S _ => ?_
      by_cases hc : keep S x = keep S y
      · simp only [hc,ite_true]
        ring
      · simp [hc,Ne.symm hc]

theorem first_moment (f : Table) :
    ∑ S ∈ masks, (S.card:ℝ) * level S f = ∑ i : Owner, energy {i} f := by
  have hl (S : Finset Owner) :
      HasDerivAt (fun t : ℝ => t^S.card * level S f) ((S.card:ℝ)*level S f) 1 := by
    simpa using (((hasDerivAt_id' (1:ℝ)).fun_pow S.card).mul_const (level S f))
  have hr (S : Finset Owner) :
      HasDerivAt (fun t : ℝ => (t-1)^S.card * energy S f)
        (if S.card = 1 then energy S f else 0) 1 := by
    have h := ((((hasDerivAt_id' (1:ℝ)).sub_const 1).fun_pow S.card).mul_const (energy S f))
    rcases eq_or_ne S.card 1 with h₁|h₁
    · simpa [h₁] using h
    rcases eq_or_ne S.card 0 with h₀|h₀
    · simpa [h₀] using h
    simpa [h₁,zero_pow (show S.card - 1 ≠ 0 by omega)] using h
  have hu := HasDerivAt.fun_sum (u:=masks) (fun S _ => hl S)
  have hv := HasDerivAt.fun_sum (u:=masks) (fun S _ => hr S)
  rw [show (fun t : ℝ => ∑ S ∈ masks, t^S.card * level S f) =
      (fun t => ∑ S ∈ masks, (t-1)^S.card * energy S f) from funext (level_identity f)] at hu
  have hw := hu.unique hv
  unfold masks at hw
  rw [← sum_filter,← powersetCard_eq_filter,powersetCard_one,sum_map] at hw
  exact hw

def cost (c : ℝ) (f : Table) := ∑ S ∈ masks, level S f / (1+c*S.card)

theorem level_nonneg (S : Finset Owner) (f : Table) : 0 ≤ level S f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem cost_nonneg {c : ℝ} (hc : 0 ≤ c) (f : Table) : 0 ≤ cost c f :=
  sum_nonneg fun S _ => div_nonneg (level_nonneg S f) (by positivity)

theorem graded_cauchy {c : ℝ} (hc : 0 ≤ c) (f w : Table) :
    (∑ x, f x*w x)^2 ≤ cost c f * ((∑ x, (w x)^2) + c * ∑ i : Owner, energy {i} w) := by
  have hw : (∑ x, (w x)^2) + c * ∑ i : Owner, energy {i} w =
      ∑ S ∈ masks, (1+c*S.card)*level S w := by
    rw [← level_total,← first_moment,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hw,← component_pair]
  unfold cost
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul masks
    (fun S _ => div_nonneg (level_nonneg S f) (by positivity))
    (fun S _ => mul_nonneg (by positivity) (level_nonneg S w)) (fun S _ => ?_)
  rw [← mul_assoc,div_mul_cancel₀ _ (show 1+c*(S.card:ℝ) ≠ 0 by positivity)]
  exact sum_mul_sq_le_sq_mul_sq univ (component S f) (component S w)

def width : ℝ := 2952 * (1379373467 / 40960000000000 : ℝ)

theorem near_cost (f w : Table) {c ε a : ℝ} (hc : 0 ≤ c)
    (hε : width * ∑ i : Owner, energy {i} w ≤ ε * ∑ x, (w x)^2)
    (ha : cost c f * (1 + c*ε/width) ≤ a^2) :
    (∑ x, f x*w x)^2 ≤ a^2 * ∑ x, (w x)^2 := by
  have hd : 0 < width := by unfold width; norm_num
  have hs := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (w i))
  refine (graded_cauchy hc f w).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hs)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (cost_nonneg hc f)
  rw [add_mul,one_mul,mul_div_assoc,mul_assoc c]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
  exact hε

theorem denominator (f u w : Table) {c ε a b : ℝ} (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hε : width * ∑ i : Owner, energy {i} w ≤ ε * ∑ x, (w x)^2)
    (hn : cost c f * (1 + c*ε/width) ≤ a^2)
    (hv : ∑ x, (u x)^2 ≤ b^2) :
    2 * ∑ x, (f x-u x) * w x - ∑ x, (w x)^2 ≤ (a+b)^2 := by
  have hs := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (w i))
  have h₁ := near_cost f w hc hε hn
  have h₂ := (sum_mul_sq_le_sq_mul_sq univ u w).trans (mul_le_mul_of_nonneg_right hv hs)
  have hr := Real.sq_sqrt hs
  have hp := Real.sqrt_nonneg (∑ i, (w i)^2)
  have step (t z : ℝ) (ht : 0 ≤ t) (hz : z^2 ≤ t^2 * ∑ i, (w i)^2) :
      z ≤ t*Real.sqrt (∑ i, (w i)^2) := by
    apply le_of_sq_le_sq _ (mul_nonneg ht hp)
    rwa [mul_pow,hr]
  have hf := step _ _ ha h₁
  have hu := step b (-(∑ i, u i*w i)) hb (by rw [neg_sq]; exact h₂)
  simp only [sub_mul,sum_sub_distrib]
  nlinarith [sq_nonneg (a+b-Real.sqrt (∑ i, (w i)^2))]

theorem denominator_800 (f u w : Table)
    (hε : width * ∑ i : Owner, energy {i} w ≤ 0.0008 * ∑ x, (w x)^2)
    (hn : cost 63 f ≤ 0.005010322518)
    (hv : ∑ x, (u x)^2 ≤ 0.000008655007) :
    2 * ∑ x, (f x-u x) * w x - ∑ x, (w x)^2 < 0.00807039 := by
  have ha : cost 63 f * (1 + 63*0.0008/width) ≤ (0.0868934073:ℝ)^2 := by
    unfold width
    linarith
  have hb : ∑ x, (u x)^2 ≤ (0.0029419394:ℝ)^2 := by linarith
  exact (denominator f u w (by norm_num) (by norm_num) (by norm_num) hε ha hb).trans_lt
    (by norm_num)

#print axioms branch_idem
#print axioms layer_idem
#print axioms layer_pair
#print axioms layer_split
#print axioms weighted_kernel
#print axioms layer_total
#print axioms component_pair
#print axioms level_total
#print axioms level_identity
#print axioms first_moment
#print axioms level_nonneg
#print axioms cost_nonneg
#print axioms graded_cauchy
#print axioms near_cost
#print axioms denominator
#print axioms denominator_800

end
end PrimeGap37.Helmert.Near
end

section



/-! target168_helmcert_audit.md §2, target168_helmcert_method.md §21.
The 64 translates for the single high label use the polynomial T₂₂₄ squared. -/
open Finset Real Polynomial.Chebyshev
open scoped InnerProductSpace
namespace PrimeGap37.Helmert.Focus
noncomputable section

def scale : ℝ := 1 / cos (π * 0.012 * 100 / 85)

def p224 (x : ℝ) : ℝ := (T ℝ 224).eval x

def kernel (x : ℝ) : ℝ :=
  (p224 (scale * cos (π*x*100/85)))^2 / (p224 scale)^2

def phi (s : ℝ) : ℝ :=
  ∑ i ∈ range 64, (5/8) * (exp (-22 * (s - (0.2359 + 0.004*i))) *
    kernel (s - (0.2359 + 0.004*i)))

theorem square_formula (x : ℝ) :
    1 + (T ℝ 448).eval x = 2 * (p224 x)^2 := by
  rw [show (448:ℤ) = 2*224 by norm_num, T_mul, Polynomial.eval_comp, T_two]
  simp [p224]

theorem lower_scale : 1.00098 ≤ scale := by
  have hp := Real.pi_gt_d2
  have hpos : 0 < cos (π * 0.012 * 100 / 85) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos : cos (π * 0.012 * 100 / 85) ≤ cos 0.0443 :=
    cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
  have h := le_of_abs_le (cos_bound (show |(0.0443 : ℝ)| ≤ 1 by norm_num))
  rw [abs_of_pos (by norm_num : (0 : ℝ)<0.0443)] at h
  unfold scale
  rw [le_div_iff₀ hpos]
  linarith

theorem p224_mono {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) :
    p224 x ≤ p224 y := by
  have hy := hx.trans h
  have ht : arcosh x ≤ arcosh y :=
    (arcosh_le_arcosh (by linarith) (by linarith)).mpr h
  have b := arcosh_nonneg hx
  have c := arcosh_nonneg hy
  unfold p224
  rw [← cosh_arcosh hx, ← cosh_arcosh hy, T_real_cosh, T_real_cosh, cosh_le_cosh,
    abs_mul, abs_mul, abs_of_nonneg b, abs_of_nonneg c]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem p224_large : 10000 ≤ p224 scale := by
  have hc : cosh (log 1.04525) ≤ scale := by
    rw [cosh_log (by norm_num)]
    exact le_trans (by norm_num) lower_scale
  refine le_trans ?_ (p224_mono (one_le_cosh _) hc)
  unfold p224
  rw [T_real_cosh, cosh_eq]
  have h : exp (((224 : ℤ) : ℝ) * log 1.04525) = (1.04525:ℝ)^224 := by
    simpa using (exp_nat_mul (log (1.04525 : ℝ)) 224).trans
      (congrArg (fun t : ℝ => t^224) (exp_log (by norm_num : (0:ℝ) < 1.04525)))
  rw [h]
  linarith [exp_pos (-(((224 : ℤ) : ℝ) * log 1.04525))]

theorem p224_bound (x : ℝ) (h : |x| ≤ scale) : |p224 x| ≤ p224 scale := by
  rcases le_total |x| 1 with h1|h1
  · exact (abs_eval_T_real_le_one _ h1).trans ((by norm_num : (1:ℝ) ≤ 10000).trans p224_large)
  have he : |p224 x| = |p224 (abs x)| := by
    rcases le_total 0 x with h0|h0
    · rw [abs_of_nonneg h0]
    rw [abs_of_nonpos h0]
    simp [p224, T_eval_neg, abs_mul]
  rw [he, abs_of_nonneg (show 0 ≤ p224 |x| from zero_le_one.trans (one_le_eval_T_real _ h1))]
  exact p224_mono h1 h

theorem unit_kernel (x : ℝ) : 0 ≤ kernel x ∧ kernel x ≤ 1 := by
  have hc : 0 ≤ scale := by linarith [lower_scale]
  have hp := p224_large
  unfold kernel
  constructor
  · positivity
  have h : |scale * cos (π*x*100/85)| ≤ scale := by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (abs_cos_le_one _)
  rw [div_le_iff₀ (by positivity), one_mul]
  exact sq_le_sq.mpr ((p224_bound _ h).trans (le_abs_self _))

theorem side_kernel {x : ℝ} (hl : 0.012 ≤ x) (hu : x ≤ 0.85-0.012) :
    kernel x ≤ 0.00000001 := by
  have hp := Real.pi_pos
  have hpos : 0 < cos (π * 0.012 * 100 / 85) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hy : π*0.012*100/85 ≤ π*x*100/85 := by
    linarith [mul_le_mul_of_nonneg_left hl hp.le]
  have hz : π*x*100/85 ≤ π-(π*0.012*100/85) := by
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  have ub := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hy
  have lb := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hz
  rw [cos_pi_sub] at lb
  have h : |scale * cos (π*x*100/85)| ≤ 1 := by
    rw [scale, one_div, inv_mul_eq_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
    exact abs_le.mpr ⟨lb,ub⟩
  have s : |p224 (scale * cos (π*x*100/85))| ≤ 1 := abs_eval_T_real_le_one _ h
  have g := p224_large
  unfold kernel
  rw [div_le_iff₀ (by positivity)]
  have hsq : (p224 (scale * cos (π*x*100/85)))^2 ≤ 1^2 := by
    exact sq_le_sq.mpr (by simpa using s)
  have gs := pow_le_pow_left₀ (by norm_num) g 2
  linarith

theorem exp_tail : exp (-22 * (0.85-0.012)) ≤ 0.00000001 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (le_trans (by norm_num) exp_one_gt_d9.le) 18
  rw [← exp_nat_mul] at h
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.0545)
    (show 1.0545 ≤ exp 0.0545 by linarith [add_one_le_exp (0.0545:ℝ)]) 8
  rw [← exp_nat_mul] at he
  have hlo := mul_le_mul h he (by norm_num) (exp_pos _).le
  rw [← exp_add] at hlo
  rw [show -22 * (0.85-0.012 : ℝ) = -((18:ℕ)*1+(8:ℕ)*0.0545) by norm_num,
    exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

theorem translate_bound {x : ℝ} (hx : 0.012 ≤ x) :
    |exp (-22*x) * kernel x| ≤ 0.00000001 := by
  rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (unit_kernel _).1)]
  rcases le_total x (0.85-0.012) with h|h
  · have he : exp (-22*x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact (mul_le_of_le_one_left (unit_kernel _).1 he).trans <|
      side_kernel hx h
  · exact (mul_le_of_le_one_right (exp_pos _).le (unit_kernel _).2).trans <|
      (exp_le_exp.mpr (by linarith : -22*x ≤ -22*(0.85-0.012))).trans exp_tail

theorem cutoff_tail {s : ℝ} (hs : 0.49999 ≤ s) : |phi s| ≤ 0.0000004 := by
  unfold phi
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range 64, ((5/8)*0.00000001 : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<5/8)]
      refine mul_le_mul_of_nonneg_left (translate_bound ?_) (by norm_num)
      have h : (i:ℝ) ≤ 63 := by exact_mod_cast (show i ≤ 63 by
        have := mem_range.mp hi
        omega)
      linarith
    _ ≤ _ := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num

#print axioms square_formula
#print axioms lower_scale
#print axioms p224_mono
#print axioms p224_large
#print axioms p224_bound
#print axioms unit_kernel
#print axioms side_kernel
#print axioms exp_tail
#print axioms translate_bound
#print axioms cutoff_tail


theorem cutoff_mass {s : ℝ} (hs : 0.49999 ≤ s) :
    |phi s| * 0.940 ≤ 0.000000376 := by
  linarith [cutoff_tail hs]

theorem cost {I : ℝ} (hI : I ≤ 1.000001490586118) :
    √I * 0.000000376 < 0.000000376001 := by
  have h : √I ≤ 1.000001 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith⟩
  linarith

#print axioms cutoff_mass
#print axioms cost
end
end PrimeGap37.Helmert.Focus

end

section


/-! target168_helmcert_method.md §§1,2,7. Positive labels 1,...,2951,
physical cutoff on the labels, finite complex Gram and dense prices.
The separate prime-state perturbation is in Target168HelmCertPrimeTensor. -/
open Finset
open scoped ComplexConjugate InnerProductSpace
namespace PrimeGap37.Helmert.Frequency
noncomputable section

abbrev Label := Fin 2951
abbrev Multi := Fin 37 → Label
abbrev Index := Fin 960

def tag (j : Multi) : Tag := fun i => (j i).val+1
def physical (j : Multi) : ℝ := (1379373467/40960000000000:ℝ) *
    ((∑ i, tag j i : ℕ) + (37:ℝ))
def carrier (l : Label → ℂ) (j : Multi) : ℂ := ∏ i, l (j i)

theorem physical_cut (j : Multi) :
    physical j ≤ 0.49999 ↔ ∑ i, tag j i ≤ 14810 := actual_cut_index _

theorem valid_label (j : Multi) (h : physical j ≤ 0.49999) : valid 2952 14810 (tag j) := by
  refine ⟨fun i => ?_,(physical_cut j).mp h⟩
  unfold tag
  have hu := (j i).isLt
  omega

theorem carrier_sum (l : Label → ℂ) :
    ∑ j : Multi, carrier l j = (∑ a, l a)^37 := by
  simpa only [carrier,prod_const,card_univ,Fintype.card_fin] using
    (Fintype.prod_sum (fun _ : Fin 37 => l)).symm

theorem carrier_pair (u l r : Label → ℂ) :
    ∑ j : Multi, carrier u j * carrier l j * carrier r j =
      (∑ a, u a * l a * r a)^37 := by
  simp only [carrier,← prod_mul_distrib]
  exact carrier_sum (fun a => u a * l a * r a)

theorem carrier_conj (l : Label → ℂ) (j : Multi) :
    conj (carrier l j) = carrier (fun a => conj (l a)) j := by
  rw [carrier,map_prod]
  rfl

theorem carrier_energy (l : Label → ℂ) :
    ∑ j : Multi, ‖carrier l j‖^2 = (∑ a, ‖l a‖^2)^37 := by
  have hp (j : Multi) : ‖carrier l j‖^2 = ∏ i, ‖l (j i)‖^2 := by
    rw [carrier,norm_prod,← prod_pow]
  simp_rw [hp]
  refine (Fintype.prod_sum (fun _ : Fin 37 => fun a : Label => ‖l a‖^2)).symm.trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]

variable {ι : Type*} [Fintype ι]

theorem amplitude_bound (d v : ι → ℂ) :
    (∑ i, d i * v i).re ^ 2 ≤ (∑ i, ‖d i‖) * ∑ i, ‖d i‖ * ‖v i‖^2 := by
  have h : |(∑ i, d i * v i).re| ≤ ∑ i, ‖d i‖ * ‖v i‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa only [norm_mul] using norm_sum_le (univ : Finset ι) (fun i => d i * v i)
  have hu := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hu
  refine hu.trans ?_
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt ‖d i‖)
    (fun i => Real.sqrt ‖d i‖ * ‖v i‖)
  simpa only [←mul_assoc,←sq,mul_pow,Real.sq_sqrt (norm_nonneg _)] using hs

def amplitude (d : ι → ℂ) (l : ι → Label → ℂ) (j : Multi) : ℂ :=
  ∑ i, d i * carrier (l i) j

theorem amplitude_energy (d : ι → ℂ) (l : ι → Label → ℂ)
    (hl : ∀ i, ∑ a, ‖l i a‖^2 ≤ 1) :
    ∑ j : Multi, (amplitude d l j).re ^ 2 ≤ (∑ i, ‖d i‖)^2 := by
  refine (sum_le_sum (s:=univ) fun j _ => amplitude_bound d (fun i => carrier (l i) j)).trans ?_
  rw [←mul_sum,sum_comm,sq]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
  rw [←mul_sum,carrier_energy]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) (hl i))

theorem re_square (z : ℂ) : 2*z.re^2 = (z*z + z*conj z).re := by
  simp only [Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def A (u l r : Label → ℂ) : ℂ := (∑ a, u a*l a*r a)^37
def B (u l r : Label → ℂ) : ℂ := (∑ a, u a*l a*conj (r a))^37

theorem gram_pair (u l r : Label → ℂ) (d e : ℂ) :
    ∑ j : Multi, carrier u j * ((d*carrier l j)*(e*carrier r j) +
      (d*carrier l j)*conj (e*carrier r j)) =
      d*(e*A u l r + conj e*B u l r) := by
  have hp (j : Multi) : carrier u j * ((d*carrier l j)*(e*carrier r j) +
      (d*carrier l j)*conj (e*carrier r j)) =
      d*(e*(carrier u j*carrier l j*carrier r j) +
        conj e*(carrier u j*carrier l j*carrier (fun a => conj (r a)) j)) := by
    rw [map_mul,carrier_conj]
    ring
  simp_rw [hp]
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,carrier_pair,carrier_pair]
  rfl

theorem gram (u : Label → ℂ) (d : ι → ℂ) (l : ι → Label → ℂ) :
    ∑ j : Multi, carrier u j *
      (amplitude d l j*amplitude d l j + amplitude d l j*conj (amplitude d l j)) =
      ∑ i, ∑ k, d i*(d k*A u (l i) (l k) + conj (d k)*B u (l i) (l k)) := by
  conv_rhs =>
    enter [2,i,2,k]
    rw [←gram_pair]
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold amplitude
  rw [map_sum,sum_mul_sum,sum_mul_sum]
  simp only [mul_sum,sum_add_distrib,mul_add]

def tail (d : ι → ℂ) (l : ι → Label → ℂ) (j : Multi) : ℝ :=
  if physical j > 0.49999 then Wide.phi (physical j) * (amplitude d l j).re else 0

theorem physical_tail (d : ι → ℂ) (l : ι → Label → ℂ)
    (hl : ∀ i, ∑ a, ‖l i a‖^2 ≤ 1) :
    ∑ j : Multi, tail d l j ^ 2 ≤ (0.00000029 * ∑ i, ‖d i‖)^2 := by
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (amplitude_energy d l hl) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold tail
  split_ifs with h
  · rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Wide.cutoff_tail h.le) 2
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem dense_cut_loss (F Z₀ Z : H) (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hz : ‖Z₀-Z‖ ≤ 0.00000029*1.897) :
    ⟪F,Z₀-Z⟫_ℝ ≤ 0.000000550131 := by
  have h : ‖F‖ ≤ 1.000001 := by nlinarith
  exact ((le_abs_self _).trans (abs_real_inner_le_norm F (Z₀-Z))).trans
    ((mul_le_mul h hz (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem dense_original_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118) (hZ : ‖Z₀-Z‖ ≤ 0.00000029*1.897)
    (hm : 0.00112791159 ≤ ⟪F,Z₀⟫_ℝ) (hg : ‖Z‖^2 ≤ 0.00112773204)
    (hv : ‖F-PF‖^2 ≤ 0.000027259501) :
    0.00080370114 < ‖PF‖^2 - ‖PF-(0.84419803 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000175332293) hm hg
    (dense_cut_loss _ _ _ hF hZ) (full_to_effective _ _ _ hv) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))
  norm_num

theorem dense_conditioned_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118) (hZ : ‖Z₀-Z‖ ≤ 0.00000029*1.897)
    (hm : 0.00112791159 ≤ ⟪F,Z₀⟫_ℝ) (hg : ‖Z‖^2 ≤ 0.00112773204)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ 0.000009338603 * ‖Z‖^2) :
    0.00093115142 < ‖PF‖^2 - ‖PF-(0.9086721 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000102622814) hm hg
    (dense_cut_loss _ _ _ hF hZ) hv (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num

theorem dense_fine_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118) (hZ : ‖Z₀-Z‖ ≤ 0.00000029*1.897)
    (hm : 0.00112791159 ≤ ⟪F,Z₀⟫_ℝ) (hg : ‖Z‖^2 ≤ 0.00112773204)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ 0.000008655007 * ‖Z‖^2) :
    0.00093812015 < ‖PF‖^2 - ‖PF-(0.91206602 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000098795389) hm hg
    (dense_cut_loss _ _ _ hF hZ) hv (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num

#print axioms physical_cut
#print axioms valid_label
#print axioms carrier_sum
#print axioms carrier_pair
#print axioms carrier_conj
#print axioms carrier_energy
#print axioms amplitude_bound
#print axioms amplitude_energy
#print axioms re_square
#print axioms gram_pair
#print axioms gram
#print axioms physical_tail
#print axioms dense_cut_loss
#print axioms dense_original_credit
#print axioms dense_conditioned_credit
#print axioms dense_fine_credit
end
end PrimeGap37.Helmert.Frequency

end

section


/-! target168_helmcert_audit.md §2. Actual width .024 and 32 translates.
Mass is paid once with the absolute pulse weights of the 16 groups. -/
open Finset Real Polynomial.Chebyshev
namespace PrimeGap37.Helmert.LowTail
open Wide (p112 p112_mono)
noncomputable section

def scale : ℝ := 1 / cos (π * 0.024 * 100 / 85)

def kernel (x : ℝ) : ℝ :=
  (p112 (scale * cos (π*x*100/85)))^2 / (p112 scale)^2

theorem lower_scale : 1.00392 ≤ scale := by
  have hp := Real.pi_gt_d2
  have hpos : 0 < cos (π * 0.024 * 100 / 85) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos : cos (π * 0.024 * 100 / 85) ≤ cos 0.0886 :=
    cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
  have h := le_of_abs_le (cos_bound (show |(0.0886 : ℝ)| ≤ 1 by norm_num))
  rw [abs_of_pos (by norm_num : (0 : ℝ)<0.0886)] at h
  unfold scale
  rw [le_div_iff₀ hpos]
  linarith

theorem p112_large : 10000 ≤ p112 scale := by
  have hc : cosh (log 1.0925) ≤ scale := by
    rw [cosh_log (by norm_num)]
    exact le_trans (by norm_num) lower_scale
  refine le_trans ?_ (p112_mono (one_le_cosh _) hc)
  unfold p112
  rw [T_real_cosh, cosh_eq]
  have h : exp (((112 : ℤ) : ℝ) * log 1.0925) = (1.0925:ℝ)^112 := by
    simpa using (exp_nat_mul (log (1.0925 : ℝ)) 112).trans
      (congrArg (fun t : ℝ => t^112) (exp_log (by norm_num : (0:ℝ) < 1.0925)))
  rw [h]
  linarith [exp_pos (-(((112 : ℤ) : ℝ) * log 1.0925))]

theorem p112_bound (x : ℝ) (h : |x| ≤ scale) : |p112 x| ≤ p112 scale := by
  rcases le_total |x| 1 with h1|h1
  · exact (abs_eval_T_real_le_one _ h1).trans ((by norm_num : (1:ℝ) ≤ 10000).trans p112_large)
  have he : |p112 x| = |p112 (abs x)| := by
    rcases le_total 0 x with h0|h0
    · rw [abs_of_nonneg h0]
    rw [abs_of_nonpos h0]
    simp [p112, T_eval_neg, abs_mul]
  rw [he, abs_of_nonneg (show 0 ≤ p112 |x| from zero_le_one.trans (one_le_eval_T_real _ h1))]
  exact p112_mono h1 h

theorem unit_kernel (x : ℝ) : 0 ≤ kernel x ∧ kernel x ≤ 1 := by
  have hc : 0 ≤ scale := by linarith [lower_scale]
  have hp := p112_large
  unfold kernel
  constructor
  · positivity
  have h : |scale * cos (π*x*100/85)| ≤ scale := by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (abs_cos_le_one _)
  rw [div_le_iff₀ (by positivity), one_mul]
  exact sq_le_sq.mpr ((p112_bound _ h).trans (le_abs_self _))

theorem side_kernel {x : ℝ} (hl : 0.024 ≤ x) (hu : x ≤ 0.85-0.024) :
    kernel x ≤ 0.00000001 := by
  have hp := Real.pi_pos
  have hpos : 0 < cos (π * 0.024 * 100 / 85) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hy : π*0.024*100/85 ≤ π*x*100/85 := by
    linarith [mul_le_mul_of_nonneg_left hl hp.le]
  have hz : π*x*100/85 ≤ π-(π*0.024*100/85) := by
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  have ub := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hy
  have lb := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hz
  rw [cos_pi_sub] at lb
  have h : |scale * cos (π*x*100/85)| ≤ 1 := by
    rw [scale, one_div, inv_mul_eq_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
    exact abs_le.mpr ⟨lb,ub⟩
  have s : |p112 (scale * cos (π*x*100/85))| ≤ 1 := abs_eval_T_real_le_one _ h
  have g := p112_large
  unfold kernel
  rw [div_le_iff₀ (by positivity)]
  have hsq : (p112 (scale * cos (π*x*100/85)))^2 ≤ 1^2 := by
    exact sq_le_sq.mpr (by simpa using s)
  have gs := pow_le_pow_left₀ (by norm_num) g 2
  linarith

theorem exp_tail : exp (-22 * (0.85-0.024)) ≤ 0.0000000137 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (le_trans (by norm_num) exp_one_gt_d9.le) 18
  rw [← exp_nat_mul] at h
  have he : 1.172 ≤ exp 0.172 := by linarith [add_one_le_exp (0.172:ℝ)]
  have hlo := mul_le_mul h he (by norm_num) (exp_pos _).le
  rw [← exp_add] at hlo
  rw [show -22 * (0.85-0.024 : ℝ) = -((18:ℕ)*1+0.172) by norm_num,
    exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith

theorem translate_bound {x : ℝ} (hx : 0.024 ≤ x) :
    |exp (-22*x) * kernel x| ≤ 0.0000000137 := by
  rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (unit_kernel _).1)]
  rcases le_total x (0.85-0.024) with h|h
  · have he : exp (-22*x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact (mul_le_of_le_one_left (unit_kernel _).1 he).trans <|
      (side_kernel hx h).trans (by norm_num)
  · exact (mul_le_of_le_one_right (exp_pos _).le (unit_kernel _).2).trans <|
      (exp_le_exp.mpr (by linarith : -22*x ≤ -22*(0.85-0.024))).trans exp_tail


def arg (s : ℝ) (j : Fin 32) : ℝ := s - (0.2279 + 0.008 * j.val)
def pulse (b : Fin 32 → ℝ) (s : ℝ) : ℝ :=
  ∑ j, b j * (exp (-22 * arg s j) * kernel (arg s j))

theorem pulse_tail (b : Fin 32 → ℝ) {s : ℝ} (hs : 0.49999 ≤ s) :
    |pulse b s| ≤ (∑ j, |b j|) * 0.0000000137 := by
  unfold pulse
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left (translate_bound ?_) (abs_nonneg _)
  unfold arg
  have h : (j.val : ℝ) ≤ 31 := by
    exact_mod_cast (show j.val ≤ 31 by omega)
  linarith

theorem row_mass (b : Fin 16 → Fin 32 → ℝ) (g : Fin 1080 → Fin 16)
    (d : Fin 1080 → ℂ) (hm : ∑ i, ‖d i‖ * ∑ j, |b (g i) j| ≤ 42.518)
    {s : ℝ} (hs : 0.49999 ≤ s) :
    ∑ i, ‖d i‖ * |pulse (b (g i)) s| ≤ 42.518 * 0.0000000137 := by
  calc
    _ ≤ ∑ i, ‖d i‖ * ((∑ j, |b (g i) j|) * 0.0000000137) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pulse_tail _ hs) (norm_nonneg _)
    _ ≤ _ := by
      simp_rw [← mul_assoc, ← sum_mul]
      exact mul_le_mul_of_nonneg_right hm (by norm_num)

theorem cost {I : ℝ} (hI : I ≤ 1.000001490586118) :
    √I * (42.518 * 0.0000000137) < 0.000000582498 := by
  have h : √I ≤ 1.000001 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith⟩
  linarith

#print axioms lower_scale
#print axioms p112_large
#print axioms p112_bound
#print axioms unit_kernel
#print axioms side_kernel
#print axioms exp_tail
#print axioms translate_bound
#print axioms pulse_tail
#print axioms row_mass
#print axioms cost

end
end PrimeGap37.Helmert.LowTail

end

section


/-!
  target168_helmcert_method.md §9. The 12 groups share the original
  37-axis physical labels. Their 32 translates may have either sign.
-/

open Finset Real Polynomial.Chebyshev
namespace PrimeGap37.Helmert.Grouped
noncomputable section

open Wide (p112)
open Frequency (Label Multi carrier physical amplitude_bound carrier_energy)

def scale : ℝ := 1 / cos (π * 0.024 * 100 / 85)

def kernel (x : ℝ) : ℝ :=
  (p112 (scale * cos (π*x*100/85)))^2 / (p112 scale)^2

theorem lower_scale : 1.00388 ≤ scale := by
  have hp := Real.pi_gt_d2
  have hpos : 0 < cos (π * 0.024 * 100 / 85) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos : cos (π * 0.024 * 100 / 85) ≤ cos 0.088 :=
    cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
  have h := le_of_abs_le (cos_bound (show |(0.088 : ℝ)| ≤ 1 by norm_num))
  rw [abs_of_pos (by norm_num : (0 : ℝ)<0.088)] at h
  unfold scale
  rw [le_div_iff₀ hpos]
  linarith

theorem p112_large : 9000 ≤ p112 scale := by
  have hc : cosh (log 1.092) ≤ scale := by
    rw [cosh_log (by norm_num)]
    exact le_trans (by norm_num) lower_scale
  refine le_trans ?_ (Wide.p112_mono (one_le_cosh _) hc)
  unfold p112
  rw [T_real_cosh, cosh_eq]
  have h : exp (((112 : ℤ) : ℝ) * log 1.092) = (1.092:ℝ)^112 := by
    simpa using (exp_nat_mul (log (1.092 : ℝ)) 112).trans
      (congrArg (fun t : ℝ => t^112) (exp_log (by norm_num : (0:ℝ) < 1.092)))
  rw [h]
  linarith [exp_pos (-(((112 : ℤ) : ℝ) * log 1.092))]

theorem p112_bound (x : ℝ) (h : |x| ≤ scale) : |p112 x| ≤ p112 scale := by
  rcases le_total |x| 1 with h1|h1
  · exact (abs_eval_T_real_le_one _ h1).trans ((by norm_num : (1:ℝ) ≤ 9000).trans p112_large)
  have he : |p112 x| = |p112 (abs x)| := by
    rcases le_total 0 x with h0|h0
    · rw [abs_of_nonneg h0]
    rw [abs_of_nonpos h0]
    simp [p112, T_eval_neg, abs_mul]
  rw [he, abs_of_nonneg (show 0 ≤ p112 |x| from zero_le_one.trans (one_le_eval_T_real _ h1))]
  exact Wide.p112_mono h1 h

theorem unit_kernel (x : ℝ) : 0 ≤ kernel x ∧ kernel x ≤ 1 := by
  have hc : 0 ≤ scale := by linarith [lower_scale]
  have hp := p112_large
  unfold kernel
  constructor
  · positivity
  have h : |scale * cos (π*x*100/85)| ≤ scale := by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (abs_cos_le_one _)
  rw [div_le_iff₀ (by positivity), one_mul]
  exact sq_le_sq.mpr ((p112_bound _ h).trans (le_abs_self _))

theorem side_kernel {x : ℝ} (hl : 0.024 ≤ x) (hu : x ≤ 0.85-0.024) :
    kernel x ≤ 0.0000000137 := by
  have hp := Real.pi_pos
  have hpos : 0 < cos (π * 0.024 * 100 / 85) :=
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hy : π*0.024*100/85 ≤ π*x*100/85 := by
    linarith [mul_le_mul_of_nonneg_left hl hp.le]
  have hz : π*x*100/85 ≤ π-(π*0.024*100/85) := by
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  have ub := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hy
  have lb := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hz
  rw [cos_pi_sub] at lb
  have h : |scale * cos (π*x*100/85)| ≤ 1 := by
    rw [scale, one_div, inv_mul_eq_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
    exact abs_le.mpr ⟨lb,ub⟩
  have s : |p112 (scale * cos (π*x*100/85))| ≤ 1 := abs_eval_T_real_le_one _ h
  have g := p112_large
  unfold kernel
  rw [div_le_iff₀ (by positivity)]
  have hsq : (p112 (scale * cos (π*x*100/85)))^2 ≤ 1^2 := by
    exact sq_le_sq.mpr (by simpa using s)
  have gs := pow_le_pow_left₀ (by norm_num) g 2
  linarith

theorem translate_bound {x : ℝ} (hx : 0.024 ≤ x) :
    |exp (-22*x) * kernel x| ≤ 0.0000000137 := by
  rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (unit_kernel _).1)]
  rcases le_total x (0.85-0.024) with h|h
  · have he : exp (-22*x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    exact (mul_le_of_le_one_left (unit_kernel _).1 he).trans <|
      side_kernel hx h
  · exact (mul_le_of_le_one_right (exp_pos _).le (unit_kernel _).2).trans <|
      (exp_le_exp.mpr (by linarith : -22*x ≤ -22*(0.85-0.026))).trans Wide.exp_tail


def center (m : Fin 32) : ℝ := 0.2279 + 0.008 * (m.val : ℝ)
def pulse (m : Fin 32) (s : ℝ) : ℝ :=
  exp (-22*(s-center m)) * kernel (s-center m)
def phi (b : Fin 32 → ℝ) (s : ℝ) : ℝ := ∑ m, b m * pulse m s

theorem pulse_bound (m : Fin 32) {s : ℝ} (hs : 0.49999 ≤ s) :
    |pulse m s| ≤ 0.0000000137 := by
  have h : (m.val : ℝ) ≤ 31 := by exact_mod_cast (show m.val ≤ 31 by omega)
  apply translate_bound
  unfold center
  linarith

theorem phi_bound (b : Fin 32 → ℝ) {s : ℝ} (hs : 0.49999 ≤ s) :
    |phi b s| ≤ 0.0000000137 * ∑ m, |b m| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (pulse_bound m hs) (abs_nonneg _)

abbrev Index := Fin 960
def tail (b : Fin 12 → Fin 32 → ℝ) (g : Index → Fin 12) (j : Multi) (i : Index) : ℝ :=
  if physical j > 0.49999 then phi (b (g i)) (physical j) else 0

theorem physical_tail (b : Fin 12 → Fin 32 → ℝ) (g : Index → Fin 12)
    (d : Index → ℂ) (l : Index → Label → ℂ)
    (hl : ∀ i, ∑ a, ‖l i a‖^2 ≤ 1) :
    ∑ j : Multi, (∑ i, ((tail b g j i : ℂ) * d i) * carrier (l i) j).re ^ 2 ≤
      (0.0000000137 * ∑ i, ‖d i‖ * ∑ m, |b (g i) m|)^2 := by
  let r := fun i => 0.0000000137 * (‖d i‖ * ∑ m, |b (g i) m|)
  have hr (i : Index) : 0 ≤ r i := by unfold r; positivity
  have ht (j : Multi) (i : Index) : ‖(tail b g j i : ℂ) * d i‖ ≤ r i := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    unfold tail
    split_ifs with h
    · refine (mul_le_mul_of_nonneg_right (phi_bound _ h.le) (norm_nonneg _)).trans ?_
      unfold r
      exact le_of_eq (by ring)
    · simpa using hr i
  rw [mul_sum]
  change _ ≤ (∑ i, r i)^2
  calc
    _ ≤ ∑ j : Multi, (∑ i, r i) * ∑ i, r i * ‖carrier (l i) j‖^2 := by
      refine sum_le_sum fun j _ => ?_
      refine (amplitude_bound (fun i => (tail b g j i : ℂ)*d i)
        (fun i => carrier (l i) j)).trans ?_
      exact mul_le_mul (sum_le_sum fun i _ => ht j i)
        (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ht j i) (sq_nonneg _))
        (by positivity) (sum_nonneg fun i _ => hr i)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, sq]
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _ => hr i)
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum, carrier_energy]
      exact mul_le_of_le_one_right (hr i) (pow_le_one₀ (by positivity) (hl i))

#print axioms lower_scale
#print axioms p112_large
#print axioms p112_bound
#print axioms unit_kernel
#print axioms side_kernel
#print axioms translate_bound
#print axioms pulse_bound
#print axioms phi_bound
#print axioms physical_tail

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem group_cut_loss (F Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hz : ‖Z₀-Z‖ ≤ 0.0000000137*34.419) :
    ⟪F,Z₀-Z⟫_ℝ ≤ 0.000000471541 := by
  have h : ‖F‖ ≤ 1.000001 := by nlinarith
  exact ((le_abs_self _).trans (abs_real_inner_le_norm F (Z₀-Z))).trans
    ((mul_le_mul h hz (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem group_original_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*34.419)
    (hm : 0.00115111043 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00115088793)
    (hv : ‖F-PF‖^2 ≤ 0.000027259501) :
    0.00082347964 < ‖PF‖^2 - ‖PF-(0.84588226 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000177123208) hm hg
    (group_cut_loss _ _ _ hF hZ) (full_to_effective _ _ _ hv) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num))
  norm_num

theorem group_conditioned_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*34.419)
    (hm : 0.00115111043 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00115088793)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ 0.000009338603 * ‖Z‖^2) :
    0.00095243128 < ‖PF‖^2 - ‖PF-(0.90970443 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000103671045) hm hg
    (group_cut_loss _ _ _ hF hZ) hv (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num

theorem group_fine_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*34.419)
    (hm : 0.00115111043 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00115088793)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ 0.000008655007 * ‖Z‖^2) :
    0.00095947905 < ‖PF‖^2 - ‖PF-(0.91306402 : ℝ) • Z‖^2 := by
  refine lt_of_lt_of_le ?_ (denominator_change F PF Z₀ Z (d:=0.000099804525) hm hg
    (group_cut_loss _ _ _ hF hZ) hv (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num

#print axioms group_cut_loss
#print axioms group_original_credit
#print axioms group_conditioned_credit
#print axioms group_fine_credit

end
end PrimeGap37.Helmert.Grouped

end

section


/-!
  target168_helmcert_method.md §10. Only the frozen unprojected 535600
  direction is priced here. The two new norm endpoints stay explicit.
-/

open scoped InnerProductSpace
namespace PrimeGap37.Helmert.Joint
noncomputable section

def margin (I V : ℝ) : ℝ :=
  0.002032920079 - 0.000000763398 * Real.sqrt I - Real.sqrt (V * 0.002032612756)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem tail_loss (F Z₀ Z : H) {I : ℝ}
    (hF : ‖F‖^2 ≤ I) (hz : ‖Z₀-Z‖ ≤ 0.00000029 * 2.632406) :
    ⟪F,Z₀-Z⟫_ℝ ≤ 0.000000763398 * Real.sqrt I := by
  have hf : ‖F‖ ≤ Real.sqrt I := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hF
  rw [mul_comm]
  refine ((le_abs_self _).trans (abs_real_inner_le_norm F (Z₀-Z))).trans ?_
  exact mul_le_mul hf (hz.trans (by norm_num)) (norm_nonneg _) (Real.sqrt_nonneg I)

theorem price (F PF Z₀ Z : H) {I V r : ℝ}
    (hF : ‖F‖^2 ≤ I) (hz : ‖Z₀-Z‖ ≤ 0.00000029 * 2.632406)
    (hm : 0.002032920079 ≤ ⟪F,Z₀⟫_ℝ) (hg : ‖Z‖^2 ≤ 0.002032612756)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ V * ‖Z‖^2) (hV : 0 ≤ V) (hr : 0 ≤ r) :
    2*r*margin I V - r^2*0.002032612756 ≤ ‖PF‖^2 - ‖PF-r • Z‖^2 := by
  exact denominator_change F PF Z₀ Z hm hg (tail_loss _ _ _ hF hz) hv hV
    (Real.sq_sqrt (by positivity)).ge (Real.sqrt_nonneg _) hr

theorem best_price (F PF Z₀ Z : H) {I V : ℝ}
    (hF : ‖F‖^2 ≤ I) (hz : ‖Z₀-Z‖ ≤ 0.00000029 * 2.632406)
    (hm : 0.002032920079 ≤ ⟪F,Z₀⟫_ℝ) (hg : ‖Z‖^2 ≤ 0.002032612756)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ V * ‖Z‖^2) (hV : 0 ≤ V) (hb : 0 ≤ margin I V) :
    (margin I V)^2 / 0.002032612756 ≤
      ‖PF‖^2 - ‖PF-(margin I V / 0.002032612756) • Z‖^2 := by
  exact le_trans (by exact le_of_eq (by ring)) (price F PF Z₀ Z hF hz hm hg hv hV
    (r:=margin I V / 0.002032612756) (by positivity))

theorem price_target (F PF Z₀ Z : H) {I V c : ℝ}
    (hF : ‖F‖^2 ≤ I) (hz : ‖Z₀-Z‖ ≤ 0.00000029 * 2.632406)
    (hm : 0.002032920079 ≤ ⟪F,Z₀⟫_ℝ) (hg : ‖Z‖^2 ≤ 0.002032612756)
    (hv : ⟪F-PF,Z⟫_ℝ^2 ≤ V * ‖Z‖^2) (hV : 0 ≤ V) (hc : 0 ≤ c)
    (h : 0.000000763398 * Real.sqrt I + Real.sqrt (V*0.002032612756) +
      Real.sqrt (c*0.002032612756) ≤ 0.002032920079) :
    c ≤ ‖PF‖^2 - ‖PF-(margin I V / 0.002032612756) • Z‖^2 := by
  have hb : Real.sqrt (c*0.002032612756) ≤ margin I V := by unfold margin; linarith
  refine le_trans ?_ (best_price F PF Z₀ Z hF hz hm hg hv hV ((Real.sqrt_nonneg _).trans hb))
  rw [le_div_iff₀ (by norm_num)]
  simpa only [Real.sq_sqrt (show 0 ≤ c*0.002032612756 by positivity)] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2

#print axioms tail_loss
#print axioms price
#print axioms best_price
#print axioms price_target

end
end PrimeGap37.Helmert.Joint
end

section



/-!
  target168_helmcert_method.md §12, actual owner cells and tag thresholds.
  All tail sizes in the first lemma are in units of H = 48Δ.
-/

open Finset
namespace PrimeGap37.Helmert.Mask
noncomputable section
open Box (Owner Grid Table)

def cells (x : Grid) : Tag := fun i => (x i).val
def heavy (j : Tag) (a : ℕ) : Finset Owner := univ.filter fun i => a ≤ j i
def region (j : Tag) : Prop :=
  3 ≤ (heavy j 1166).card ∨ 2 ≤ (heavy j 2096).card

instance : DecidablePred region := fun j => by unfold region; infer_instance

theorem witness (x : Grid) (t : Owner → ℝ) {q : ℝ}
    (hq : 56000 < 48*q) (hu : q ≤ 2952)
    (ht : ∀ i, t i ≤ (cells x i : ℝ) + 1)
    (hk : ∀ i, 0 < t i → q ≤ t i)
    (hf : 8192 < ∑ i, t i + 3*q/2) :
    region (cells x) := by
  by_contra hr
  unfold region at hr
  push Not at hr
  have sm : ((heavy (cells x) 1166).card : ℝ) ≤ 2 := by
    exact_mod_cast (Nat.le_of_lt_succ hr.1)
  have bg : ((heavy (cells x) 2096).card : ℝ) ≤ 1 := by
    exact_mod_cast (Nat.le_of_lt_succ hr.2)
  have cap (i : Owner) : t i ≤ 2952 := by
    have hc : (cells x i : ℝ) ≤ 2951 := by
      exact_mod_cast (show (x i).val ≤ 2951 by omega)
    linarith [ht i]
  have low (i : Owner) (h : 0 < t i) : 1166 ≤ cells x i := by
    by_contra! hn
    have hc : (cells x i : ℝ) ≤ 1165 := by exact_mod_cast Nat.le_of_lt_succ hn
    linarith [ht i, hk i h]
  have high (i : Owner) (h : ¬ 2096 ≤ cells x i) : t i ≤ 2096 := by
    have hc : (cells x i : ℝ) ≤ 2095 := by
      exact_mod_cast (show cells x i ≤ 2095 by omega)
    linarith [ht i]
  rcases le_or_gt q 2096 with hq'|hq'
  · have v (i : Owner) : t i ≤ (if 1166 ≤ cells x i then (2096:ℝ) else 0)
          + (if 2096 ≤ cells x i then (856:ℝ) else 0) := by
      by_cases hi : 0 < t i
      · rw [ite_eq_left (low i hi)]
        split_ifs with h
        · linarith [cap i]
        · linarith [high i h]
      · split_ifs <;> linarith
    have w := sum_le_sum (s:=univ) fun i _ => v i
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at w
    unfold heavy at sm bg
    linarith
  · have v (i : Owner) : t i ≤ (if 2096 ≤ cells x i then (2952:ℝ) else 0) := by
      split_ifs with h
      · exact cap i
      · by_contra! hn
        linarith [hk i hn, high i h]
    have w := sum_le_sum (s:=univ) fun i _ => v i
    rw [← sum_filter, sum_const, nsmul_eq_mul] at w
    unfold heavy at bg
    linarith

theorem mono_region {j k : Tag} (h : ∀ i, j i ≤ k i) (hj : region j) : region k := by
  have hs (a : ℕ) : heavy j a ⊆ heavy k a := fun i hi =>
    mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2.trans (h i)⟩
  exact hj.imp (fun x => x.trans (card_le_card (hs _)))
    (fun x => x.trans (card_le_card (hs _)))

theorem tensor_region (j : Tag) (x : Grid) (hr : region (cells x))
    (ht : tensor j x ≠ 0) : region j := by
  refine mono_region (fun i => ?_) hr
  by_contra! h
  apply ht
  unfold cells at h
  exact prod_eq_zero (mem_univ i) (by simp [D,raw,h.ne',h.not_gt])

def R : Finset Grid := univ.filter fun x => region (cells x)

private theorem restrict_on (S : Finset Grid) (hs : ∀ x ∈ S, region (cells x))
    (A : Finset Tag) (c : Tag → ℝ)
    (ha : ∀ j ∈ A, valid 2952 14810 j) :
    ∑ x ∈ S, (synthesis A c x)^2 ≤ ∑ j ∈ A.filter region, (c j)^2 := by
  have h (x : Grid) (hx : x ∈ S) :
      synthesis A c x = synthesis (A.filter region) c x := by
    unfold synthesis
    refine (sum_subset (filter_subset region A) (fun j hjA hj => ?_)).symm
    by_cases ht : tensor j x = 0
    · simp [ht]
    · exact False.elim (hj (mem_filter.mpr ⟨hjA, tensor_region j x (hs x hx) ht⟩))
  rw [← synthesis_energy (A.filter region) (fun j hj => ha j (mem_filter.mp hj).1)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun x _ _ => sq_nonneg (synthesis (A.filter region) c x)))
  exact sum_le_sum fun x hx => by rw [h x hx]

private theorem region_of_filter (S : Finset Grid) :
    ∀ x ∈ S.filter (fun x => region (cells x)), region (cells x) :=
  fun _ hx => (mem_filter.mp hx).2

theorem restricted (A : Finset Tag) (c : Tag → ℝ)
    (ha : ∀ j ∈ A, valid 2952 14810 j) :
    ∑ x ∈ R, (synthesis A c x)^2 ≤ ∑ j ∈ A.filter region, (c j)^2 :=
  restrict_on R (region_of_filter univ) A c ha

theorem square_part (S : Finset Grid) (u z : Table) {c : ℝ} (hc : 0 < c) :
    2 * ∑ x ∈ S, u x * z x ≤ c * ∑ x ∈ S, (u x)^2 + (1/c) * ∑ x ∈ S, (z x)^2 := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  field_simp
  nlinarith [sq_nonneg (c*u x-z x)]

theorem two_prices (u z : Table) {A V G B c d : ℝ}
    (hu : ∑ x, (u x)^2 ≤ V) (ha : ∑ x ∈ Rᶜ, (u x)^2 ≤ A)
    (hz : ∑ x, (z x)^2 ≤ G) (hb : ∑ x ∈ R, (z x)^2 ≤ B)
    (hc : 0 < c) (hd : c ≤ d) :
    2 * ∑ x, u x * z x ≤ c*V + (d-c)*A + G/d + (1/c-1/d)*B := by
  have hd' := hc.trans_le hd
  have h₁ := square_part R u z hc
  have h₂ := square_part Rᶜ u z hd'
  have ht := add_le_add h₁ h₂
  rw [← mul_add, sum_add_sum_compl] at ht
  have e₁ := mul_le_mul_of_nonneg_left hu hc.le
  have e₂ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hd)
  have e₃ := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1/d by positivity)
  have e₄ := mul_le_mul_of_nonneg_left hb
    (sub_nonneg.mpr (one_div_le_one_div_of_le hc hd))
  rw [← sum_add_sum_compl R] at e₁ e₃
  rw [show G/d = (1/d)*G by ring]
  linarith

theorem cross_price (u z : Table)
    (hu : ∑ x, (u x)^2 ≤ 0.000008655007) (ha : ∑ x ∈ Rᶜ, (u x)^2 ≤ 0.000000679726)
    (hz : ∑ x, (z x)^2 ≤ 0.00115088793) (hb : ∑ x ∈ R, (z x)^2 ≤ 0.00027543937) :
    ∑ x, u x * z x ≤ 0.000071262992 := by
  have h := two_prices u z hu ha hz hb (c:=5.877) (d:=35.888) (by norm_num) (by norm_num)
  linarith

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem masked_credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*34.419)
    (hm : 0.00115111043 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00115088793)
    (hv : ⟪F-PF,Z⟫_ℝ ≤ 0.000071262992) :
    0.00101230736 < ‖PF‖^2 - ‖PF-(0.9378636:ℝ) • Z‖^2 := by
  have h := Grouped.group_cut_loss F Z₀ Z hF hZ
  rw [inner_sub_left] at hv
  rw [inner_sub_right] at h
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

#print axioms witness
#print axioms mono_region
#print axioms tensor_region
#print axioms restricted
#print axioms square_part
#print axioms two_prices
#print axioms cross_price
#print axioms masked_credit

end
end PrimeGap37.Helmert.Mask
end

section


/-!
  target168_helmcert_method.md §14. Nested restrictions on the
  2952-cell grid. Tail and witness sizes here are in units of H = 48Δ.
-/

open Finset
namespace PrimeGap37.Helmert.Hierarchy
noncomputable section
open Box (Owner Grid Table)
open Mask (cells heavy)

def top (j : Tag) : Prop :=
  1 ≤ (heavy j 2340).card ∧ 2 ≤ (heavy j 2096).card
def area (l : ℕ) (j : Tag) : Prop :=
  top j ∨
    (3 ≤ (heavy j l).card ∧ 1 ≤ (heavy j 1820).card ∧ 2 ≤ (heavy j 1489).card) ∨
    (4 ≤ (heavy j l).card ∧ 1 ≤ (heavy j 1489).card) ∨ 5 ≤ (heavy j l).card

instance : DecidablePred top := fun _ => by unfold top; infer_instance
instance (l : ℕ) : DecidablePred (area l) := fun _ => by unfold area; infer_instance

def active (t : Owner → ℝ) := univ.filter fun i => 0 < t i

structure Witness (x : Grid) (t : Owner → ℝ) (q : ℝ) : Prop where
  cap : q ≤ 2952
  cell : ∀ i, t i ≤ (cells x i : ℝ) + 1
  mark : ∀ i, 0 < t i → q ≤ t i
  fail : 8192 < ∑ i, t i + 3*q/2

variable {x : Grid} {t : Owner → ℝ} {q : ℝ}

theorem Witness.large (h : Witness x t q) (i : Owner) : t i ≤ 2952 := by
  have hi : (cells x i : ℝ) ≤ 2951 := by
    exact_mod_cast (show (x i).val ≤ 2951 by omega)
  linarith [h.cell i]

theorem Witness.count (h : Witness x t q) {l : ℕ} (hl : (l : ℝ) < q) :
    (active t).card ≤ (heavy (cells x) l).card := by
  refine card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ i,?_⟩)
  have hp : 0 < t i := (mem_filter.mp hi).2
  by_contra! hc
  have hn : (cells x i : ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt hc
  linarith [h.cell i, h.mark i hp]

theorem Witness.tail (h : Witness x t q) :
    8192 < ((active t).card : ℝ) * 2952 + 3*q/2 := by
  have hi (i : Owner) : t i ≤ if 0 < t i then (2952:ℝ) else 0 := by
    split_ifs
    · exact h.large i
    · linarith
  have hs := sum_le_sum (s:=univ) fun i _ => hi i
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hs
  exact h.fail.trans_le (add_le_add hs le_rfl)

theorem Witness.one (h : Witness x t q) {l : ℕ}
    (hl : ((active t).card:ℝ)*l+3*(l:ℝ)/2 ≤ 8192) :
    1 ≤ (heavy (cells x) l).card := by
  by_contra! hb
  rcases le_or_gt q (l:ℝ) with hq|hq
  · have hi (i : Owner) : t i ≤ if 0 < t i then (l:ℝ) else 0 := by
      split_ifs with hp
      · have hn : cells x i < l := by
          by_contra! hn
          have hw := card_pos.mpr
            (show (heavy (cells x) l).Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ i,hn⟩⟩)
          omega
        have hc : (cells x i : ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt hn
        exact (h.cell i).trans hc
      · linarith
    have hs := sum_le_sum (s:=univ) fun i _ => hi i
    rw [← sum_filter,sum_const,nsmul_eq_mul] at hs
    unfold active at hl
    linarith [h.fail]
  · have H : (active t).card = 0 := by have := h.count hq; omega
    have ht := h.tail
    rw [H] at ht
    norm_num at ht
    linarith [h.cap]

theorem Witness.two (h : Witness x t q) {l : ℕ} (hs : l ≤ 2952)
    (hl : ((active t).card:ℝ)*l+(2952-(l:ℝ))+3*(l:ℝ)/2 ≤ 8192) :
    2 ≤ (heavy (cells x) l).card := by
  by_contra! hb
  rcases le_or_gt q (l:ℝ) with hq|hq
  · have hw : 0 ≤ 2952-(l:ℝ) := sub_nonneg.mpr (by exact_mod_cast hs)
    have hi (i : Owner) : t i ≤ (if 0 < t i then (l:ℝ) else 0) +
        (if l ≤ cells x i then 2952-(l:ℝ) else 0) := by
      split_ifs with hp hc
      · linarith [h.large i]
      · have hx : (cells x i : ℝ) + 1 ≤ l := by
          exact_mod_cast Nat.succ_le_of_lt (not_le.mp hc)
        linarith [h.cell i]
      all_goals linarith
    have hu := sum_le_sum (s:=univ) fun i _ => hi i
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
      nsmul_eq_mul] at hu
    have hm : ((heavy (cells x) l).card : ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ hb
    have hs' := mul_le_mul_of_nonneg_right hm hw
    unfold active at hl
    unfold heavy at hs'
    linarith [h.fail]
  · have H : ((active t).card : ℝ) ≤ 1 := by
      exact_mod_cast (h.count hq).trans (Nat.le_of_lt_succ hb)
    linarith [h.tail, h.cap]

theorem Witness.rank_two (h : Witness x t q) (hn : (active t).card ≤ 2) :
    top (cells x) := by
  have he : ((active t).card:ℝ) ≤ 2 := by exact_mod_cast hn
  exact ⟨h.one (by linarith), h.two (by decide) (by linarith)⟩

theorem Witness.hits (h : Witness x t q) {l : ℕ} (hq : (l : ℝ) < q) :
    area l (cells x) := by
  have hc := h.count hq
  rcases le_or_gt (active t).card 2 with h₂|h₂
  · exact Or.inl (h.rank_two h₂)
  right
  rcases le_or_gt (active t).card 3 with h₃|h₃
  · have he : ((active t).card:ℝ) ≤ 3 := by exact_mod_cast h₃
    exact Or.inl ⟨by omega,h.one (by linarith), h.two (by decide) (by linarith)⟩
  right
  rcases le_or_gt (active t).card 4 with h₄|h₄
  · have he : ((active t).card:ℝ) ≤ 4 := by exact_mod_cast h₄
    exact Or.inl ⟨by omega,h.one (by linarith)⟩
  exact Or.inr (by omega)

theorem Witness.large56000 (h : Witness x t q) (hq : 56000 < 48*q) :
    area 1166 (cells x) := h.hits (by norm_num; linarith)

theorem Witness.large48000 (h : Witness x t q) (hq : 48000 < 48*q) :
    area 1000 (cells x) := h.hits (by norm_num; linarith)

theorem heavy_inc {j k : Tag} {s l : ℕ} (h : j ≤ k) (hl : s ≤ l) :
    (heavy j l).card ≤ (heavy k s).card :=
  card_le_card fun i hi => mem_filter.mpr
    ⟨mem_univ i,hl.trans (((mem_filter.mp hi).2 : l ≤ j i).trans (h i))⟩

theorem top_inc : Monotone top := by
  intro j k h hj
  exact ⟨hj.1.trans (heavy_inc h le_rfl),hj.2.trans (heavy_inc h le_rfl)⟩

theorem area_inc {j k : Tag} {s l : ℕ} (h : j ≤ k) (hl : s ≤ l) :
    area l j → area s k := by
  have hn := heavy_inc h hl
  rintro (ht|⟨ha,hb,hc⟩|⟨ha,hb⟩|ha)
  · exact Or.inl (top_inc h ht)
  · exact Or.inr (Or.inl ⟨ha.trans hn,hb.trans (heavy_inc h le_rfl),
      hc.trans (heavy_inc h le_rfl)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha.trans hn,hb.trans (heavy_inc h le_rfl)⟩))
  · exact Or.inr (Or.inr (Or.inr (ha.trans hn)))

def region (p : Tag → Prop) [DecidablePred p] : Finset Grid :=
  univ.filter fun x => p (cells x)

private theorem restrict_on {p : Tag → Prop} [DecidablePred p] (hp : Monotone p)
    (S : Finset Grid) (hs : ∀ x ∈ S, p (cells x))
    (A : Finset Tag) (c : Tag → ℝ) (ha : ∀ j ∈ A, valid 2952 14810 j) :
    ∑ y ∈ S, (synthesis A c y)^2 ≤ ∑ j ∈ A.filter p, (c j)^2 := by
  have h (y : Grid) (hy : y ∈ S) : synthesis A c y = synthesis (A.filter p) c y := by
    unfold synthesis
    refine (sum_subset (filter_subset p A) (fun j hjA hj => ?_)).symm
    by_cases ht : tensor j y = 0
    · simp [ht]
    have hu : cells y ≤ j := by
      intro i
      by_contra! hn
      apply ht
      unfold cells at hn
      exact prod_eq_zero (mem_univ i) (by simp [D,raw,hn.ne',hn.not_gt])
    exact False.elim (hj (mem_filter.mpr ⟨hjA,hp hu (hs y hy)⟩))
  rw [← synthesis_energy (A.filter p) (fun j hj => ha j (mem_filter.mp hj).1)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun y _ _ => sq_nonneg (synthesis (A.filter p) c y)))
  exact sum_le_sum fun y hy => by rw [h y hy]

private theorem region_of_filter (p : Tag → Prop) [DecidablePred p] (S : Finset Grid) :
    ∀ x ∈ S.filter (fun x => p (cells x)), p (cells x) := fun _ hx => (mem_filter.mp hx).2

theorem top_bound (A : Finset Tag) (c : Tag → ℝ) (ha : ∀ j ∈ A, valid 2952 14810 j) :
    ∑ y ∈ region top, (synthesis A c y)^2 ≤ ∑ j ∈ A.filter top, (c j)^2 :=
  restrict_on top_inc _ (region_of_filter top univ) A c ha

theorem area_bound (l : ℕ) (A : Finset Tag) (c : Tag → ℝ)
    (ha : ∀ j ∈ A, valid 2952 14810 j) :
    ∑ y ∈ region (area l), (synthesis A c y)^2 ≤ ∑ j ∈ A.filter (area l), (c j)^2 :=
  restrict_on (fun _ _ h => area_inc h le_rfl) _ (region_of_filter (area l) univ) A c ha

private theorem inc_on {p r : Tag → Prop} [DecidablePred p] [DecidablePred r]
    (h : ∀ j, p j → r j) (S : Finset Grid) :
    S.filter (fun y => p (cells y)) ⊆ S.filter (fun y => r (cells y)) :=
  fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, h (cells i) (mem_filter.mp hi).2⟩

theorem nested : region top ⊆ region (area 1166) ∧
    region (area 1166) ⊆ region (area 1000) :=
  ⟨inc_on (p:=top) (r:=area 1166) (fun _ hi => Or.inl hi) univ,
    inc_on (p:=area 1166) (r:=area 1000) (fun _ hi => area_inc le_rfl (by decide) hi) univ⟩

private theorem partition_price (A B C : Finset Grid) (hab : A ⊆ B) (hbc : B ⊆ C)
    (u z : Table)
    (hu : ∑ x, (u x)^2 ≤ 0.000008655007)
    (ha : ∑ x ∈ Aᶜ, (u x)^2 ≤ 0.000004254127)
    (hb : ∑ x ∈ Bᶜ, (u x)^2 ≤ 0.000000679726)
    (hc : ∑ x ∈ Cᶜ, (u x)^2 ≤ 0.000000137156)
    (hz : ∑ x, (z x)^2 ≤ 0.00115088793)
    (h₁ : ∑ x ∈ A, (z x)^2 ≤ 0.00005513307)
    (h₂ : ∑ x ∈ B, (z x)^2 ≤ 0.00017929376)
    (h₃ : ∑ x ∈ C, (z x)^2 ≤ 0.00026999846) :
    ∑ x, u x * z x ≤ 0.000054650305 := by
  have h₀ := Mask.square_part A u z (c:=3.539) (by norm_num)
  have h₄ := Mask.square_part (B \ A) u z (c:=5.894) (by norm_num)
  have h₅ := Mask.square_part (C \ B) u z (c:=12.93) (by norm_num)
  have h₆ := Mask.square_part Cᶜ u z (c:=80.141) (by norm_num)
  simp only [sum_sdiff_eq_sub hab] at h₄
  simp only [sum_sdiff_eq_sub hbc] at h₅
  have h₇ := sum_add_sum_compl A (fun i => (u i)^2)
  have h₈ := sum_add_sum_compl B (fun i => (u i)^2)
  have h₉ := sum_add_sum_compl C (fun i => (u i)^2)
  have h₁₀ := sum_add_sum_compl C (fun i => (z i)^2)
  have h₁₁ := sum_add_sum_compl C (fun i => u i * z i)
  linarith

theorem cross_price (u z : Table)
    (hu : ∑ x, (u x)^2 ≤ 0.000008655007)
    (ha : ∑ x ∈ (region top)ᶜ, (u x)^2 ≤ 0.000004254127)
    (hb : ∑ x ∈ (region (area 1166))ᶜ, (u x)^2 ≤ 0.000000679726)
    (hc : ∑ x ∈ (region (area 1000))ᶜ, (u x)^2 ≤ 0.000000137156)
    (hz : ∑ x, (z x)^2 ≤ 0.00115088793)
    (h₁ : ∑ x ∈ region top, (z x)^2 ≤ 0.00005513307)
    (h₂ : ∑ x ∈ region (area 1166), (z x)^2 ≤ 0.00017929376)
    (h₃ : ∑ x ∈ region (area 1000), (z x)^2 ≤ 0.00026999846) :
    ∑ x, u x * z x ≤ 0.000054650305 :=
  partition_price _ _ _ nested.1 nested.2 u z hu ha hb hc hz h₁ h₂ h₃

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem credit (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*34.419)
    (hm : 0.00115111043 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00115088793)
    (hv : ⟪F-PF,Z⟫_ℝ ≤ 0.000054650305) :
    0.00104370803 < ‖PF‖^2 - ‖PF-(0.95229827:ℝ) • Z‖^2 := by
  have h := Grouped.group_cut_loss F Z₀ Z hF hZ
  rw [inner_sub_left] at hv
  rw [inner_sub_right] at h
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

#print axioms Witness.large
#print axioms Witness.count
#print axioms Witness.tail
#print axioms Witness.one
#print axioms Witness.two
#print axioms Witness.rank_two
#print axioms Witness.hits
#print axioms Witness.large56000
#print axioms Witness.large48000
#print axioms heavy_inc
#print axioms top_inc
#print axioms area_inc
#print axioms top_bound
#print axioms area_bound
#print axioms nested
#print axioms cross_price
#print axioms credit

end
end PrimeGap37.Helmert.Hierarchy
end

section



/-! target168_helmcert_method.md §16. Actual physical size, 37 owner grid
    and two lower witness thresholds. No assumption on a different measure. -/
open Finset
namespace PrimeGap37.Helmert.Layers
noncomputable section
open PrimeGap37.HelmProjection (S H delta bin physical_cap)
open Box (Grid Owner Table)
open Hierarchy (top area region)
open Mask (heavy cells)

theorem caps :
    67 < 2000 * (48000 * delta) ∧ 2000 * (48000 * delta) ≤ 68 ∧
    56 < 2000 * (40000 * delta) ∧ 2000 * (40000 * delta) ≤ 57 ∧
    2000 * (56000 * delta) ≤ 79 ∧ 0 < H ∧
    2000 * (2340 * H) ≤ 158 ∧ 2000 * (2096 * H) ≤ 142 ∧
    2000 * (1820 * H) ≤ 123 ∧ 2000 * (1489 * H) ≤ 101 := by
  norm_num [H,delta]

def small (j : Tag) (b n : ℕ) := (heavy j b).card ≤ n

theorem top_excluded (j : Tag) (h : ¬ top j) : small j 2340 0 ∨ small j 2096 1 := by
  unfold top at h
  unfold small
  omega

theorem area_excluded (j : Tag) (l : ℕ) (h : ¬ area l j) :
    (small j l 2 ∧ (small j 2340 0 ∨ small j 2096 1)) ∨
    (small j l 3 ∧ (small j 1820 0 ∨ small j 1489 1)) ∨
    (small j l 4 ∧ small j 1489 0) := by
  unfold area top at h
  unfold small
  omega

def above (t : Owner → ℝ) (b : ℕ) := univ.filter fun i => b < bin (t i)
theorem to_bins (t : Owner → ℝ) (x : Grid)
    (ht : ∀ i, t i ≤ (cells x i + 1 : ℝ)*H)
    {a b n : ℕ} (hab : 2000*((a:ℝ)*H) ≤ b) (hn : small (cells x) a n) :
    (above t b).card ≤ n := by
  refine le_trans (card_le_card ?_) hn
  intro i hi
  refine mem_filter.mpr ⟨mem_univ i,?_⟩
  by_contra! hx
  have h₁ : (cells x i + 1 : ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt hx
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ H by norm_num [H,delta])
  have h₃ : bin (t i) ≤ b := Nat.ceil_le.mpr (by linarith [ht i])
  exact (not_lt.mpr h₃) (mem_filter.mp hi).2

theorem owners (a : Finset Owner) (t : Owner → ℝ) {p n : ℕ}
    (hp : (p = 56 ∧ n = 9) ∨ (p = 67 ∧ n = 8))
    (ht : ∀ i ∈ a, (p:ℝ) < 2000*t i) (hs : ∑ i ∈ a, t i ≤ S) :
    a.card ≤ n ∧ ∑ i ∈ a, bin (t i) ≤ 551 + a.card := by
  have h₀ : (a.card:ℝ) * p ≤ 2000 * ∑ i ∈ a, t i := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (ht i hi).le
  have h₁ : (∑ i ∈ a, (bin (t i):ℝ)) ≤ ∑ i ∈ a, (2000*t i + 1) := by
    refine sum_le_sum fun i hi => ?_
    exact (Nat.ceil_lt_add_one (le_trans (Nat.cast_nonneg p) (ht i hi).le)).le
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at h₁
  constructor
  · have hw : (a.card:ℝ)*p < 552 := by linarith [physical_cap.1]
    have hv : a.card*p < 552 := by exact_mod_cast hw
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · have h₂ : (↑(∑ i ∈ a, bin (t i)) : ℝ) < 552 + (a.card:ℝ) := by
      rw [Nat.cast_sum]
      linarith [physical_cap.1]
    have h₃ : ∑ i ∈ a, bin (t i) < 552 + a.card := by exact_mod_cast h₂
    omega

theorem mark_bins {ι : Type} (a : Finset ι) (v : ι → ℝ) {t : ℝ}
    (ha : a.Nonempty) (hv : ∀ i ∈ a, 0 ≤ v i) (ht : ∑ i ∈ a, v i ≤ t) :
    ∑ i ∈ a, bin (v i) ≤ bin t + a.card - 1 := by
  have h₁ : (∑ i ∈ a, (bin (v i):ℝ)) < ∑ i ∈ a, (2000*v i+1) := by
    refine sum_lt_sum_of_nonempty ha fun i hi => ?_
    exact Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (hv i hi))
  have h₂ : (↑(∑ i ∈ a, bin (v i)):ℝ) < (bin t:ℝ)+a.card := by
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at h₁
    rw [Nat.cast_sum]
    unfold bin at *
    linarith [Nat.le_ceil (2000*t)]
  have h₃ : ∑ i ∈ a, bin (v i) < bin t + a.card := by exact_mod_cast h₂
  omega

theorem mark_count {ι : Type} (a : Finset ι) (v : ι → ℝ) {p k : ℕ}
    (hp : (p = 56 ∧ k = 3) ∨ (p = 67 ∧ k = 2))
    (hv : ∀ i ∈ a, (p:ℝ) < 2000*v i) (ht : ∑ i ∈ a, v i ≤ 2952*H) :
    a.card ≤ k := by
  rcases a.eq_empty_or_nonempty with h|h
  · simp [h]
  have he : (a.card:ℝ)*p < 2000 * ∑ i ∈ a, v i := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_lt_sum_of_nonempty h hv
  have hw : (a.card:ℝ)*p < 199 := by linarith [physical_cap.2.2.1]
  have hx : a.card*p < 199 := by exact_mod_cast hw
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem hit {ι : Type} (a : Finset ι) (v : ι → ℝ) {m : ℝ} {p : ℕ}
    (hp : (p:ℝ) < 2000*m) (hm : ∀ i ∈ a, m ≤ v i)
    (hf : S < (∑ i ∈ a, v i) + 3*m/2) :
    p+1 ≤ bin m ∧ (∀ i ∈ a, bin m ≤ bin (v i)) ∧
    1104 ≤ 2*(∑ i ∈ a, bin (v i)) + 3*bin m := by
  refine ⟨Nat.lt_ceil.mpr hp,fun i hi => Nat.ceil_mono (by linarith [hm i hi]),?_⟩
  have he : 2000 * ∑ i ∈ a, v i ≤ (↑(∑ i ∈ a, bin (v i)):ℝ) := by
    rw [mul_sum,Nat.cast_sum]
    exact sum_le_sum fun i _ => Nat.le_ceil _
  have hm' : 2000*m ≤ (bin m:ℝ) := Nat.le_ceil _
  have h₁ : (1103:ℝ) < 2*(↑(∑ i ∈ a, bin (v i)):ℝ)+3*(bin m:ℝ) := by
    linarith [physical_cap.2.1]
  have h₂ : 1103 < 2*(∑ i ∈ a, bin (v i))+3*bin m := by exact_mod_cast h₁
  exact h₂

theorem first_bin {s p m : ℕ} (hm : p+1 ≤ m) (h : 1104 ≤ 2*s+3*m) :
    ∃! j : ℕ, p+1 ≤ j ∧ j ≤ m ∧ 1104 ≤ 2*s+3*j ∧
      (j=p+1 ∨ 2*s+3*(j-1) < 1104) := by
  refine ⟨max (p+1) ((1106-2*s)/3), ?_, ?_⟩
  · omega
  · intro j hj
    omega

def squares (D : Finset Grid) (f r : Table) := ∑ x ∈ D, (r x*f x)^2

structure Conditional (D : Finset Grid) (f r a : Table) (p L V : ℝ) : Prop where
  proportion : ∀ x ∈ D, 0 ≤ a x ∧ 0 ≤ r x ∧ r x ≤ 1 ∧ r x - a x ≤ p
  lower_marks : ∑ x ∈ D, a x*(f x)^2 ≤ L
  all_marks : ∑ x ∈ D, r x*(f x)^2 ≤ V

theorem Conditional.bound {D : Finset Grid} {f r a : Table} {p L V : ℝ}
    (h : Conditional D f r a p L V) (hp : 0 ≤ p) :
    squares D f r ≤ L + p*V := by
  calc
    _ ≤ ∑ x ∈ D, (a x*(f x)^2 + p*(r x*(f x)^2)) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨ha,hr,hu,hw⟩ := h.proportion x hx
      have he : (r x)^2 ≤ a x + p*r x := by
        nlinarith only [mul_le_mul_of_nonneg_right hw hr, mul_le_mul_of_nonneg_right hu ha]
      have ht := mul_le_mul_of_nonneg_right he (sq_nonneg (f x))
      linear_combination ht
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add h.lower_marks (mul_le_mul_of_nonneg_left h.all_marks hp)

theorem top_square (f r a : Table)
    (h : Conditional (region top)ᶜ f r a 0.10 0.000000137155833 0.000010212574927) :
    squares (region top)ᶜ f r ≤ 0.000001158414 :=
  (h.bound (by norm_num)).trans (by norm_num)

theorem middle_square (f r a : Table)
    (h : Conditional (region (area 1166))ᶜ f r a 0.021 0.000000065791260 0.000000679725572) :
    squares (region (area 1166))ᶜ f r ≤ 0.000000080066 :=
  (h.bound (by norm_num)).trans (by norm_num)

theorem outer_square (f r a : Table)
    (h : Conditional (region (area 1000))ᶜ f r a 0.010 0.000000065791260 0.000000137155833) :
    squares (region (area 1000))ᶜ f r ≤ 0.000000067163 :=
  (h.bound (by norm_num)).trans (by norm_num)

#print axioms caps
#print axioms top_excluded
#print axioms area_excluded
#print axioms to_bins
#print axioms owners
#print axioms mark_bins
#print axioms mark_count
#print axioms hit
#print axioms first_bin
#print axioms Conditional.bound
#print axioms top_square
#print axioms middle_square
#print axioms outer_square

end
end PrimeGap37.Helmert.Layers
end

section


/-! target168_helmcert_method.md §§15–16. Priced nested restrictions.
    The directed mixed integrals and finite Gram bounds are external inputs. -/
open Finset
namespace PrimeGap37.Helmert.LayerPrice
open Box (Grid Table)
open Hierarchy (top area region nested)
noncomputable section

structure Caps (u z : Table) (L M N G X Y Z : ℝ) : Prop where
  effective : ∑ x, (u x)^2 ≤ 0.000008655007
  top_compl : ∑ x ∈ (region top)ᶜ, (u x)^2 ≤ L
  middle_compl : ∑ x ∈ (region (area 1166))ᶜ, (u x)^2 ≤ M
  outer_compl : ∑ x ∈ (region (area 1000))ᶜ, (u x)^2 ≤ N
  gram : ∑ x, (z x)^2 ≤ G
  top_sq : ∑ x ∈ region top, (z x)^2 ≤ X
  middle_sq : ∑ x ∈ region (area 1166), (z x)^2 ≤ Y
  outer_sq : ∑ x ∈ region (area 1000), (z x)^2 ≤ Z

theorem sharper (f r a b z : Table) {G X Y Z : ℝ}
    (hv : ∑ x, (r x*f x)^2 ≤ 0.000008655007)
    (h₁ : Layers.Conditional (region top)ᶜ f r a 0.10 0.000000137155833 0.000010212574927)
    (h₂ : Layers.Conditional (region (area 1166))ᶜ f r b
      0.021 0.000000065791260 0.000000679725572)
    (h₃ : Layers.Conditional (region (area 1000))ᶜ f r b
      0.010 0.000000065791260 0.000000137155833)
    (hg : ∑ x, (z x)^2 ≤ G)
    (hx : ∑ x ∈ region top, (z x)^2 ≤ X)
    (hy : ∑ x ∈ region (area 1166), (z x)^2 ≤ Y)
    (hz : ∑ x ∈ region (area 1000), (z x)^2 ≤ Z) :
    Caps (fun x => r x*f x) z 0.000001158414 0.000000080066 0.000000067163 G X Y Z :=
  ⟨hv, Layers.top_square f r a h₁, Layers.middle_square f r b h₂,
   Layers.outer_square f r b h₃, hg, hx, hy, hz⟩

private theorem partition (A B C : Finset Grid) (hab : A ⊆ B) (hbc : B ⊆ C)
    (u z : Table) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    2 * ∑ x, u x * z x ≤
      a * (∑ x, (u x)^2) + (b-a) * (∑ x ∈ Aᶜ, (u x)^2) +
      (c-b) * (∑ x ∈ Bᶜ, (u x)^2) + (d-c) * (∑ x ∈ Cᶜ, (u x)^2) +
      (1/d) * (∑ x, (z x)^2) + (1/a-1/b) * (∑ x ∈ A, (z x)^2) +
      (1/b-1/c) * (∑ x ∈ B, (z x)^2) + (1/c-1/d) * (∑ x ∈ C, (z x)^2) := by
  have h₁ := Mask.square_part A u z ha
  have h₂ := Mask.square_part (B \ A) u z hb
  have h₃ := Mask.square_part (C \ B) u z hc
  have h₄ := Mask.square_part Cᶜ u z hd
  have he (D : Finset Grid) (w : Table) : ∑ x ∈ Dᶜ, w x = ∑ x, w x - ∑ x ∈ D, w x :=
    eq_sub_of_add_eq (sum_compl_add_sum D w)
  simp only [sum_sdiff_eq_sub hab] at h₂
  simp only [sum_sdiff_eq_sub hbc] at h₃
  simp only [he] at h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

theorem price {u z : Table} {L M N G X Y Z a b c d : ℝ}
    (h : Caps u z L M N G X Y Z)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    2 * ∑ x, u x * z x ≤
      a * 0.000008655007 + (b-a)*L + (c-b)*M + (d-c)*N +
      (1/d)*G + (1/a-1/b)*X + (1/b-1/c)*Y + (1/c-1/d)*Z := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have hd := hc.trans_le hcd
  refine (partition _ _ _ nested.1 nested.2 u z ha hb hc hd).trans ?_
  have f₁ := mul_le_mul_of_nonneg_left h.effective ha.le
  have f₂ := mul_le_mul_of_nonneg_left h.top_compl (sub_nonneg.mpr hab)
  have f₃ := mul_le_mul_of_nonneg_left h.middle_compl (sub_nonneg.mpr hbc)
  have f₄ := mul_le_mul_of_nonneg_left h.outer_compl (sub_nonneg.mpr hcd)
  have f₅ := mul_le_mul_of_nonneg_left h.gram (show 0 ≤ 1/d by positivity)
  have f₆ := mul_le_mul_of_nonneg_left h.top_sq (sub_nonneg.mpr (one_div_le_one_div_of_le ha hab))
  have f₇ := mul_le_mul_of_nonneg_left h.middle_sq (sub_nonneg.mpr (one_div_le_one_div_of_le hb hbc))
  have f₈ := mul_le_mul_of_nonneg_left h.outer_sq (sub_nonneg.mpr (one_div_le_one_div_of_le hc hcd))
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add f₁ f₂) f₃) f₄) f₅) f₆) f₇) f₈

theorem cross15 {u z : Table}
    (h : Caps u z 0.000004254127 0.000000679726 0.000000137156
      0.00106257176 0.00004735364 0.00017733012 0.00027084285) :
    ∑ x, u x*z x ≤ 0.000053533967 := by
  have h₁ := price h (a:=3.2802) (b:=6.0302) (c:=13.1283) (d:=75.9768)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem cross960 {u z : Table}
    (h : Caps u z 0.000001158414 0.000000080066 0.000000067163
      0.00115088793 0.00005513307 0.00017929376 0.00026999846) :
    ∑ x, u x*z x ≤ 0.000040674643 := by
  have h₁ := price h (a:=2.7119) (b:=10.7303) (c:=83.8435) (d:=114.5238)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

theorem cross1080 {u z : Table}
    (h : Caps u z 0.000001158414 0.000000080066 0.000000067163
      0.00106257176 0.00004735364 0.00017733012 0.00027084285) :
    ∑ x, u x*z x ≤ 0.000039070681 := by
  have h₁ := price h (a:=2.5133) (b:=10.9788) (c:=85.1314) (d:=108.5733)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem extended_cut_loss (F Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hz : ‖Z₀-Z‖ ≤ 0.0000000137*42.518) :
    ⟪F,Z₀-Z⟫_ℝ ≤ 0.000000582498 := by
  have h : ‖F‖ ≤ 1.000001 := by nlinarith
  exact ((le_abs_self _).trans (abs_real_inner_le_norm F (Z₀-Z))).trans
    ((mul_le_mul h hz (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem credit15 (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*42.518)
    (hm : 0.00111640522 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00106257176)
    (hv : ⟪F-PF,Z⟫_ℝ ≤ 0.000053533967) :
    0.00106200582 < ‖PF‖^2 - ‖PF-(0.99973366:ℝ) • Z‖^2 := by
  have h := extended_cut_loss F Z₀ Z hF hZ
  rw [inner_sub_left] at hv
  rw [inner_sub_right] at h
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

theorem credit960 (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*34.419)
    (hm : 0.00115111043 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00115088793)
    (hv : ⟪F-PF,Z⟫_ℝ ≤ 0.000040674643) :
    0.00107049574 < ‖PF‖^2 - ‖PF-(0.96444164:ℝ) • Z‖^2 := by
  have h := Grouped.group_cut_loss F Z₀ Z hF hZ
  rw [inner_sub_left] at hv
  rw [inner_sub_right] at h
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

theorem credit1080 (F PF Z₀ Z : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*42.518)
    (hm : 0.00111640522 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00106257176)
    (hv : ⟪F-PF,Z⟫_ℝ ≤ 0.000039070681) :
    0.00109112156 < ‖PF‖^2 - ‖PF-(1.01334525:ℝ) • Z‖^2 := by
  have h := extended_cut_loss F Z₀ Z hF hZ
  rw [inner_sub_left] at hv
  rw [inner_sub_right] at h
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith

theorem funds960 (L : ℝ) (h : 0.000308573581687 < L) :
    0.001379069321687 < L + 0.00107049574 := by linarith

theorem funds1080 (L : ℝ) (h : 0.000308573581687 < L) :
    0.001399695141687 < L + 0.00109112156 := by linarith

#print axioms sharper
#print axioms price
#print axioms cross15
#print axioms cross960
#print axioms cross1080
#print axioms extended_cut_loss
#print axioms credit15
#print axioms credit960
#print axioms credit1080
#print axioms funds960
#print axioms funds1080

end
end PrimeGap37.Helmert.LayerPrice
end

section


/-! target168_helmcert_method.md §17. Five classes of the old first failures.
The directed class masses, superlevel probabilities and Gram bounds are external. -/
open Finset
namespace PrimeGap37.Helmert.Columns
open Box (Grid Table)
open Hierarchy (top area region nested)
noncomputable section

structure Failure where
  small : Table
  low₂ : Table
  low₃ : Table
  rest : Table
  rank₂ : Table

def Failure.all (v : Failure) (x : Grid) : ℝ :=
  v.small x + v.low₂ x + v.low₃ x + v.rest x + v.rank₂ x

structure Conditions (v : Failure) (f : Table) : Prop where
  nonneg : ∀ x, 0 ≤ v.small x ∧ 0 ≤ v.low₂ x ∧ 0 ≤ v.low₃ x ∧ 0 ≤ v.rest x ∧ 0 ≤ v.rank₂ x
  unit : ∀ x, v.all x ≤ 1
  high : ∀ x, v.rest x + v.rank₂ x ≤ 0.345
  off_top : ∀ x ∉ region top, v.rank₂ x = 0 ∧ v.low₃ x + v.rest x ≤ 0.087
  off_middle : ∀ x ∉ region (area 1166), v.rest x = 0 ∧ v.low₂ x + v.low₃ x ≤ 0.018
  off_outer : ∀ x ∉ region (area 1000), v.low₃ x = 0 ∧ v.low₂ x ≤ 0.003
  small_sq : ∑ x, v.small x*(f x)^2 ≤ 0.000000065791260
  low₂_sq : ∑ x, v.low₂ x*(f x)^2 ≤ 0.000000071364573
  low₃_sq : ∑ x, v.low₃ x*(f x)^2 ≤ 0.000000542569740
  rest_sq : ∑ x, v.rest x*(f x)^2 ≤ 0.000009532849355
  rank₂_sq : ∑ x, v.rank₂ x*(f x)^2 ≤ 0.000012573942022

structure Prices (a b c d l m n p q : ℝ) : Prop where
  positive : 0 < a
  ab : a ≤ b
  bc : b ≤ c
  cd : c ≤ d
  first : a*1.345 ≤ l ∧ a*1.345 ≤ m ∧ a*1.345 ≤ n ∧ a*0.345 ≤ p ∧ a*0.345 ≤ q
  second : b*1.087 ≤ l ∧ b*1.087 ≤ m ∧ b*0.087 ≤ n ∧ b*0.087 ≤ p
  third : c*1.018 ≤ l ∧ c*0.018 ≤ m ∧ c*0.018 ≤ n
  fourth : d*1.003 ≤ l ∧ d*0.003 ≤ m

def bill (v : Failure) (f : Table) (l m n p q : ℝ) (x : Grid) : ℝ :=
  (l * v.small x + m * v.low₂ x + n * v.low₃ x + p * v.rest x + q * v.rank₂ x)*(f x)^2

theorem conditional_square {r w p : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (hw : 0 ≤ w) (hp : r - w ≤ p) : r^2 ≤ w + p*r := by
  nlinarith only [mul_le_mul_of_nonneg_right hp hr, mul_le_mul_of_nonneg_right hu hw]

variable {v : Failure} {f : Table} {a b c d l m n p q : ℝ}

theorem condition_mul (hv : Conditions v f) (x : Grid) {w price cost : ℝ}
    (hpr : 0 ≤ price) (hw : 0 ≤ w) (he : v.all x - w ≤ cost)
    (ht : price*(w+cost*v.all x) ≤
      l * v.small x + m * v.low₂ x + n * v.low₃ x + p * v.rest x + q * v.rank₂ x) :
    price * (v.all x * f x)^2 ≤ bill v f l m n p q x := by
  obtain ⟨hs,hi,hj,hk,hr⟩ := hv.nonneg x
  have hu : 0 ≤ v.all x := by unfold Failure.all; positivity
  have hz := conditional_square hu (hv.unit x) hw he
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hz hpr).trans ht) (sq_nonneg _)

theorem first_price (hv : Conditions v f) (h : Prices a b c d l m n p q) (x : Grid) :
    a * (v.all x*f x)^2 ≤ bill v f l m n p q x := by
  obtain ⟨hs,hi,hj,hk,hr⟩ := hv.nonneg x
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.first
  refine condition_mul hv x (cost:=0.345) (w:=v.small x + v.low₂ x + v.low₃ x)
    h.positive.le (by positivity) ?_ ?_
  · unfold Failure.all
    linarith only [hv.high x]
  · unfold Failure.all
    linarith only [mul_le_mul_of_nonneg_right h₁ hs,mul_le_mul_of_nonneg_right h₂ hi,
      mul_le_mul_of_nonneg_right h₃ hj,mul_le_mul_of_nonneg_right h₄ hk,
      mul_le_mul_of_nonneg_right h₅ hr]

theorem second_price (hv : Conditions v f) (h : Prices a b c d l m n p q)
    {x : Grid} (hx : x ∉ region top) :
    b * (v.all x*f x)^2 ≤ bill v f l m n p q x := by
  obtain ⟨hs,hi,hj,hk,_⟩ := hv.nonneg x
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.second
  obtain ⟨hr,hu⟩ := hv.off_top x hx
  refine condition_mul hv x (cost:=0.087) (w:=v.small x + v.low₂ x)
    (h.positive.le.trans h.ab) (by positivity) ?_ ?_
  · unfold Failure.all
    linarith only [hr,hu]
  · unfold Failure.all
    rw [hr]
    linarith only [mul_le_mul_of_nonneg_right h₁ hs,mul_le_mul_of_nonneg_right h₂ hi,
      mul_le_mul_of_nonneg_right h₃ hj,mul_le_mul_of_nonneg_right h₄ hk]

private theorem exclude {A B : Finset Grid} {x : Grid} (h : A ⊆ B) (hx : x ∉ B) :
    x ∉ A := fun hy => hx (h hy)

theorem third_price (hv : Conditions v f) (h : Prices a b c d l m n p q)
    {x : Grid} (hx : x ∉ region (area 1166)) :
    c * (v.all x*f x)^2 ≤ bill v f l m n p q x := by
  obtain ⟨hs,hi,hj,_,_⟩ := hv.nonneg x
  obtain ⟨h₁,h₂,h₃⟩ := h.third
  have hr := (hv.off_top x (exclude nested.1 hx)).1
  obtain ⟨hk,hu⟩ := hv.off_middle x hx
  refine condition_mul hv x (cost:=0.018) (w:=v.small x)
    ((h.positive.le.trans h.ab).trans h.bc) hs ?_ ?_
  · unfold Failure.all
    linarith only [hr,hk,hu]
  · unfold Failure.all
    rw [hr,hk]
    linarith only [mul_le_mul_of_nonneg_right h₁ hs,mul_le_mul_of_nonneg_right h₂ hi,
      mul_le_mul_of_nonneg_right h₃ hj]

theorem fourth_price (hv : Conditions v f) (h : Prices a b c d l m n p q)
    {x : Grid} (hx : x ∉ region (area 1000)) :
    d * (v.all x*f x)^2 ≤ bill v f l m n p q x := by
  obtain ⟨hs,hi,_,_,_⟩ := hv.nonneg x
  obtain ⟨h₁,h₂⟩ := h.fourth
  have hr := (hv.off_top x (exclude nested.1 (exclude nested.2 hx))).1
  have hk := (hv.off_middle x (exclude nested.2 hx)).1
  obtain ⟨hj,hu⟩ := hv.off_outer x hx
  refine condition_mul hv x (cost:=0.003) (w:=v.small x)
    (((h.positive.le.trans h.ab).trans h.bc).trans h.cd) hs ?_ ?_
  · unfold Failure.all
    linarith only [hr,hk,hj,hu]
  · unfold Failure.all
    rw [hr,hk,hj]
    linarith only [mul_le_mul_of_nonneg_right h₁ hs,mul_le_mul_of_nonneg_right h₂ hi]

theorem mass_nonnegative (hv : Conditions v f) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∑ x, bill v f l m n p q x ≤
      l*0.000000065791260 + m*0.000000071364573 + n*0.000000542569740 +
      p*0.000009532849355 + q*0.000012573942022 := by
  simp only [bill, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hv.small_sq hl)
    (mul_le_mul_of_nonneg_left hv.low₂_sq hm))
    (mul_le_mul_of_nonneg_left hv.low₃_sq hn))
    (mul_le_mul_of_nonneg_left hv.rest_sq hp))
    (mul_le_mul_of_nonneg_left hv.rank₂_sq hq)

theorem mass (hv : Conditions v f) (h : Prices a b c d l m n p q) :
    ∑ x, bill v f l m n p q x ≤
      l*0.000000065791260 + m*0.000000071364573 + n*0.000000542569740 +
      p*0.000009532849355 + q*0.000012573942022 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.first
  have ha := h.positive
  have hx : 0 ≤ a*1.345 := by positivity
  have hy : 0 ≤ a*0.345 := by positivity
  exact mass_nonnegative hv (hx.trans h₁) (hx.trans h₂) (hx.trans h₃)
    (hy.trans h₄) (hy.trans h₅)

private theorem piece (S : Finset Grid) (u z w : Table) {e : ℝ} (he : 0 < e)
    (h : ∀ x ∈ S, e*(u x)^2 ≤ w x) :
    2 * ∑ x ∈ S, u x*z x ≤ ∑ x ∈ S, w x + (1/e)*∑ x ∈ S, (z x)^2 := by
  refine (Mask.square_part S u z he).trans (add_le_add_left ?_ _)
  rw [mul_sum]
  exact sum_le_sum h

theorem partition (A B C : Finset Grid) (hab : A ⊆ B) (hbc : B ⊆ C)
    (u z w : Table) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h₁ : ∀ x, a*(u x)^2 ≤ w x) (h₂ : ∀ x ∉ A, b*(u x)^2 ≤ w x)
    (h₃ : ∀ x ∉ B, c*(u x)^2 ≤ w x) (h₄ : ∀ x ∉ C, d*(u x)^2 ≤ w x) :
    2 * ∑ x, u x*z x ≤ (∑ x, w x) +
      (1/d) * (∑ x, (z x)^2) + (1/a-1/b) * (∑ x ∈ A, (z x)^2) +
      (1/b-1/c) * (∑ x ∈ B, (z x)^2) + (1/c-1/d) * (∑ x ∈ C, (z x)^2) := by
  have t₁ := piece A u z w ha (fun x _ => h₁ x)
  have t₂ := piece (B \ A) u z w hb (fun x hx => h₂ x (mem_sdiff.mp hx).2)
  have t₃ := piece (C \ B) u z w hc (fun x hx => h₃ x (mem_sdiff.mp hx).2)
  have t₄ := piece Cᶜ u z w hd (by simpa only [Finset.mem_compl] using h₄)
  have he (D : Finset Grid) (v : Table) : ∑ x ∈ Dᶜ, v x = ∑ x, v x - ∑ x ∈ D, v x :=
    eq_sub_of_add_eq (sum_compl_add_sum D v)
  simp only [sum_sdiff_eq_sub hab] at t₂
  simp only [sum_sdiff_eq_sub hbc] at t₃
  simp only [he] at t₄
  linarith only [t₁,t₂,t₃,t₄]

structure Gram (z : Table) (G X Y Z : ℝ) : Prop where
  full : ∑ x, (z x)^2 ≤ G
  top_sq : ∑ x ∈ region top, (z x)^2 ≤ X
  middle_sq : ∑ x ∈ region (area 1166), (z x)^2 ≤ Y
  outer_sq : ∑ x ∈ region (area 1000), (z x)^2 ≤ Z

theorem price {z : Table} {G X Y Z : ℝ} (hv : Conditions v f)
    (h : Prices a b c d l m n p q) (hz : Gram z G X Y Z) :
    2 * ∑ x, v.all x*f x*z x ≤
      l*0.000000065791260 + m*0.000000071364573 + n*0.000000542569740 +
      p*0.000009532849355 + q*0.000012573942022 +
      (1/d)*G + (1/a-1/b)*X + (1/b-1/c)*Y + (1/c-1/d)*Z := by
  have ha := h.positive
  have hb := ha.trans_le h.ab
  have hc := hb.trans_le h.bc
  have hd := hc.trans_le h.cd
  refine (partition _ _ _ nested.1 nested.2 (fun x => v.all x*f x) z (bill v f l m n p q)
    ha hb hc hd (first_price hv h) (fun x hx => second_price hv h hx)
    (fun x hx => third_price hv h hx) (fun x hx => fourth_price hv h hx)).trans ?_
  have g := mul_le_mul_of_nonneg_left hz.full (show 0 ≤ 1/d by positivity)
  have t₁ := mul_le_mul_of_nonneg_left hz.top_sq (sub_nonneg.mpr (one_div_le_one_div_of_le ha h.ab))
  have t₂ := mul_le_mul_of_nonneg_left hz.middle_sq (sub_nonneg.mpr (one_div_le_one_div_of_le hb h.bc))
  have t₃ := mul_le_mul_of_nonneg_left hz.outer_sq (sub_nonneg.mpr (one_div_le_one_div_of_le hc h.cd))
  exact add_le_add (add_le_add (add_le_add (add_le_add (mass hv h) g) t₁) t₂) t₃

theorem prices960 : Prices 3.15864 12.52566 119.63709 121.42628
    121.79055884 13.61539242 4.2483708 1.08973242 1.0897308 := by
  constructor <;> norm_num

theorem prices1080 : Prices 3.04112 12.05962 114.20639 115.91436
    116.26210502 13.10880694 4.0903064 1.04918694 1.0491864 := by
  constructor <;> norm_num

theorem cross960 {z : Table} (hv : Conditions v f)
    (hz : Gram z 0.00115088793 0.00005513307 0.00017929376 0.00026999846) :
    ∑ x, v.all x*f x*z x ≤ 0.000035379898 := by
  linarith only [price hv prices960 hz]

theorem cross1080 {z : Table} (hv : Conditions v f)
    (hz : Gram z 0.00106257176 0.00004735364 0.00017733012 0.00027084285) :
    ∑ x, v.all x*f x*z x ≤ 0.000033998001 := by
  linarith only [price hv prices1080 hz]

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem credit960 (F PF Z₀ Z : H) {z : Table}
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*34.419)
    (hm : 0.00115111043 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00115088793)
    (hv : Conditions v f) (hz : Gram z 0.00115088793 0.00005513307 0.00017929376 0.00026999846)
    (he : ⟪F-PF,Z⟫_ℝ = ∑ x, v.all x*f x*z x) :
    0.00108073304 < ‖PF‖^2 - ‖PF-(0.96904222:ℝ) • Z‖^2 := by
  have h := Grouped.group_cut_loss F Z₀ Z hF hZ
  have hv' := he.trans_le (cross960 hv hz)
  rw [inner_sub_left] at hv'
  rw [inner_sub_right] at h
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith only [hm,h,hv',hg]

theorem credit1080 (F PF Z₀ Z : H) {z : Table}
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*42.518)
    (hm : 0.00111640522 ≤ ⟪F,Z₀⟫_ℝ)
    (hg : ‖Z‖^2 ≤ 0.00106257176)
    (hv : Conditions v f) (hz : Gram z 0.00106257176 0.00004735364 0.00017733012 0.00027084285)
    (he : ⟪F-PF,Z⟫_ℝ = ∑ x, v.all x*f x*z x) :
    0.00110142653 < ‖PF‖^2 - ‖PF-(1.01811921:ℝ) • Z‖^2 := by
  have h := LayerPrice.extended_cut_loss F Z₀ Z hF hZ
  have hv' := he.trans_le (cross1080 hv hz)
  rw [inner_sub_left] at hv'
  rw [inner_sub_right] at h
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith only [hm,h,hv',hg]

theorem funds1080 {L M : ℝ} (hl : 0.000308573581687 < L) (hm : 0.00110142653 < M) :
    0.001410000111687 < L + M := by linarith

#print axioms conditional_square
#print axioms condition_mul
#print axioms first_price
#print axioms second_price
#print axioms third_price
#print axioms fourth_price
#print axioms mass_nonnegative
#print axioms mass
#print axioms partition
#print axioms price
#print axioms prices960
#print axioms prices1080
#print axioms cross960
#print axioms cross1080
#print axioms credit960
#print axioms credit1080
#print axioms funds1080

end
end PrimeGap37.Helmert.Columns

end

section


/-! target168_helmcert_method.md §18. Dyadic coefficients on labels 8100–8250,
periodic folding and the contraction with the previous 1080-row direction. -/
open Finset
namespace PrimeGap37.Helmert.Band
open Box (Grid Table Owner)
open Hierarchy (region top area)
noncomputable section

abbrev Row := Fin 12
abbrev Label := Fin 2951
abbrev Tuple := Owner → Label

def asTag (j : Tuple) : Tag := fun i => (j i).val + 1
def level (j : Tag) : ℕ := ∑ i, j i
def space : Finset Tag := (univ.image asTag).filter fun j => level j ≤ 14810

def coeff (b χ : Row → ℕ → ℤ) (j : Tag) : ℝ :=
  if 8100 ≤ level j ∧ level j ≤ 8250 then
    ∑ t, ((χ t (level j) : ℝ)/2^33) * ∏ i, ((b t (j i) : ℝ)/2^42)
  else 0

def combined (z : Tag → ℝ) (b χ : Row → ℕ → ℤ) (j : Tag) :=
  1.01811921*z j + coeff b χ j

theorem outside (b χ : Row → ℕ → ℤ) (j : Tag)
    (h : level j < 8100 ∨ 8250 < level j) : coeff b χ j = 0 := by
  rw [coeff, ite_eq_right (by omega)]

private theorem valid_of_tuple (t : Tuple) (hs : level (asTag t) ≤ 14810) :
    valid 2952 14810 (asTag t) := by
  refine ⟨fun i => ?_,hs⟩
  unfold asTag
  have hu := (t i).isLt
  omega

private theorem valid_of_image (S : Finset Tuple) (j : Tag)
    (h : (∃ t ∈ S, asTag t = j) ∧ level j ≤ 14810) : valid 2952 14810 j :=
  h.1.elim fun t ht => ht.2 ▸ valid_of_tuple t (ht.2.symm ▸ h.2)

private theorem set_valid (S : Finset Tuple) :
    ∀ j ∈ (S.image asTag).filter (fun j => level j ≤ 14810), valid 2952 14810 j := by
  intro j hj
  simp only [mem_filter, mem_image] at hj
  exact valid_of_image S j hj

theorem valid_tags : ∀ j ∈ space, valid 2952 14810 j := set_valid univ

theorem erase_combined (z : Tag → ℝ) (b χ : Row → ℕ → ℤ) (i : Owner) (x : Grid) :
    ∑ a : Fin 2952, synthesis space (combined z b χ) (Function.update x i a) = 0 :=
  erase_synthesis space valid_tags _ i x

theorem support_combined (z : Tag → ℝ) (b χ : Row → ℕ → ℤ) (x : Grid)
    (h : synthesis space (combined z b χ) x ≠ 0) :
    (1379373467 / 40960000000000 : ℝ) * ∑ i, (((x i).val : ℝ) + 1) ≤ 0.49999 :=
  actual_support space valid_tags _ x h

theorem folded_level {j : Tuple} {L : ℕ} (hl : 8100 ≤ L)
    (hm : level (asTag j) % 32768 = L) (hne : level (asTag j) ≠ L) :
    40868 ≤ level (asTag j) := by omega

def pure (b : Label → ℝ) (j : Tuple) := ∏ i, b (j i)
def tilted (η : ℝ) (b : Label → ℝ) (x : Label) : ℝ :=
  b x * Real.exp (η * ((x.val+1 : ℕ) : ℝ))

theorem energy (b : Label → ℝ) :
    ∑ j : Tuple, (pure b j)^2 = (∑ a : Label, (b a)^2)^37 := by
  simp only [pure, ← prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Owner) (a : Label) => (b a)^2)]
  simp [Owner]

theorem tilt_product (η : ℝ) (b : Label → ℝ) (j : Tuple) :
    pure (tilted η b) j = pure b j * Real.exp (η * (level (asTag j) : ℝ)) := by
  simp only [pure, tilted, prod_mul_distrib, ← Real.exp_sum, level, asTag, Nat.cast_sum, mul_sum]

theorem fold_energy (η : ℝ) (hη : 0 ≤ η) (b : Label → ℝ) (S : Finset Tuple)
    {L : ℕ} (hl : 8100 ≤ L)
    (h : ∀ j ∈ S, level (asTag j) % 32768 = L ∧ level (asTag j) ≠ L) :
    ∑ j ∈ S, (pure b j)^2 ≤
      (Real.exp (-η * 40868))^2 * (∑ a, (tilted η b a)^2)^37 := by
  rw [← energy, mul_sum]
  calc
    _ ≤ ∑ j ∈ S, (Real.exp (-η * 40868))^2 * (pure (tilted η b) j)^2 := by
      refine sum_le_sum fun j hj => ?_
      have hd : (40868 : ℝ) ≤ (level (asTag j) : ℝ) := by
        exact_mod_cast folded_level hl (h j hj).1 (h j hj).2
      have he : 1 ≤ Real.exp (-η * 40868 + η * (level (asTag j) : ℝ)) :=
        Real.one_le_exp_iff.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hd hη])
      have hu : (1:ℝ)^2 ≤ (Real.exp (-η * 40868 + η * (level (asTag j) : ℝ)))^2 :=
        pow_le_pow_left₀ (by norm_num) he 2
      rw [one_pow,Real.exp_add] at hu
      rw [tilt_product, mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (pure b j))]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem perturbation :
    1.000001 * 37 * ((2:ℝ)^48)⁻¹ * (1 + ((2:ℝ)^48)⁻¹)^36 < ((2:ℝ)^41)⁻¹ := by
  norm_num

def delta (z : Tag → ℝ) (b χ : Row → ℕ → ℤ) (j : Tag) : ℝ :=
  2*1.01811921*z j*coeff b χ j + (coeff b χ j)^2

theorem energy_change (z : Tag → ℝ) (b χ : Row → ℕ → ℤ) (S : Finset Tag) :
    ∑ j ∈ S, (combined z b χ j)^2 =
      1.01811921^2 * (∑ j ∈ S, (z j)^2) + ∑ j ∈ S, delta z b χ j := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold combined delta
  ring

structure Data (z : Tag → ℝ) (b χ : Row → ℕ → ℤ) : Prop where
  full : ∑ j ∈ space, (z j)^2 ≤ 0.00106257176
  inner : ∑ j ∈ space.filter top, (z j)^2 ≤ 0.00004735364
  middle : ∑ j ∈ space.filter (area 1166), (z j)^2 ≤ 0.00017733012
  outer : ∑ j ∈ space.filter (area 1000), (z j)^2 ≤ 0.00027084285
  change : ∑ j ∈ space, delta z b χ j ≤ 0.00001608439088
  off₁ : 0.00001525864131 ≤ ∑ j ∈ space \ space.filter top, delta z b χ j
  off₂ : 0.00001421518804 ≤ ∑ j ∈ space \ space.filter (area 1166), delta z b χ j
  off₃ : 0.00001323189545 ≤ ∑ j ∈ space \ space.filter (area 1000), delta z b χ j

variable {z : Tag → ℝ} {b χ : Row → ℕ → ℤ}

theorem on_region (h : Data z b χ) (p : Tag → Prop) [DecidablePred p] {r s : ℝ}
    (hf : ∑ j ∈ space.filter p, (z j)^2 ≤ r)
    (ho : s ≤ ∑ j ∈ space \ space.filter p, delta z b χ j) :
    ∑ j ∈ space.filter p, (combined z b χ j)^2 ≤
      1.01811921^2*r + 0.00001608439088 - s := by
  rw [sum_sdiff_eq_sub (filter_subset p space)] at ho
  rw [energy_change]
  linarith only [h.change,ho,hf]

theorem full_gram (h : Data z b χ) :
    ∑ x : Grid, (synthesis space (combined z b χ) x)^2 ≤ 0.001117510922 := by
  rw [synthesis_energy space valid_tags,energy_change]
  linarith only [h.full,h.change]

theorem gram (h : Data z b χ) :
    Columns.Gram (synthesis space (combined z b χ))
      0.001117510922 0.000049910958 0.000185683705 0.000283599182 := by
  refine ⟨full_gram h,?_,?_,?_⟩
  · refine (Hierarchy.top_bound space _ valid_tags).trans ?_
    exact (on_region h top h.inner h.off₁).trans (by norm_num)
  · refine (Hierarchy.area_bound 1166 space _ valid_tags).trans ?_
    exact (on_region h (area 1166) h.middle h.off₂).trans (by norm_num)
  · refine (Hierarchy.area_bound 1000 space _ valid_tags).trans ?_
    exact (on_region h (area 1000) h.outer h.off₃).trans (by norm_num)

theorem prices : Columns.Prices 3.09622 12.27813 116.27572 118.01464
    118.36868392 13.34632731 4.1644159 1.06819731 1.0681959 := by
  constructor <;> norm_num

theorem cross {v : Columns.Failure} {f : Table} (hv : Columns.Conditions v f)
    (h : Data z b χ) :
    ∑ x, v.all x*f x*synthesis space (combined z b χ) x ≤ 0.000034850148 := by
  linarith only [Columns.price hv prices (gram h)]

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem mixed (F Z₀ Z W : H) (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*42.518)
    (hm : 0.00111640522 ≤ ⟪F,Z₀⟫_ℝ) (hw : 0.0000171581713 ≤ ⟪F,W⟫_ℝ) :
    0.001153198719 ≤ ⟪F, (1.01811921:ℝ) • Z + W⟫_ℝ := by
  have h := LayerPrice.extended_cut_loss F Z₀ Z hF hZ
  rw [inner_sub_right] at h
  rw [inner_add_right,real_inner_smul_right]
  linarith only [h,hm,hw]

theorem credit (F PF Z₀ Z W Y : H) {v : Columns.Failure} {f : Table}
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*42.518)
    (hm : 0.00111640522 ≤ ⟪F,Z₀⟫_ℝ) (hw : 0.0000171581713 ≤ ⟪F,W⟫_ℝ)
    (hy : Y = (1.01811921:ℝ) • Z + W)
    (hv : Columns.Conditions v f) (h : Data z b χ)
    (hg : ‖Y‖^2 = ∑ x : Grid, (synthesis space (combined z b χ) x)^2)
    (he : ⟪F-PF,Y⟫_ℝ = ∑ x, v.all x*f x*synthesis space (combined z b χ) x) :
    0.00111918684 < ‖PF‖^2 - ‖PF-(1.00074957:ℝ) • Y‖^2 := by
  have h₁ := mixed F Z₀ Z W hF hZ hm hw
  rw [← hy] at h₁
  have h₂ := he.trans_le (cross hv h)
  have h₃ := hg.trans_le (full_gram h)
  rw [inner_sub_left] at h₂
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [h₁,h₂,h₃]

theorem funds {L U : ℝ} (hl : 0.000308573581687 < L) (hu : 0.00111918684 < U) :
    0.001427760421687 < L + U := by linarith

#print axioms outside
#print axioms valid_tags
#print axioms erase_combined
#print axioms support_combined
#print axioms folded_level
#print axioms energy
#print axioms tilt_product
#print axioms fold_energy
#print axioms perturbation
#print axioms energy_change
#print axioms on_region
#print axioms full_gram
#print axioms gram
#print axioms prices
#print axioms cross
#print axioms mixed
#print axioms credit
#print axioms funds

end
end PrimeGap37.Helmert.Band

end

section


/-! target168_helmcert_method.md §19. The original rank-two subevent
and the exact summation by the tails of the five disjoint probabilities. -/

open Finset
namespace PrimeGap37.Helmert.Rank
open Box (Grid Table Owner)
open Hierarchy (region top area)
open Columns (Failure Conditions bill)
noncomputable section

theorem trigger {x y : ℝ} (h : 8192 < x + 5*y/2) (hx : x ≤ 2952) :
    2096 < y := by linarith

theorem different {x y : ℝ} (hxy : y ≤ x) (hy : 2096 < y) : 2952 < x + y := by
  linarith

theorem at_most_three (t : Owner → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ 8192) :
    (univ.filter fun i => 2096 < t i).card ≤ 3 := by
  let S := univ.filter fun i => 2096 < t i
  have h : (S.card:ℝ)*2096 ≤ 8192 := calc
    _ = ∑ _i ∈ S, (2096:ℝ) := by simp
    _ ≤ ∑ i ∈ S, t i := sum_le_sum (fun _ hi => (mem_filter.mp hi).2.le)
    _ ≤ ∑ i, t i := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => ht i)
    _ ≤ _ := hs
  have hc : (S.card:ℝ) < 4 := by linarith
  have hv : S.card < 4 := by exact_mod_cast hc
  exact Nat.le_of_lt_succ hv

theorem one_mark (t : ℝ) (hu : t ≤ 2952) : t < 2*(82790/48:ℝ) := by linarith

theorem absence {t a prob : ℝ} (ha : 0 < a) (ht : a ≤ t)
    (hp : prob ≤ 1 - (t - 82790/48)/t) : prob ≤ (82790/48)/a := by
  have h := ha.trans_le ht
  refine hp.trans ?_
  calc
    _ = (82790/48)/t := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) ha ht

theorem larger_box {x y z u v w : ℝ} (hx : u-4 < x) (hy : v-4 < y)
    (hz : w-4 < z) (hs : x+y+z ≤ 8192) (hw : w ≤ 2952) :
    w ≤ min 2952 (8192+3*4-u-v) := le_min hw (by linarith)

theorem four_tails (a b c d : ℝ) :
    (a+b+c+d)^2 = a * ((a+b+c+d)+(b+c+d)) + b * ((b+c+d)+(c+d)) +
      c * ((c+d)+d) + d*d := by ring

theorem first_square {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : a+b+c+d ≤ 1) (hm : b+c+d ≤ 0.395) (hl : c+d ≤ 0.345) (he : d ≤ 0.079) :
    (a+b+c+d)^2 ≤ 1.395*a + 0.740*b + 0.424*c + 0.079*d := by
  rw [four_tails]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add ht hm) ha,
    mul_le_mul_of_nonneg_left (add_le_add hm hl) hb,
    mul_le_mul_of_nonneg_left (add_le_add hl he) hc,mul_le_mul_of_nonneg_left he hd]

theorem second_square {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : a+b+c ≤ 1) (hm : b+c ≤ 0.120) (hl : c ≤ 0.087) :
    (a+b+c)^2 ≤ 1.120*a + 0.207*b + 0.087*c := by
  have h := four_tails a b c 0
  linarith only [h,mul_le_mul_of_nonneg_left (add_le_add ht hm) ha,
    mul_le_mul_of_nonneg_left (add_le_add hm hl) hb,mul_le_mul_of_nonneg_left hl hc]

structure Marks (v : Failure) : Prop where
  rank : ∀ x, v.rank₂ x ≤ 0.079
  above48000 : ∀ x, v.low₃ x + v.rest x + v.rank₂ x ≤ 0.395
  above40000 : ∀ x ∉ region top, v.low₂ x + (v.low₃ x + v.rest x) ≤ 0.120

def cost (v : Failure) (f : Table) : Table :=
  bill v f 119.2818595 5.2284042 2.7734904 1.58913591 0.29608884

variable {v : Failure} {f : Table}

theorem first (h : Conditions v f) (h' : Marks v) (x : Grid) :
    3.74796*(v.all x*f x)^2 ≤ cost v f x := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h.nonneg x
  have hu := first_square (add_nonneg ha hb) hc hd he (h.unit x) (h'.above48000 x)
    (h.high x) (h'.rank x)
  rw [mul_pow,← mul_assoc]
  unfold cost bill
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold Failure.all
  linarith only [hu,ha,hb,hc,hd,he]

theorem second (h : Conditions v f) (h' : Marks v) {x : Grid} (hx : x ∉ region top) :
    18.26593*(v.all x*f x)^2 ≤ cost v f x := by
  obtain ⟨ha,hb,hc,hd,_⟩ := h.nonneg x
  obtain ⟨hr,hh⟩ := h.off_top x hx
  have ht := h.unit x
  unfold Failure.all at ht
  have hu := second_square ha hb (add_nonneg hc hd) (by linarith only [hr,ht])
    (h'.above40000 x hx) hh
  rw [mul_pow,← mul_assoc]
  unfold cost bill
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold Failure.all
  rw [hr]
  linarith only [hu,ha,hb,hc,hd]

private theorem exclude {S T : Finset Grid} {x : Grid} (h : S ⊆ T) (hx : x ∉ T) :
    x ∉ S := fun hy => hx (h hy)

theorem third (h : Conditions v f) {x : Grid} (hx : x ∉ region (area 1166)) :
    117.17275*(v.all x*f x)^2 ≤ cost v f x := by
  obtain ⟨ha,hb,hc,_,_⟩ := h.nonneg x
  obtain ⟨hr,hh⟩ := h.off_middle x hx
  have he := (h.off_top x (exclude Hierarchy.nested.1 hx)).1
  unfold cost
  refine Columns.condition_mul h x (cost:=0.018) (w:=v.small x) (by norm_num) ha ?_ ?_
  · unfold Failure.all
    linarith only [he,hr,hh]
  · unfold Failure.all
    rw [hr,he]
    linarith only [ha,hb,hc]

theorem fourth (h : Conditions v f) {x : Grid} (hx : x ∉ region (area 1000)) :
    118.92508*(v.all x*f x)^2 ≤ cost v f x := by
  obtain ⟨ha,hb,_,_,_⟩ := h.nonneg x
  obtain ⟨hc,hh⟩ := h.off_outer x hx
  have hy := exclude Hierarchy.nested.2 hx
  have hd := (h.off_middle x hy).1
  have he := (h.off_top x (exclude Hierarchy.nested.1 hy)).1
  unfold cost
  refine Columns.condition_mul h x (cost:=0.003) (w:=v.small x) (by norm_num) ha ?_ ?_
  · unfold Failure.all
    linarith only [hc,he,hd,hh]
  · unfold Failure.all
    rw [hc,hd,he]
    linarith only [ha,hb]

theorem cost_sum (h : Conditions v f) :
    ∑ x, cost v f x ≤ 0.000028597635773 := by
  refine (Columns.mass_nonnegative h (l:=119.2818595) (m:=5.2284042) (n:=2.7734904)
    (p:=1.58913591) (q:=0.29608884)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num

theorem cross (h : Conditions v f) (h' : Marks v) {y : Table}
    (hy : Columns.Gram y 0.001117510922 0.000049910958 0.000185683705 0.000283599182) :
    ∑ x, v.all x*f x*y x ≤ 0.000028597656 := by
  have ht := Columns.partition _ _ _ Hierarchy.nested.1 Hierarchy.nested.2
    (fun x => v.all x*f x) y (cost v f)
    (show (0:ℝ) < 3.74796 by norm_num) (show (0:ℝ) < 18.26593 by norm_num)
    (show (0:ℝ) < 117.17275 by norm_num) (show (0:ℝ) < 118.92508 by norm_num)
    (first h h') (fun _ hx => second h h' hx) (fun _ hx => third h hx) (fun _ hx => fourth h hx)
  linarith only [ht,cost_sum h,hy.full,hy.top_sq,hy.middle_sq,hy.outer_sq]

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {z : Tag → ℝ} {b χ : Band.Row → ℕ → ℤ}

theorem credit (F PF Z₀ Z W Y : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118)
    (hZ : ‖Z₀-Z‖ ≤ 0.0000000137*42.518)
    (hm : 0.00111640522 ≤ ⟪F,Z₀⟫_ℝ) (hw : 0.0000171581713 ≤ ⟪F,W⟫_ℝ)
    (hy : Y = (1.01811921:ℝ) • Z + W)
    (hv : Conditions v f) (h' : Marks v) (h : Band.Data z b χ)
    (hg : ‖Y‖^2 = ∑ x : Grid, (synthesis Band.space (Band.combined z b χ) x)^2)
    (he : ⟪F-PF,Y⟫_ℝ = ∑ x, v.all x*f x*synthesis Band.space (Band.combined z b χ) x) :
    0.00113173618 < ‖PF‖^2 - ‖PF-(1.00634458:ℝ) • Y‖^2 := by
  have h₁ := Band.mixed F Z₀ Z W hF hZ hm hw
  rw [← hy] at h₁
  have h₂ := he.trans_le (cross hv h' (Band.gram h))
  have h₃ := hg.trans_le (Band.full_gram h)
  rw [inner_sub_left] at h₂
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [h₁,h₂,h₃]

theorem funds {L U : ℝ} (hl : 0.000308573581687 < L) (hu : 0.00113173618 < U) :
    0.001440309761687 < L + U := by linarith

#print axioms trigger
#print axioms different
#print axioms at_most_three
#print axioms one_mark
#print axioms absence
#print axioms larger_box
#print axioms four_tails
#print axioms first_square
#print axioms second_square
#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms cost_sum
#print axioms cross
#print axioms credit
#print axioms funds

end
end PrimeGap37.Helmert.Rank

end

section


/-! target168_helmcert_method.md §20.1, §20.4–5. A single large label.
The coefficient enclosures and the original 98-row deletion integral are external. -/
open Finset
open scoped InnerProductSpace
namespace PrimeGap37.Helmert.Extra
open Box (Grid Owner)
noncomputable section

abbrev Wide := Point 5904
abbrev Label := Fin 5903
abbrev Tuple := Owner → Label
def asTag (j : Tuple) : Tag := fun i => (j i).val + 1
def single (j : Tag) : Prop :=
  ∃ a, 2952 ≤ j a ∧ ∀ k, k ≠ a → j k < 2952
def rectangle (p q : ℕ) (j : Tag) : Prop :=
  ∃ a, 2952 ≤ j a ∧ j a < q ∧ ∀ k, k ≠ a → j k < p
def base : Finset Tag := by
  classical
  exact (univ.image asTag).filter single
def kept : Finset Tag := base.filter fun j => Band.level j ≤ 14810
def embed (x : Grid) : Wide := fun i => ⟨(x i).val, lt_trans (x i).isLt (by decide)⟩

theorem high_on_low {j : ℕ} (hj : 2952 ≤ j) (a : Fin 2952) :
    D j (a.castLE (show 2952 ≤ 5904 by decide)) = 1 / Real.sqrt ((j : ℝ)*(j+1)) := by
  have h := lt_of_lt_of_le a.isLt hj
  simp [D,raw,h]

theorem low_on_high {j : ℕ} (hj : j < 2952) {a : Fin 5904} (ha : 2952 ≤ a.val) :
    D j a = 0 := by
  have h := lt_of_lt_of_le hj ha
  simp [D,raw,h.not_gt,h.ne']

theorem embed_value (A : Finset Tag) (c : Tag → ℝ) (x : Grid) :
    synthesis A c (embed x) = synthesis A c x := by
  rfl

private theorem old_zero {j : Tag} (hj : valid 2952 14810 j) {x : Wide} {i : Owner}
    (hi : 2952 ≤ (x i).val) : tensor j x = 0 :=
  prod_eq_zero (mem_univ i) (low_on_high (hj.1 i).2 hi)

private theorem off_set (A : Finset Tag) (ha : ∀ j ∈ A, valid 2952 14810 j)
    (c : Tag → ℝ) {x : Wide} {i : Owner} (hi : 2952 ≤ (x i).val) :
    synthesis A c x = 0 :=
  sum_eq_zero fun j hj => by rw [old_zero (ha j hj) hi,mul_zero]

theorem off_old_box (c : Tag → ℝ) {x : Wide} {i : Owner} (hi : 2952 ≤ (x i).val) :
    synthesis Band.space c x = 0 := off_set Band.space Band.valid_tags c hi

private theorem widen {j : Tag} (h : valid 2952 14810 j) : valid 5904 14810 j :=
  ⟨fun i => ⟨(h.1 i).1,lt_trans (h.1 i).2 (by decide)⟩,h.2⟩

private theorem widen_set (A : Finset Tag) (ha : ∀ j ∈ A, valid 2952 14810 j) :
    ∀ j ∈ A, valid 5904 14810 j := fun j hj => widen (ha j hj)

theorem old_valid : ∀ j ∈ Band.space, valid 5904 14810 j :=
  widen_set Band.space Band.valid_tags

theorem old_energy (c : Tag → ℝ) :
    ∑ x : Wide, (synthesis Band.space c x)^2 = ∑ x : Grid, (synthesis Band.space c x)^2 := by
  rw [synthesis_energy Band.space old_valid,synthesis_energy Band.space Band.valid_tags]

theorem old_erase (c : Tag → ℝ) (i : Owner) (x : Wide) :
    ∑ a : Fin 5904, synthesis Band.space c (Function.update x i a) = 0 :=
  erase_synthesis Band.space old_valid c i x

private theorem tuple_valid (t : Tuple) (hs : Band.level (asTag t) ≤ 14810) :
    valid 5904 14810 (asTag t) := by
  refine ⟨fun i => ?_,hs⟩
  unfold asTag
  have hu := (t i).isLt
  omega

private theorem image_valid (S : Finset Tuple) (j : Tag)
    (h : (∃ t ∈ S, asTag t = j) ∧ Band.level j ≤ 14810) : valid 5904 14810 j :=
  h.1.elim fun t ht => ht.2 ▸ tuple_valid t (ht.2.symm ▸ h.2)

private theorem valid_set (S : Finset Tuple) (P : Tag → Prop) [DecidablePred P] :
    ∀ j ∈ ((S.image asTag).filter P).filter (fun j => Band.level j ≤ 14810),
      valid 5904 14810 j := by
  intro j hj
  simp only [mem_filter,mem_image] at hj
  exact image_valid S j ⟨hj.1.1,hj.2⟩

private theorem get_single (A : Finset Tag) (P : Tag → Prop) [DecidablePred P] :
    ∀ j ∈ (A.filter P).filter (fun j => Band.level j ≤ 14810), P j :=
  fun _ hj => (mem_filter.mp (mem_filter.mp hj).1).2

theorem kept_valid : ∀ j ∈ kept, valid 5904 14810 j := by
  classical
  exact valid_set univ single

theorem kept_single : ∀ j ∈ kept, single j := by
  classical
  exact get_single (univ.image asTag) single

theorem erase (c : Tag → ℝ) (i : Owner) (x : Wide) :
    ∑ a : Fin 5904, synthesis kept c (Function.update x i a) = 0 :=
  erase_synthesis kept kept_valid c i x

private theorem support_wide (A : Finset Tag) (ha : ∀ j ∈ A, valid 5904 14810 j)
    (c : Tag → ℝ) (x : Wide) (hx : synthesis A c x ≠ 0) :
    (1379373467 / 40960000000000 : ℝ) * ∑ i, (((x i).val : ℝ) + 1) ≤ 0.49999 := by
  have hu : (∑ i, ((x i).val + 1)) ≤ 14847 := by
    by_contra! hn
    apply hx
    refine sum_eq_zero fun j hj => ?_
    have hz : tensor j x = 0 := by
      by_contra h
      exact hn.not_ge (physical_support (ha j hj) h)
    rw [hz, mul_zero]
  have cast : ∑ i, (((x i).val : ℝ)+1) ≤ 14847 := by exact_mod_cast hu
  linarith

theorem support (c : Tag → ℝ) (x : Wide) (hx : synthesis kept c x ≠ 0) :
    (1379373467 / 40960000000000 : ℝ) * ∑ i, (((x i).val : ℝ) + 1) ≤ 0.49999 :=
  support_wide kept kept_valid c x hx

private theorem separate {j k : Tag} (hj : valid 2952 14810 j) (hk : single k) : j ≠ k := by
  obtain ⟨a,ha,_⟩ := hk
  intro e
  rw [← e] at ha
  exact (hj.1 a).2.not_ge ha

private theorem orthogonal (A B : Finset Tag) (ha : ∀ j ∈ A, valid 2952 14810 j)
    (hb : ∀ j ∈ B, valid 5904 14810 j) (hs : ∀ j ∈ B, single j)
    (c d : Tag → ℝ) :
    ∑ x : Wide, synthesis A c x * synthesis B d x = 0 := by
  simp only [synthesis, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  simp_rw [show ∀ x : Wide, c j * tensor j x * (d k * tensor k x) =
      c j * d k * (tensor j x * tensor k x) by intro x; ring]
  rw [← mul_sum,tensor_pair (widen (ha j hj)) (hb k hk)]
  simp [separate (ha j hj) (hs k hk)]

theorem pair (z : Tag → ℝ) (b χ : Band.Row → ℕ → ℤ) (c : Tag → ℝ) :
    ∑ x : Wide, synthesis Band.space (Band.combined z b χ) x * synthesis kept c x = 0 :=
  orthogonal Band.space kept Band.valid_tags kept_valid kept_single _ c

def E : ℝ := 0.534 * 20 * 0.0000000137

private theorem on_filter (A B : Finset Tag) (hs : B ⊆ A)
    (P : Tag → Prop) [DecidablePred P] (c : Tag → ℝ)
    (he : ∑ j ∈ A \ B, c j ^ 2 ≤ E^2) :
    (∑ j ∈ A.filter P, c j ^ 2) - E^2 ≤ ∑ j ∈ B.filter P, c j ^ 2 := by
  have hsub : A.filter P \ B.filter P ⊆ A \ B := by
    intro j hj
    simp only [mem_sdiff,mem_filter] at hj ⊢
    exact ⟨hj.1.1,fun h => hj.2 ⟨h,hj.1.2⟩⟩
  have h : ∑ j ∈ A.filter P \ B.filter P, c j ^ 2 ≤ E^2 :=
    (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => sq_nonneg (c j)).trans he
  rw [sum_sdiff_eq_sub (filter_subset_filter P hs)] at h
  linarith

theorem box (p q : ℕ) (c : Tag → ℝ) (he : ∑ j ∈ base \ kept, c j ^ 2 ≤ E^2) :
    letI : DecidablePred (rectangle p q) := Classical.decPred _
    (∑ j ∈ base.filter (rectangle p q), c j ^ 2) - E^2 ≤
      ∑ j ∈ kept.filter (rectangle p q), c j ^ 2 := by
  classical
  exact on_filter base kept (filter_subset _ _) (rectangle p q) c he

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem tail (F X₀ X : H) (hF : ‖F‖^2 ≤ 1.000001490586118) (ht : ‖X₀-X‖ ≤ E) :
    ⟪F,X₀-X⟫_ℝ ≤ 0.000000146317 := by
  have h : ‖F‖ ≤ 1.000001 := by nlinarith
  exact ((le_abs_self _).trans (abs_real_inner_le_norm F (X₀-X))).trans
    ((mul_le_mul h ht (norm_nonneg _) (by norm_num)).trans (by norm_num [E]))

theorem cross (F PF X : H) (hd : ‖F-PF‖^2 ≤ 0.000027259501) (hg : ‖X‖^2 ≤ 0.00039368183) :
    ⟪F-PF,X⟫_ℝ ≤ 0.000103593293 := by
  have h := (full_to_effective F PF X hd).trans
    (mul_le_mul_of_nonneg_left hg (by norm_num))
  nlinarith

theorem increment (F PF Y X₀ X : H) {d r : ℝ}
    (hF : ‖F‖^2 ≤ 1.000001490586118) (ht : ‖X₀-X‖ ≤ E)
    (hm : 0.00039372372 ≤ ⟪F,X₀⟫_ℝ) (hg : ‖X‖^2 ≤ 0.00039368183)
    (hy : ⟪Y,X⟫_ℝ = 0) (hc : ⟪F-PF,X⟫_ℝ ≤ d) (hr : 0 ≤ r) :
    2*r*(0.00039372372 - 0.000000146317 - d) - r^2*0.00039368183 ≤
      ‖PF-(1.00634458:ℝ) • Y‖^2 - ‖PF-(1.00634458:ℝ) • Y-r • X‖^2 := by
  have he := tail F X₀ X hF ht
  rw [inner_sub_right] at he
  rw [inner_sub_left] at hc
  have lower : 0.00039372372 - 0.000000146317 - d ≤ ⟪PF,X⟫_ℝ := by linarith
  rw [norm_sub_sq_real (PF-(1.00634458:ℝ) • Y) (r • X),
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_sub_left,
    real_inner_smul_left,hy]
  linarith only [mul_le_mul_of_nonneg_left lower (show 0 ≤ 2*r by positivity),
    mul_le_mul_of_nonneg_left hg (sq_nonneg r)]

theorem credit (F PF Y X₀ X : H)
    (hF : ‖F‖^2 ≤ 1.000001490586118) (ht : ‖X₀-X‖ ≤ E)
    (hm : 0.00039372372 ≤ ⟪F,X₀⟫_ℝ) (hg : ‖X‖^2 ≤ 0.00039368183)
    (hd : ‖F-PF‖^2 ≤ 0.000027259501) (hy : ⟪Y,X⟫_ℝ = 0)
    (hp : 0.00113173618 < ‖PF‖^2 - ‖PF-(1.00634458:ℝ) • Y‖^2) :
    0.00134533705 < ‖PF‖^2 - ‖PF-(1.00634458:ℝ) • Y-(0.73659511:ℝ) • X‖^2 := by
  have hc := increment F PF Y X₀ X hF ht hm hg hy (cross F PF X hd hg)
    (show (0:ℝ) ≤ 0.73659511 by norm_num)
  linarith only [hc,hp]

theorem funds {L U : ℝ} (hl : 0.000308573581687 < L) (hu : 0.00134533705 < U) :
    0.001653910631687 < L + U := by linarith

#print axioms high_on_low
#print axioms low_on_high
#print axioms embed_value
#print axioms off_old_box
#print axioms old_valid
#print axioms old_energy
#print axioms old_erase
#print axioms kept_valid
#print axioms kept_single
#print axioms erase
#print axioms support
#print axioms pair
#print axioms box
#print axioms tail
#print axioms cross
#print axioms increment
#print axioms credit
#print axioms funds
end
end PrimeGap37.Helmert.Extra

end

section


/-! target168_helmcert_method.md §20.1 and §20.3. Ordered complex Gram
contractions with one marked label, including the conjugated second row. -/
open Finset
open scoped ComplexConjugate
namespace PrimeGap37.Helmert.Extra
open Box (Owner)
noncomputable section

abbrev Carrier := Label → ℂ
def low (x : Carrier) : Carrier := fun l => if l.val + 1 < 2952 then x l else 0
def high (y : Carrier) : Carrier := fun l => if l.val + 1 < 2952 then 0 else y l
def coord (x y : Carrier) (a i : Owner) : Carrier := if i = a then high y else low x
def line (x y : Carrier) (a : Owner) (j : Tuple) : ℂ := ∏ i, coord x y a i (j i)
def measure (u : Carrier) (j : Tuple) : ℂ := ∏ i, u (j i)
def dot (u x y : Carrier) : ℂ := ∑ l, u l * x l * y l
def scale : ℂ := (1 / Real.sqrt 37 : ℝ)
def row (x y : Carrier) (j : Tuple) : ℂ := scale * ∑ a, line x y a j

theorem disjoint (x y : Carrier) (l : Label) : high y l * low x l = 0 := by
  simp only [high,low]
  split <;> simp

theorem when_high {x y : Carrier} {a : Owner} {j : Tuple} (h : line x y a j ≠ 0) :
    single (asTag j) := by
  have live (i : Owner) : coord x y a i (j i) ≠ 0 :=
    fun hz => h (prod_eq_zero (mem_univ i) hz)
  refine ⟨a,?_,fun k hk => ?_⟩
  · by_contra! hn
    have he : (j a).val + 1 < 2952 := hn
    exact live a (by simp [coord,high,he])
  · by_contra! hn
    have he : ¬ (j k).val + 1 < 2952 := Nat.not_lt.mpr hn
    exact live k (by simp [coord,hk,low,he])

theorem outside_single {x y : Carrier} {j : Tuple} (h : ¬ single (asTag j)) :
    row x y j = 0 := by
  have hz (a : Owner) : line x y a j = 0 := by
    by_contra hn
    exact h (when_high hn)
  simp [row,hz]

theorem product_formula (u x y X Y : Carrier) (a b : Owner) :
    ∑ j : Tuple, measure u j * line x y a j * line X Y b j =
      ∏ i, dot u (coord x y a i) (coord X Y b i) := by
  simp only [measure,line,← prod_mul_distrib,dot]
  exact (Fintype.prod_sum (fun i l => u l * coord x y a i l * coord X Y b i l)).symm

theorem distinct (u x y X Y : Carrier) {a b : Owner} (h : a ≠ b) :
    ∑ j : Tuple, measure u j * line x y a j * line X Y b j = 0 := by
  rw [product_formula]
  refine prod_eq_zero (mem_univ a) ?_
  simp only [dot,coord,ite_true,ite_false,h]
  exact sum_eq_zero fun l _ => by rw [mul_assoc,disjoint,mul_zero]

theorem marked_product (u x y X Y : Carrier) (a : Owner) :
    ∑ j : Tuple, measure u j * line x y a j * line X Y a j =
      dot u (low x) (low X)^36 * dot u (high y) (high Y) := by
  rw [product_formula,← prod_erase_mul _ _ (mem_univ a)]
  have ht :
      ∏ i ∈ univ.erase a, dot u (coord x y a i) (coord X Y a i) =
      ∏ _i ∈ univ.erase a, dot u (low x) (low X) := by
    refine prod_congr rfl fun i hi => ?_
    simp [coord,(mem_erase.mp hi).1]
  rw [ht,prod_const,card_erase_of_mem (mem_univ a)]
  simp [Owner,coord]

theorem marked_pair (u x y X Y : Carrier) (a b : Owner) :
    ∑ j : Tuple, measure u j * line x y a j * line X Y b j =
      if a = b then dot u (low x) (low X)^36 * dot u (high y) (high Y) else 0 := by
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl,marked_product]
  · rw [ite_eq_right h,distinct _ _ _ _ _ h]

theorem scale_sq : scale ^ 2 * 37 = 1 := by
  have h : (1 / Real.sqrt 37 : ℝ)^2 * 37 = 1 := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  unfold scale
  exact_mod_cast h

private theorem ordered (u x y X Y : Carrier) (j : Tuple) :
    measure u j * row x y j * row X Y j =
      scale^2 * ∑ a, ∑ b, measure u j * line x y a j * line X Y b j := by
  simp only [row,← mul_sum,← sum_mul]
  ring

theorem gram (u x y X Y : Carrier) :
    ∑ j : Tuple, measure u j * row x y j * row X Y j =
      dot u (low x) (low X)^36 * dot u (high y) (high Y) := by
  simp_rw [ordered]
  rw [← mul_sum,sum_comm]
  have h (a : Owner) : (∑ j : Tuple, ∑ b, measure u j * line x y a j * line X Y b j) =
      dot u (low x) (low X)^36 * dot u (high y) (high Y) := by
    rw [sum_comm]
    simp_rw [marked_pair]
    simp
  simp_rw [h]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat]
  rw [← mul_assoc,scale_sq,one_mul]

def starRow (x : Carrier) : Carrier := fun i => conj (x i)

theorem star_low (x : Carrier) : low (starRow x) = starRow (low x) := by
  ext l : 1
  simp [low,starRow,apply_ite (conj : ℂ → ℂ)]

theorem star_high (x : Carrier) : high (starRow x) = starRow (high x) := by
  ext l : 1
  simp [high,starRow,apply_ite (conj : ℂ → ℂ)]

theorem star_line (x y : Carrier) (a : Owner) (j : Tuple) :
    line (starRow x) (starRow y) a j = conj (line x y a j) := by
  rw [line,line,map_prod]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i = a <;> simp [coord,h,star_low,star_high,starRow]

theorem star_row (x y : Carrier) (j : Tuple) :
    row (starRow x) (starRow y) j = conj (row x y j) := by
  simp only [row,star_line,map_mul,map_sum]
  simp [scale]

theorem gram_conj (u x y X Y : Carrier) :
    ∑ j : Tuple, measure u j * row x y j * conj (row X Y j) =
      dot u (low x) (starRow (low X))^36 * dot u (high y) (starRow (high Y)) := by
  simp_rw [← star_row]
  rw [gram,star_low,star_high]

theorem real_part (a b : ℂ) : a.re * b.re = ((a*b).re + (a*conj b).re)/2 := by
  simp [Complex.mul_re]

private theorem self_dot (x : Carrier) :
    dot (fun _ => 1) x (starRow x) = ((∑ l, ‖x l‖^2 : ℝ) : ℂ) := by
  simp only [dot,starRow,Complex.ofReal_sum,one_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem energy (x y : Carrier) :
    ∑ j : Tuple, ‖row x y j‖^2 =
      (∑ l, ‖low x l‖^2)^36 * ∑ l, ‖high y l‖^2 := by
  have h := gram_conj (fun _ => 1) x y x y
  rw [self_dot,self_dot] at h
  simp only [measure,prod_const_one,one_mul,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

#print axioms disjoint
#print axioms when_high
#print axioms outside_single
#print axioms product_formula
#print axioms distinct
#print axioms marked_product
#print axioms marked_pair
#print axioms scale_sq
#print axioms gram
#print axioms star_low
#print axioms star_high
#print axioms star_line
#print axioms star_row
#print axioms gram_conj
#print axioms real_part
#print axioms energy
end
end PrimeGap37.Helmert.Extra

end

section



/-! target168_helmcert_method.md §§21–22. The selected tail has support
only on owners whose labels reach p. This enforces an extra label test
on the nine original low witnesses. -/
open Finset
open scoped InnerProductSpace
namespace PrimeGap37.Helmert.Cuts
open Box (Owner)
open PrimeGap37.HelmHighLoss (hit Cells packet packet_loss)
noncomputable section

def capacity (p : ℕ) (j : Tag) (i : Owner) : ℝ :=
  if p ≤ j i then (j i : ℝ) + 1 else 0
def excluded (p b : ℕ) (j : Tag) : Prop :=
  2 * ∑ i, capacity p j i + 3 * ((b:ℝ)/48) ≤ 16384

theorem upper {p : ℕ} {t v : Owner → ℝ} {q : ℝ}
    {x : Point 5904} {j : Tag} (hc : Cells x t) (he : hit t v q 3)
    (hl : (p : ℝ) < q) (hx : tensor j x ≠ 0) (i : Owner) :
    v i ≤ capacity p j i := by
  have hs : (x i).val ≤ j i := by
    by_contra! h
    apply hx
    exact prod_eq_zero (mem_univ i) (by simp [D,raw,h.ne',h.not_gt])
  have ht := (he.1 i).2.1.trans (hc i).2
  have bound : v i ≤ (j i:ℝ) + 1 := ht.trans (add_le_add_left (by exact_mod_cast hs) 1)
  unfold capacity
  split
  · exact bound
  · rename_i hn
    have hsmall : (j i:ℝ) + 1 ≤ p := by exact_mod_cast Nat.lt_of_not_ge hn
    by_contra! h
    exact hl.not_ge (((he.1 i).2.2 h.ne').trans (bound.trans hsmall))

theorem tensor_off {p b : ℕ} {t v : Owner → ℝ} {q : ℝ}
    {x : Point 5904} {j : Tag} (hc : Cells x t) (he : hit t v q 3)
    (hl : (p : ℝ) < q) (hu : q ≤ (b:ℝ)/48) (hb : excluded p b j) :
    tensor j x = 0 := by
  by_contra hx
  have hs : ∑ i, v i ≤ ∑ i, capacity p j i := sum_le_sum fun i _ => upper hc he hl hx i
  unfold excluded at hb
  linarith only [he.2.2,hu,hs,hb]

theorem packet_off {p b : ℕ} {t v : Owner → ℝ} {q : ℝ}
    {x : Point 5904} {S : Finset Tag} (hc : Cells x t) (he : hit t v q 3)
    (hl : (p : ℝ) < q) (hu : q ≤ (b:ℝ)/48)
    (hb : ∀ j ∈ S, excluded p b j) (c : Tag → ℝ) : packet S c x = 0 :=
  sum_eq_zero fun j hj => by rw [tensor_off hc he hl hu (hb j hj),mul_zero]

private theorem caps {j : Tag} {k : Owner} {p r : ℕ} (hk : j k < r) :
    capacity p j k ≤ (r:ℝ) := by
  unfold capacity
  split
  · exact_mod_cast hk
  · positivity

private theorem off {j : Tag} {k : Owner} {p : ℕ} (hk : j k < p) :
    capacity p j k = 0 := by simp [capacity,hk.not_ge]

private theorem fence {p b : ℕ} {j : Tag} (A : Finset Owner)
    (hc : ∀ k, k ∉ A → j k < p)
    (hs : 2 * ∑ i ∈ A, capacity p j i + 3 * ((b:ℝ)/48) ≤ 16384) :
    excluded p b j := by
  have he : ∑ i ∈ A, capacity p j i = ∑ i, capacity p j i :=
    sum_subset (subset_univ A) fun i _ hi => off (hc i hi)
  rwa [he] at hs

theorem no_low {p b r : ℕ} {j : Tag} {a : Owner}
    (hc : ∀ k, k ≠ a → j k < p) (ha : j a < r)
    (hs : 96*r + 3*b ≤ 16384*48) : excluded p b j := by
  have hs' : (96:ℝ)*r + 3*b ≤ 16384*48 := by exact_mod_cast hs
  refine fence {a} (by simpa using hc) ?_
  rw [sum_singleton]
  linarith only [hs',caps (p:=p) ha]

theorem one_low {p b r u : ℕ} {j : Tag} {a k : Owner}
    (hk : a ≠ k) (hc : ∀ i, i ≠ a → i ≠ k → j i < p)
    (ha : j a < r) (hu : j k < u)
    (hs : 96*(r+u) + 3*b ≤ 16384*48) : excluded p b j := by
  have hs' : (96:ℝ)*(r+u) + 3*b ≤ 16384*48 := by exact_mod_cast hs
  refine fence {a,k} ?_ ?_
  · intro i hi
    exact hc i (fun h => hi (by simp [h])) (fun h => hi (by simp [h]))
  rw [sum_insert (by simpa using hk),sum_singleton]
  linarith only [hs',caps (p:=p) ha,caps (p:=p) hu]

theorem two_low {p b r u v : ℕ} {j : Tag} {a k l : Owner}
    (hak : a ≠ k) (hal : a ≠ l) (hkl : k ≠ l)
    (hc : ∀ i, i ≠ a → i ≠ k → i ≠ l → j i < p)
    (ha : j a < r) (hu : j k < u) (hv : j l < v)
    (hs : 96*(r+u+v) + 3*b ≤ 16384*48) : excluded p b j := by
  have hs' : (96:ℝ)*(r+u+v) + 3*b ≤ 16384*48 := by exact_mod_cast hs
  refine fence {a,k,l} ?_ ?_
  · intro i hi
    exact hc i (fun h => hi (by simp [h])) (fun h => hi (by simp [h]))
      (fun h => hi (by simp [h]))
  rw [sum_insert (by simp [hak,hal]),sum_insert (by simpa using hkl),sum_singleton]
  linarith only [hs',caps (p:=p) ha,caps (p:=p) hu,caps (p:=p) hv]

theorem positions (a : Owner) :
    (univ.erase a).card = 36 ∧ Nat.choose (univ.erase a).card 2 = 630 := by
  rw [card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]
  decide

theorem second_count (x y : ℂ) : (630:ℂ)*(x*y + y*x) = 1260*(x*y) := by ring

theorem tail21 :
    (0.940 * 40 * 0.00000001 : ℝ) = 0.000000376 ∧
    (1.000001 * 0.000000376 : ℝ) < 0.000000376001 := by norm_num

theorem cost {A B : Finset Tag} {c : Tag → ℝ} {z F2 : Point 5904 → ℝ}
    {prob d G b : ℝ}
    (hA : ∀ j ∈ A, valid 5904 14810 j) (ha : B ⊆ A)
    (hp : 0 ≤ prob) (hz : ∀ x, z x ^ 2 ≤ prob * F2 x)
    (hd : (∑ x, F2 x) ≤ d) (hoff : ∀ x, z x * packet B c x = 0)
    (hg : (∑ j ∈ A, c j ^ 2) ≤ G) (hb : b ≤ ∑ j ∈ B, c j ^ 2) :
    (∑ x, z x * packet A c x)^2 ≤ prob*d*(G-b) := by
  have e₁ : (∑ x, z x ^ 2) ≤ prob*d := by
    calc
      _ ≤ ∑ x, prob * F2 x := sum_le_sum fun x _ => hz x
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hd hp
  have e₂ : (∑ x, (packet A c x - packet B c x)^2) ≤ G-b := by
    rw [packet_loss c hA ha]
    exact sub_le_sub hg hb
  have he (x : Point 5904) :
      z x * (packet A c x - packet B c x) = z x * packet A c x := by
    rw [mul_sub, hoff, sub_zero]
  have h := sum_mul_sq_le_sq_mul_sq univ z (fun x => packet A c x - packet B c x)
  simp only [he] at h
  exact h.trans (mul_le_mul e₁ e₂ (sum_nonneg fun x _ => sq_nonneg _)
     ((sum_nonneg fun x _ => sq_nonneg _).trans e₁))

#print axioms upper
#print axioms tensor_off
#print axioms packet_off
#print axioms no_low
#print axioms one_low
#print axioms two_low
#print axioms positions
#print axioms second_count
#print axioms tail21
#print axioms cost
end
end PrimeGap37.Helmert.Cuts

end

section


/-! target168_helmcert_method.md §20.2. Exactly one distinguished axis,
after the weights from the angular partitions have already been included. -/
open Finset
namespace PrimeGap37.Helmert.Extra
open Box (Owner)
noncomputable section

def marked (x y : Owner → ℂ) (A : Finset Owner) : ℂ :=
  ∑ a ∈ A, y a * ∏ k ∈ A.erase a, x k

theorem partition (x y : Owner → ℂ) {A B : Finset Owner} (h : Disjoint A B) :
    marked x y (A ∪ B) =
      marked x y A * (∏ k ∈ B, x k) + (∏ k ∈ A, x k) * marked x y B := by
  unfold marked
  rw [sum_union h,sum_mul,mul_sum]
  congr 1
  · refine sum_congr rfl fun a ha => ?_
    have hb := disjoint_left.mp h ha
    have he : (A ∪ B).erase a = A.erase a ∪ B := by
      ext k
      by_cases hk : k = a <;> simp [hk,hb]
    rw [he,prod_union (h.mono_left (erase_subset _ _)),mul_assoc]
  · refine sum_congr rfl fun a ha => ?_
    have hb := disjoint_right.mp h ha
    have he : (A ∪ B).erase a = A ∪ B.erase a := by
      ext k
      by_cases hk : k = a <;> simp [hk,hb]
    rw [he,prod_union (h.mono_right (erase_subset _ _))]
    ring

theorem duplicate (x y : Owner → ℂ) {A : Finset Owner} {u v : ℂ}
    (hu : ∀ i ∈ A, x i = u) (hv : ∀ i ∈ A, y i = v) :
    marked x y A = A.card * v * u^(A.card-1) := by
  have q (a : Owner) (ha : a ∈ A) :
      y a * ∏ k ∈ A.erase a, x k = v * u^(A.card-1) := by
    have h : ∏ k ∈ A.erase a, x k = ∏ _k ∈ A.erase a, u :=
      prod_congr rfl fun k hk => hu k (mem_erase.mp hk).2
    rw [hv a ha,h,prod_const,card_erase_of_mem ha]
  unfold marked
  rw [sum_congr rfl q,sum_const,nsmul_eq_mul,mul_assoc]

theorem nonzero_slots (x y : Owner → ℂ) (B : Finset Owner) {u v : ℂ}
    (hu : ∀ i ∉ B, x i = u) (hv : ∀ i ∉ B, y i = v) :
    marked x y univ =
      (↑(37-B.card : ℕ) : ℂ) * v * u^(37-B.card-1) * (∏ k ∈ B, x k) +
      u^(37-B.card) * marked x y B := by
  let A := univ \ B
  have ha : ∀ i ∈ A, x i = u := fun i hi => hu i (mem_sdiff.mp hi).2
  have hb : ∀ i ∈ A, y i = v := fun i hi => hv i (mem_sdiff.mp hi).2
  have hc : A.card = 37-B.card := by
    rw [show A = univ \ B by rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have hd : Disjoint A B := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have he : A ∪ B = univ := sdiff_union_of_subset (subset_univ _)
  have hp : ∏ k ∈ A, x k = ∏ _k ∈ A, u := prod_congr rfl ha
  have h := partition x y hd
  rw [he,duplicate x y ha hb,hp,prod_const,hc] at h
  exact h

theorem four_slots (x y : Owner → ℂ) (B : Finset Owner) {u v : ℂ}
    (hc : B.card = 4) (hu : ∀ i ∉ B, x i = u) (hv : ∀ i ∉ B, y i = v) :
    scale * marked x y univ =
      scale * u^32 * (33 * v * (∏ k ∈ B, x k) + u * marked x y B) := by
  rw [nonzero_slots x y B hu hv,hc]
  norm_num
  ring

theorem low_fraction {t c : ℝ} (hc : 0 < c) (ht : t ≤ c) :
    1 - Real.log (max t c / c) = 1 := by
  simp [max_eq_right ht,hc.ne']

theorem one_large {a b c t : ℝ} (ha : c < a) (hb : c < b)
    (hs : a+b ≤ t) (ht : t ≤ 2*c) : False := by linarith

theorem five_caps {c : ℕ}
    (h : c=2952 ∨ c=3698 ∨ c=3880 ∨ c=4096 ∨ c=5130) :
    2952 ≤ c ∧ 5904 ≤ 2*c := by omega

#print axioms partition
#print axioms duplicate
#print axioms nonzero_slots
#print axioms four_slots
#print axioms low_fraction
#print axioms one_large
#print axioms five_caps
end
end PrimeGap37.Helmert.Extra

end

section



/-! target168_helmcert_audit.md §2. Physical cut on the actual 1080 and
240 rows. The row norms come from the frozen integer tables. -/
open Finset
namespace PrimeGap37.Helmert.FullTail
noncomputable section
open Frequency (carrier carrier_energy amplitude_bound Multi physical)
open Extra (Tuple Carrier low high row)
abbrev LowIndex := Fin 1080
abbrev HighIndex := Fin 240

private theorem weighted {ι J : Type*} [Fintype ι] [Fintype J]
    (d : ι → J → ℂ) (l : ι → J → ℂ) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hd : ∀ i j, ‖d i j‖ ≤ r i)
    (hl : ∀ i, ∑ j, ‖l i j‖^2 ≤ 1) :
    ∑ j, (∑ i, d i j * l i j).re ^ 2 ≤ (∑ i, r i)^2 := by
  calc
    _ ≤ ∑ j, (∑ i, r i) * ∑ i, r i * ‖l i j‖^2 := by
      refine sum_le_sum fun j _ => ?_
      refine (amplitude_bound (fun i => d i j) (fun i => l i j)).trans ?_
      exact mul_le_mul (sum_le_sum fun i _ => hd i j)
        (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i j) (sq_nonneg _))
        (by positivity) (sum_nonneg fun i _ => hr i)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, sq]
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _ => hr i)
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right (hr i) (hl i)

def lowScale (b : Fin 16 → Fin 32 → ℝ) (g : LowIndex → Fin 16)
    (d : LowIndex → ℂ) (i : LowIndex) (j : Multi) : ℂ :=
  if physical j > 0.49999 then (LowTail.pulse (b (g i)) (physical j) : ℂ) * d i else 0

theorem low_tail (b : Fin 16 → Fin 32 → ℝ) (g : LowIndex → Fin 16)
    (d : LowIndex → ℂ) (l : LowIndex → Frequency.Label → ℂ)
    (hl : ∀ i, ∑ a, ‖l i a‖^2 ≤ 1)
    (hm : ∑ i, ‖d i‖ * ∑ m, |b (g i) m| ≤ 42.518) :
    ∑ j : Multi, (∑ i, lowScale b g d i j * carrier (l i) j).re ^ 2 ≤
      (42.518 * 0.0000000137)^2 := by
  let r := fun i => ‖d i‖ * (∑ m, |b (g i) m|) * 0.0000000137
  have hr (i : LowIndex) : 0 ≤ r i := by unfold r; positivity
  have hd (i : LowIndex) (j : Multi) : ‖lowScale b g d i j‖ ≤ r i := by
    unfold lowScale
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (LowTail.pulse_tail _ h.le) (norm_nonneg _)).trans ?_
      exact le_of_eq (by unfold r; ring)
    · simpa using hr i
  have he (i : LowIndex) : ∑ j, ‖carrier (l i) j‖^2 ≤ 1 := by
    rw [carrier_energy]
    exact pow_le_one₀ (by positivity) (hl i)
  refine (weighted _ _ _ hr hd he).trans ?_
  apply pow_le_pow_left₀ (sum_nonneg fun i _ => hr i)
  unfold r
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hm (by norm_num)

def size (y : Carrier) : ℝ := Real.sqrt (∑ l, ‖high y l‖^2)
def unitRow (x y : Carrier) (j : Tuple) : ℂ := row x y j / (size y : ℂ)

theorem size_sq (y : Carrier) : size y ^ 2 = ∑ l, ‖high y l‖^2 :=
  Real.sq_sqrt (by positivity)

theorem unit_mass (x y : Carrier) (hx : ∑ l, ‖low x l‖^2 ≤ 1) (hy : 0 < size y) :
    ∑ j, ‖unitRow x y j‖^2 ≤ 1 := by
  simp only [unitRow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,div_pow]
  rw [← sum_div,Extra.energy,div_le_iff₀ (by positivity),one_mul,size_sq]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hx)

def power (j : Tuple) : ℝ :=
  1379373467 / 40960000000000 * (∑ i, (((j i).val : ℝ) + 2))

def multiplier (j : Tuple) : ℝ :=
  if power j > 0.49999 then Focus.phi (power j) else 0

theorem high_tail (x y : HighIndex → Carrier)
    (hx : ∀ i, ∑ l, ‖low (x i) l‖^2 ≤ 1) (hy : ∀ i, 0 < size (y i))
    (hm : ∑ i, size (y i) ≤ 0.940) :
    ∑ j : Tuple, (multiplier j * (∑ i, row (x i) (y i) j).re)^2 ≤
      (0.000000376 : ℝ)^2 := by
  let d := fun i (j : Tuple) => ((multiplier j * size (y i) : ℝ) : ℂ)
  let r := fun i => 0.0000004 * size (y i)
  have hr (i : HighIndex) : 0 ≤ r i := mul_nonneg (by norm_num) (hy i).le
  have hd (i : HighIndex) (j : Tuple) : ‖d i j‖ ≤ r i := by
    simp only [d,r,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (hy i)]
    apply mul_le_mul_of_nonneg_right _ (hy i).le
    unfold multiplier
    split_ifs with h
    · exact Focus.cutoff_tail h.le
    · norm_num
  have he := weighted d (fun i => unitRow (x i) (y i)) r hr hd
    (fun i => unit_mass _ _ (hx i) (hy i))
  have hi (i : HighIndex) (j : Tuple) :
      d i j * unitRow (x i) (y i) j = (multiplier j : ℂ) * row (x i) (y i) j := by
    have h0 : (size (y i) : ℂ) ≠ 0 := by exact_mod_cast (hy i).ne'
    simp only [d,unitRow,Complex.ofReal_mul]
    field_simp
  simp only [hi,← mul_sum,Complex.re_ofReal_mul] at he
  refine he.trans (pow_le_pow_left₀ (sum_nonneg fun i _ => hr i) ?_ _)
  unfold r
  rw [← mul_sum]
  linarith

#print axioms low_tail
#print axioms size_sq
#print axioms unit_mass
#print axioms high_tail
end
end PrimeGap37.Helmert.FullTail

end

section


/-! target168_helmcert_method.md §22 applied to §20.
The positive-square and label integrals are inputs of the finite arithmetic. -/
open Finset
open scoped InnerProductSpace
namespace PrimeGap37.Helmert.Cuts20
open PrimeGap37.HelmHighLoss (mass probability)
noncomputable section

def retained : Fin 13 → ℝ := ![0, 26715397/100000000000, 6505729/20000000000, 6818793/20000000000, 6996569/20000000000, 8950497/25000000000, 4490613/12500000000, 3585721/10000000000, 4451351/12500000000, 35557827/100000000000, 7958541/25000000000, 8754603/25000000000, 7958541/25000000000]
def fee : Fin 13 → ℝ := ![4862923547/1000000000000000, 412491983/1000000000000000, 176744011/200000000000000, 1018499519/500000000000000, 3992076411/1000000000000000, 93273471/62500000000000, 1657018147/1000000000000000, 108966667/62500000000000, 173650089/100000000000000, 1044142609/1000000000000000, 3112387209/1000000000000000, 810139013/100000000000000, 1600364027/200000000000000]

set_option maxHeartbeats 1500000 in
theorem contributions (i : Fin 13) :
    0 ≤ fee i ∧ probability i * mass i * (0.00039368183-retained i) ≤ (fee i)^2 := by
  fin_cases i <;> norm_num [fee, probability, mass, retained]

theorem fees : (∑ i, fee i) = (0.000039077312362 : ℝ) := by
  norm_num [Fin.sum_univ_succ, fee]

theorem cross (s : Fin 13 → ℝ)
    (h : ∀ i, s i ^ 2 ≤ probability i * mass i * (0.00039368183-retained i)) :
    |∑ i, s i| ≤ 0.000039077312362 := by
  rw [← fees]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  apply le_of_sq_le_sq _ (contributions i).1
  rw [sq_abs]
  exact (h i).trans (contributions i).2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem credit (F PF Y X₀ X : H) (s : Fin 13 → ℝ)
    (hF : ‖F‖^2 ≤ 1.000001490586118) (ht : ‖X₀-X‖ ≤ 0.000000146316)
    (hm : 0.00039372372 ≤ ⟪F,X₀⟫_ℝ) (hg : ‖X‖^2 ≤ 0.00039368183)
    (hy : ⟪Y,X⟫_ℝ = 0) (hc : ⟪F-PF,X⟫_ℝ = ∑ i, s i)
    (hs : ∀ i, s i ^ 2 ≤ probability i * mass i * (0.00039368183-retained i))
    (hp : 0.00113173618 < ‖PF‖^2 - ‖PF-(1.00634458:ℝ) • Y‖^2) :
    0.00145095414 < ‖PF‖^2 - ‖PF-(1.00634458:ℝ) • Y-(0.90047358:ℝ) • X‖^2 := by
  have c := hc.trans_le ((le_abs_self _).trans (cross s hs))
  have h : ‖F‖ ≤ 1.000001 := by nlinarith only [hF]
  have e : ⟪F,X₀-X⟫_ℝ ≤ 0.000000146317 :=
    ((le_abs_self _).trans (abs_real_inner_le_norm F (X₀-X))).trans
      ((mul_le_mul h ht (norm_nonneg _) (by norm_num)).trans (by norm_num))
  rw [inner_sub_right] at e
  rw [inner_sub_left] at c
  rw [norm_sub_sq_real (PF-(1.00634458:ℝ) • Y) ((0.90047358:ℝ) • X),
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_sub_left,
    real_inner_smul_left,hy]
  linarith only [hm,hg,c,e,hp]

theorem funds {A B : ℝ} (ha : 0.000308573581687 < A) (hb : 0.00145095414 < B) :
    0.001759527721687 < A + B := by linarith

#print axioms contributions
#print axioms fees
#print axioms cross
#print axioms credit
#print axioms funds
end
end PrimeGap37.Helmert.Cuts20
end

section


/-! target168_helmcert_method.md §22 applied to §21.
The positive-square and label integrals are inputs of the finite arithmetic. -/
open Finset
open scoped InnerProductSpace
namespace PrimeGap37.Helmert.Cuts21
open PrimeGap37.HelmHighLoss (mass probability)
noncomputable section

def retained : Fin 13 → ℝ := ![0, 3495403/12500000000, 17073941/50000000000, 7194037/20000000000, 9276893/25000000000, 38259547/100000000000, 19248089/50000000000, 38467531/100000000000, 1192811/3125000000, 38108947/100000000000, 33244131/100000000000, 1883321/5000000000, 33244131/100000000000]
def fee : Fin 13 → ℝ := ![2560967241/500000000000000, 229818547/500000000000000, 521457743/500000000000000, 307724533/125000000000000, 4884803747/1000000000000000, 919400951/500000000000000, 1015935119/500000000000000, 2123014227/1000000000000000, 2101629761/1000000000000000, 1261810833/1000000000000000, 457741617/125000000000000, 9520504739/1000000000000000, 9414679709/1000000000000000]

set_option maxHeartbeats 1500000 in
theorem contributions (i : Fin 13) :
    0 ≤ fee i ∧ probability i * mass i * (0.00043673553-retained i) ≤ (fee i)^2 := by
  fin_cases i <;> norm_num [fee, probability, mass, retained]

theorem fees : (∑ i, fee i) = (0.000045925331418 : ℝ) := by
  norm_num [Fin.sum_univ_succ, fee]

theorem cross (s : Fin 13 → ℝ)
    (h : ∀ i, s i ^ 2 ≤ probability i * mass i * (0.00043673553-retained i)) :
    |∑ i, s i| ≤ 0.000045925331418 := by
  rw [← fees]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  apply le_of_sq_le_sq _ (contributions i).1
  rw [sq_abs]
  exact (h i).trans (contributions i).2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem credit (F PF Y X₀ X : H) (s : Fin 13 → ℝ)
    (hF : ‖F‖^2 ≤ 1.000001490586118) (ht : ‖X₀-X‖ ≤ 0.000000376000)
    (hm : 0.00043735056 ≤ ⟪F,X₀⟫_ℝ) (hg : ‖X‖^2 ≤ 0.00043673553)
    (hy : ⟪Y,X⟫_ℝ = 0) (hc : ⟪F-PF,X⟫_ℝ = ∑ i, s i)
    (hs : ∀ i, s i ^ 2 ≤ probability i * mass i * (0.00043673553-retained i))
    (hp : 0.00113173618 < ‖PF‖^2 - ‖PF-(1.00634458:ℝ) • Y‖^2) :
    0.00148187828 < ‖PF‖^2 - ‖PF-(1.00634458:ℝ) • Y-(0.89539137:ℝ) • X‖^2 := by
  have c := hc.trans_le ((le_abs_self _).trans (cross s hs))
  have h : ‖F‖ ≤ 1.000001 := by nlinarith only [hF]
  have e : ⟪F,X₀-X⟫_ℝ ≤ 0.000000376001 :=
    ((le_abs_self _).trans (abs_real_inner_le_norm F (X₀-X))).trans
      ((mul_le_mul h ht (norm_nonneg _) (by norm_num)).trans (by norm_num))
  rw [inner_sub_right] at e
  rw [inner_sub_left] at c
  rw [norm_sub_sq_real (PF-(1.00634458:ℝ) • Y) ((0.89539137:ℝ) • X),
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_sub_left,
    real_inner_smul_left,hy]
  linarith only [hm,hg,c,e,hp]

theorem funds {A B : ℝ} (ha : 0.000308573581687 < A) (hb : 0.00148187828 < B) :
    0.001790451861687 < A + B := by linarith

#print axioms contributions
#print axioms fees
#print axioms cross
#print axioms credit
#print axioms funds
end
end PrimeGap37.Helmert.Cuts21
end

section


/-! target168_helmcert_method.md §23. Ordered rank-two insertion followed by
label projection. Both legs of the same owner occupy that owner's total.
The positive insertion measure, F3 cell data and large ordered Gram remain inputs. -/
open Finset
namespace PrimeGap37.Helmert.Witness
open Box (Owner)
open Extra (Wide Tuple base kept asTag single)
open PrimeGap37.HelmHighLoss (Cells)
noncomputable section

structure Mark where
  a : Owner
  b : Owner
  i : Fin 4097
  k : Fin 4097
deriving Fintype, DecidableEq

def allowed (m : Mark) (j : Tag) : Prop :=
  if m.a = m.b then m.i.val + m.k.val ≤ j m.a + 2
  else m.i.val ≤ j m.a + 1 ∧ m.k.val ≤ j m.b + 1

instance (m : Mark) (j : Tag) : Decidable (allowed m j) := by
  unfold allowed
  split <;> infer_instance

def indices (x : Wide) : Tag := fun a => (x a).val
def denom (m : Mark) : ℕ := (m.i.val-1)*(m.k.val-1)
def weight (m : Mark) : ℝ :=
  ((((2^48 + denom m - 1) / denom m : ℕ) : ℝ) / 2^48)
def admissible (wide : Bool) (m : Mark) : Prop :=
  1725 ≤ m.k.val ∧ m.k.val ≤ m.i.val ∧
  16384 < 2*m.i.val + 5*m.k.val ∧
  (if wide then 2952 < m.i.val else m.i.val ≤ 2952)
def rankBoxes (wide : Bool) : Finset Mark := by
  classical
  exact univ.filter (admissible wide)
def cost (s : Finset Mark) (j : Tag) : ℝ :=
  ∑ m ∈ s, if allowed m j then weight m else 0

theorem weight_nonneg (m : Mark) : 0 ≤ weight m := by unfold weight; positivity
theorem cost_nonneg (s : Finset Mark) (j : Tag) : 0 ≤ cost s j :=
  sum_nonneg fun m _ => by split; exact weight_nonneg m; exact le_rfl

theorem round_up (m : Mark) (hd : 0 < denom m) :
    1 / (denom m : ℝ) ≤ weight m := by
  have he := Nat.mod_add_div (2^48 + denom m - 1) (denom m)
  have hm := Nat.mod_lt (2^48 + denom m - 1) hd
  have hu : 2^48 ≤ denom m * ((2^48 + denom m - 1)/denom m) := by omega
  unfold weight
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by norm_num),one_mul,mul_comm]
  exact_mod_cast hu

theorem unit_price (m : Mark) {x q : ℝ} (hx : (m.i.val:ℝ)-1 < x)
    (hq : (m.k.val:ℝ)-1 < q) (hi : 1 < m.i.val) (hk : 1 < m.k.val) :
    1/(x*q) ≤ weight m := by
  have he : (denom m:ℝ) = ((m.i.val:ℝ)-1)*((m.k.val:ℝ)-1) := by
    unfold denom
    rw [Nat.cast_mul,Nat.cast_sub hi.le,Nat.cast_sub hk.le,Nat.cast_one]
  have ix : (0:ℝ) < (m.i.val:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hi)
  have iq : (0:ℝ) < (m.k.val:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hk)
  have hd : (0:ℝ) < (denom m:ℝ) := by rw [he]; exact mul_pos ix iq
  refine le_trans ?_ (round_up m (by exact_mod_cast hd))
  exact one_div_le_one_div_of_le hd (he.trans_le (mul_le_mul hx.le hq.le iq.le (ix.trans hx).le))

theorem placement (m : Mark) (wide : Bool) {x q : ℝ}
    (hx : (m.i.val:ℝ)-1 < x) (hu : x ≤ m.i.val)
    (hq : (m.k.val:ℝ)-1 < q) (hv : q ≤ m.k.val)
    (hs : q ≤ x) (ht : (82790:ℝ)/48 < q)
    (he : 16384 < 2*x+5*q) (hw : if wide then 2952 < x else x ≤ 2952) :
    admissible wide m := by
  have hk : 1725 ≤ m.k.val := by
    have h : (1724:ℝ) < m.k.val := by linarith
    exact_mod_cast h
  have hj : m.k.val ≤ m.i.val := by
    by_contra! hn
    have h : (m.i.val:ℝ)+1 ≤ m.k.val := by exact_mod_cast hn
    linarith
  have hp : (16384:ℝ) < 2*m.i.val + 5*m.k.val := by linarith
  refine ⟨hk,hj,by exact_mod_cast hp,?_⟩
  by_cases e : wide = true
  · rw [ite_eq_left e] at hw ⊢
    exact_mod_cast hw.trans_le hu
  · rw [ite_eq_right e] at hw ⊢
    by_contra! hn
    have h : (2953:ℝ) ≤ m.i.val := by exact_mod_cast hn
    linarith

theorem support_bin (m : Mark) {x q : ℝ} {t : Owner → ℝ} {z : Wide}
    (hc : Cells z t) (hx : (m.i.val:ℝ)-1 < x) (hq : (m.k.val:ℝ)-1 < q)
    (ins : if m.a = m.b then x+q ≤ t m.a else x ≤ t m.a ∧ q ≤ t m.b) :
    allowed m (indices z) := by
  unfold allowed indices
  by_cases e : m.a = m.b
  · rw [ite_eq_left e] at ins ⊢
    by_contra! hn
    have h : ((z m.a).val:ℝ)+3 ≤ (m.i.val:ℝ)+m.k.val := by exact_mod_cast hn
    linarith only [h,hx,hq,ins,(hc m.a).2]
  · rw [ite_eq_right e] at ins ⊢
    constructor
    · by_contra! hn
      have h : ((z m.a).val:ℝ)+2 ≤ m.i.val := by exact_mod_cast hn
      linarith only [h,hx,ins.1,(hc m.a).2]
    · by_contra! hn
      have h : ((z m.b).val:ℝ)+2 ≤ m.k.val := by exact_mod_cast hn
      linarith only [h,hq,ins.2,(hc m.b).2]

theorem label (m : Mark) {x : Wide} {j : Tag} (h : allowed m (indices x))
    (hx : tensor j x ≠ 0) : allowed m j := by
  have hh (k : Owner) : (x k).val ≤ j k := by
    by_contra! hn
    apply hx
    exact prod_eq_zero (mem_univ k) (by simp [D,raw,hn.ne',hn.not_gt])
  have a := hh m.a
  have b := hh m.b
  unfold allowed indices at h
  unfold allowed
  by_cases e : m.a = m.b
  · rw [ite_eq_left e] at h ⊢
    omega
  · rw [ite_eq_right e] at h ⊢
    omega

private theorem valid_tuple (t : Tuple) : valid 5904 (37*5903) (asTag t) := by
  have hv (i : Owner) : 0 < asTag t i ∧ asTag t i ≤ 5903 := by
    unfold asTag
    have h := (t i).isLt
    omega
  refine ⟨fun i => ⟨(hv i).1,Nat.lt_succ_of_le (hv i).2⟩,?_⟩
  have h : (∑ i, asTag t i) ≤ ∑ _i : Owner, (5903:ℕ) := sum_le_sum fun i _ => (hv i).2
  simpa [Owner] using h

private theorem valid_set (A : Finset Tuple) (P : Tag → Prop) [DecidablePred P] :
    ∀ j ∈ (A.image asTag).filter P, valid 5904 (37*5903) j := by
  intro j hj
  obtain ⟨t,_,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
  exact valid_tuple t

theorem base_valid : ∀ j ∈ base, valid 5904 (37*5903) j := by
  classical
  exact valid_set univ single

private theorem restricted (A : Finset Tag) (c : Tag → ℝ) (m : Mark)
    {x : Wide} (hx : allowed m (indices x)) :
    synthesis (A.filter (allowed m)) c x = synthesis A c x := by
  refine sum_subset (filter_subset _ _) fun j hj hn => ?_
  have h : tensor j x = 0 := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hj,label m hx h⟩)
  rw [h,mul_zero]

private theorem one_sum (A B : Finset Tag) (ha : ∀ j ∈ A, valid 5904 (37*5903) j)
    (hb : B ⊆ A) (c : Tag → ℝ) (m : Mark) :
    ∑ x : Wide, (if allowed m (indices x) then weight m else 0) * (synthesis B c x)^2 ≤
      ∑ j ∈ A, (if allowed m j then weight m else 0) * c j ^ 2 := by
  calc
    _ ≤ ∑ x : Wide, weight m * (synthesis (B.filter (allowed m)) c x)^2 := by
      refine sum_le_sum fun x _ => ?_
      split
      · rename_i h
        rw [restricted B c m h]
      · rw [zero_mul]
        exact mul_nonneg (weight_nonneg m) (sq_nonneg _)
    _ ≤ weight m * ∑ j ∈ A.filter (allowed m), c j ^ 2 := by
      rw [← mul_sum,synthesis_energy _ (fun j hj => ha j (hb (mem_filter.mp hj).1))]
      refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg m)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hb)
        (fun j _ _ => sq_nonneg (c j))
    _ = _ := by simp only [mul_sum,sum_filter,ite_mul,mul_ite,zero_mul,mul_zero]

private theorem by_marks (A B : Finset Tag) (ha : ∀ j ∈ A, valid 5904 (37*5903) j)
    (hb : B ⊆ A) (c : Tag → ℝ) (s : Finset Mark) :
    ∑ x : Wide, cost s (indices x) * (synthesis B c x)^2 ≤
      ∑ j ∈ A, cost s j * c j ^ 2 := by
  simp only [cost,sum_mul]
  rw [sum_comm,sum_comm (s:=A)]
  exact sum_le_sum fun m _ => one_sum A B ha hb c m

theorem weighted (c : Tag → ℝ) (wide : Bool) :
    ∑ x : Wide, cost (rankBoxes wide) (indices x) * (synthesis kept c x)^2 ≤
      ∑ j ∈ base, cost (rankBoxes wide) j * c j ^ 2 :=
  by_marks base kept base_valid (filter_subset _ _) c (rankBoxes wide)

theorem ordered_low (a b : Owner) (h : a ≠ b) :
    (univ.erase a).card * ((univ.erase a).erase b).card = 1260 := by
  rw [card_erase_of_mem (show b ∈ univ.erase a by simp [h.symm]),
      card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]

private theorem cc (y z f g : Wide → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hz : ∀ x, (z x)^2 ≤ f x * g x) :
    (∑ x, z x * y x)^2 ≤ (∑ x, f x) * ∑ x, g x * (y x)^2 := by
  let a := fun x => Real.sqrt (f x)
  let b := fun x => Real.sqrt (g x) * |y x|
  have ha (x : Wide) : (a x)^2 = f x := Real.sq_sqrt (hf x)
  have hb (x : Wide) : (b x)^2 = g x * (y x)^2 := by
    rw [show b x = _ by rfl, mul_pow,Real.sq_sqrt (hg x),sq_abs]
  have h (x : Wide) : |z x * y x| ≤ a x * b x := by
    apply le_of_sq_le_sq _ (show 0 ≤ a x * b x by unfold a b; positivity)
    rw [sq_abs,mul_pow,mul_pow,ha,hb,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hz x) (sq_nonneg _)
  have t := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun x _ => h x)
  have s := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans t)).2 t
  rw [sq_abs] at s
  have u := s.trans (sum_mul_sq_le_sq_mul_sq univ a b)
  simpa only [ha,hb] using u

theorem rank_square (wide : Bool) (c : Tag → ℝ) (z F2 : Wide → ℝ) {D R : ℝ}
    (hf : ∀ x, 0 ≤ F2 x)
    (hz : ∀ x, (z x)^2 ≤ F2 x * cost (rankBoxes wide) (indices x))
    (hd : ∑ x, F2 x ≤ D)
    (hr : ∑ j ∈ base, cost (rankBoxes wide) j * c j ^ 2 ≤ R) :
    (∑ x, z x * synthesis kept c x)^2 ≤ D * R := by
  have h₂ := (weighted c wide).trans hr
  have h₁ := cc (synthesis kept c) z F2 (fun x => cost (rankBoxes wide) (indices x))
    hf (fun _ => cost_nonneg _ _) hz
  exact h₁.trans (mul_le_mul hd h₂
      (sum_nonneg fun x _ => mul_nonneg (cost_nonneg _ _) (sq_nonneg _))
      ((sum_nonneg fun x _ => hf x).trans hd))

#print axioms weight_nonneg
#print axioms cost_nonneg
#print axioms round_up
#print axioms unit_price
#print axioms placement
#print axioms support_bin
#print axioms label
#print axioms base_valid
#print axioms weighted
#print axioms ordered_low
#print axioms rank_square
end
end PrimeGap37.Helmert.Witness

end

section



/-! target168_helmcert_method.md §23 applied to §20.
The positive-square and label integrals are inputs of the finite arithmetic. -/
open Finset
open scoped InnerProductSpace
namespace PrimeGap37.Helmert.Witness20
open PrimeGap37.HelmHighLoss (mass probability)
noncomputable section

def cellCharge (i : Fin 13) : ℝ :=
  if i = 11 then 0.000001032835 else if i = 12 then 0.000001457656 else
    probability i * (0.00039368183-Cuts20.retained i)
def fee : Fin 13 → ℝ := ![4862923547/1000000000000000, 412491983/1000000000000000, 176744011/200000000000000, 1018499519/500000000000000, 3992076411/1000000000000000, 93273471/62500000000000, 1657018147/1000000000000000, 108966667/62500000000000, 173650089/100000000000000, 1044142609/1000000000000000, 3112387209/1000000000000000, 225232583/62500000000000, 510688581/200000000000000]

set_option maxHeartbeats 1500000 in
theorem contributions (i : Fin 13) :
    0 ≤ fee i ∧ mass i * cellCharge i ≤ (fee i)^2 := by
  fin_cases i <;> norm_num [fee, probability, mass, cellCharge, Cuts20.retained]

theorem fees : (∑ i, fee i) = (0.000029131266330 : ℝ) := by
  norm_num [Fin.sum_univ_succ, fee]

theorem cross (s : Fin 13 → ℝ)
    (h : ∀ i, s i ^ 2 ≤ mass i * cellCharge i) :
    |∑ i, s i| ≤ 0.000029131266330 := by
  rw [← fees]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  apply le_of_sq_le_sq _ (contributions i).1
  rw [sq_abs]
  exact (h i).trans (contributions i).2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem credit (F PF Y X₀ X : H) (s : Fin 13 → ℝ)
    (hF : ‖F‖^2 ≤ 1.000001490586118) (ht : ‖X₀-X‖ ≤ 0.000000146316)
    (hm : 0.00039372372 ≤ ⟪F,X₀⟫_ℝ) (hg : ‖X‖^2 ≤ 0.00039368183)
    (hy : ⟪Y,X⟫_ℝ = 0) (hc : ⟪F-PF,X⟫_ℝ = ∑ i, s i)
    (hs : ∀ i, s i ^ 2 ≤ mass i * cellCharge i)
    (hp : 0.00113173618 < ‖PF‖^2 - ‖PF-(1.00634458:ℝ) • Y‖^2) :
    0.00146911773 < ‖PF‖^2 - ‖PF-(1.00634458:ℝ) • Y-(0.92573776:ℝ) • X‖^2 := by
  have c := hc.trans_le ((le_abs_self _).trans (cross s hs))
  have h : ‖F‖ ≤ 1.000001 := by nlinarith only [hF]
  have e : ⟪F,X₀-X⟫_ℝ ≤ 0.000000146317 :=
    ((le_abs_self _).trans (abs_real_inner_le_norm F (X₀-X))).trans
      ((mul_le_mul h ht (norm_nonneg _) (by norm_num)).trans (by norm_num))
  rw [inner_sub_right] at e
  rw [inner_sub_left] at c
  rw [norm_sub_sq_real (PF-(1.00634458:ℝ) • Y) ((0.92573776:ℝ) • X),
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_sub_left,
    real_inner_smul_left,hy]
  linarith only [hm,hg,c,e,hp]

theorem funds {A B : ℝ} (ha : 0.000308573581687 < A) (hb : 0.00146911773 < B) :
    0.001777691311687 < A + B := by linarith

#print axioms contributions
#print axioms fees
#print axioms cross
#print axioms credit
#print axioms funds
end
end PrimeGap37.Helmert.Witness20
end

section



/-! target168_helmcert_method.md §23 applied to §21.
The positive-square and label integrals are inputs of the finite arithmetic. -/
open Finset
open scoped InnerProductSpace
namespace PrimeGap37.Helmert.Witness21
open PrimeGap37.HelmHighLoss (mass probability)
noncomputable section

def cellCharge (i : Fin 13) : ℝ :=
  if i = 11 then 0.000001518023 else if i = 12 then 0.000002170103 else
    probability i * (0.00043673553-Cuts21.retained i)
def fee : Fin 13 → ℝ := ![2560967241/500000000000000, 229818547/500000000000000, 521457743/500000000000000, 307724533/125000000000000, 4884803747/1000000000000000, 919400951/500000000000000, 1015935119/500000000000000, 2123014227/1000000000000000, 2101629761/1000000000000000, 1261810833/1000000000000000, 457741617/125000000000000, 546116019/125000000000000, 12462317/4000000000000]

set_option maxHeartbeats 1500000 in
theorem contributions (i : Fin 13) :
    0 ≤ fee i ∧ mass i * cellCharge i ≤ (fee i)^2 := by
  fin_cases i <;> norm_num [fee, probability, mass, cellCharge, Cuts21.retained]

theorem fees : (∑ i, fee i) = (0.000034474654372 : ℝ) := by
  norm_num [Fin.sum_univ_succ, fee]

theorem cross (s : Fin 13 → ℝ)
    (h : ∀ i, s i ^ 2 ≤ mass i * cellCharge i) :
    |∑ i, s i| ≤ 0.000034474654372 := by
  rw [← fees]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  apply le_of_sq_le_sq _ (contributions i).1
  rw [sq_abs]
  exact (h i).trans (contributions i).2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem credit (F PF Y X₀ X : H) (s : Fin 13 → ℝ)
    (hF : ‖F‖^2 ≤ 1.000001490586118) (ht : ‖X₀-X‖ ≤ 0.000000376000)
    (hm : 0.00043735056 ≤ ⟪F,X₀⟫_ℝ) (hg : ‖X‖^2 ≤ 0.00043673553)
    (hy : ⟪Y,X⟫_ℝ = 0) (hc : ⟪F-PF,X⟫_ℝ = ∑ i, s i)
    (hs : ∀ i, s i ^ 2 ≤ mass i * cellCharge i)
    (hp : 0.00113173618 < ‖PF‖^2 - ‖PF-(1.00634458:ℝ) • Y‖^2) :
    0.00150268418 < ‖PF‖^2 - ‖PF-(1.00634458:ℝ) • Y-(0.92161016:ℝ) • X‖^2 := by
  have c := hc.trans_le ((le_abs_self _).trans (cross s hs))
  have h : ‖F‖ ≤ 1.000001 := by nlinarith only [hF]
  have e : ⟪F,X₀-X⟫_ℝ ≤ 0.000000376001 :=
    ((le_abs_self _).trans (abs_real_inner_le_norm F (X₀-X))).trans
      ((mul_le_mul h ht (norm_nonneg _) (by norm_num)).trans (by norm_num))
  rw [inner_sub_right] at e
  rw [inner_sub_left] at c
  rw [norm_sub_sq_real (PF-(1.00634458:ℝ) • Y) ((0.92161016:ℝ) • X),
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_sub_left,
    real_inner_smul_left,hy]
  linarith only [hm,hg,c,e,hp]

theorem funds {A B : ℝ} (ha : 0.000308573581687 < A) (hb : 0.00150268418 < B) :
    0.001811257761687 < A + B := by linarith

#print axioms contributions
#print axioms fees
#print axioms cross
#print axioms credit
#print axioms funds
end
end PrimeGap37.Helmert.Witness21
end

section



/-! target168_helmcert_audit.md §4. The two frozen arrays in their native
index spaces. Table values are integer numerators of the declared dyadics.
The equality of the input files to these tables is a numerical obligation. -/
open Finset
namespace PrimeGap37.Helmert.Bridge
noncomputable section
open Extra (Wide)
open Box (Owner)
open FullTail (LowIndex HighIndex)

def rho : ℝ := 0.2624989
def h : ℝ := 1379373467 / (1312494500 * 8192)
def H : ℝ := 1379373467 / 40960000000000
def volume : ℝ := Real.sqrt (h^37)

theorem scale_eq : rho * h = H := by norm_num [rho,h,H]
theorem h_pos : 0 < h := by norm_num [h]
theorem volume_pos : 0 < volume := Real.sqrt_pos.mpr (pow_pos h_pos _)
theorem volume_sq : volume^2 = h^37 := Real.sq_sqrt (pow_pos h_pos _).le

structure Tables where
  /-- Core dyadic rows at positive physical label indices, scale 2^-27. -/
  labels : LowIndex → ℕ → ℤ × ℤ
  /-- Frozen binary64 row coefficients, represented in units 2^-1074. -/
  weight : LowIndex → ℤ × ℤ
  group : LowIndex → Fin 16
  pulse : Fin 16 → Fin 32 → ℤ
  /-- One signed W row at positive label indices, scale 2^-42. -/
  b : Band.Row → ℕ → ℤ
  /-- W label sum indices 8100,...,8250, scale 2^-33. -/
  chi : Band.Row → ℕ → ℤ
  /-- Large label indices 2952,...,5903, scale 2^-43. -/
  marked : HighIndex → ℕ → ℤ × ℤ

def dyadic (z : ℤ × ℤ) (p : ℕ) : ℂ :=
  ⟨(z.1:ℝ)/2^p,(z.2:ℝ)/2^p⟩
def core (i : HighIndex) : LowIndex :=
  ⟨if i.val < 120 then i.val else i.val + 840, by split_ifs <;> omega⟩

theorem core_first (i : HighIndex) (hi : i.val < 120) : (core i).val = i.val := by
  simp [core,hi]

theorem core_last (i : HighIndex) (hi : 120 ≤ i.val) : (core i).val = i.val + 840 := by
  simp [core,hi.not_gt]

def coefficient (t : Tables) (i : LowIndex) (j : ℕ) : ℂ :=
  if j < 2952 then dyadic (t.labels i j) 27 else 0
def marked (t : Tables) (i : HighIndex) (j : ℕ) : ℂ :=
  if 2952 ≤ j then dyadic (t.marked i j) 43 else 0
def argument (j : Tag) : ℝ := H * (∑ i, ((j i : ℝ) + 1))
def z (t : Tables) (j : Tag) : ℝ :=
  (∑ i, (LowTail.pulse (fun m => (t.pulse (t.group i) m : ℝ)/2^1074) (argument j) : ℂ) *
    dyadic (t.weight i) 1074 * ∏ k, coefficient t i (j k)).re
def upper (t : Tables) (j : Tag) : ℝ :=
  Focus.phi (argument j) * (∑ i, Extra.scale * ∑ a : Owner, ∏ k : Owner,
    if k = a then marked t i (j k) else coefficient t (core i) (j k)).re

def lowCarrier (t : Tables) (i : HighIndex) : Extra.Carrier :=
  fun j => dyadic (t.labels (core i) (j.val+1)) 27

def highCarrier (t : Tables) (i : HighIndex) : Extra.Carrier :=
  fun j => dyadic (t.marked i (j.val+1)) 43

theorem upper_row (t : Tables) (j : Extra.Tuple) :
    upper t (Extra.asTag j) = Focus.phi (FullTail.power j) *
      (∑ i, Extra.row (lowCarrier t i) (highCarrier t i) j).re := by
  have he : argument (Extra.asTag j) = FullTail.power j := by
    unfold argument Extra.asTag FullTail.power H
    congr 1
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [upper,he]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [Extra.row]
  congr 1
  refine sum_congr rfl fun a _ => prod_congr rfl fun k _ => ?_
  by_cases hk : k = a
  · simp [hk, Extra.coord, Extra.high, highCarrier, Extra.asTag, marked]
    split <;> simp_all
  · simp [hk, Extra.coord, Extra.low, lowCarrier, Extra.asTag, coefficient]
    rfl

def Y (t : Tables) (x : Wide) : ℝ :=
  synthesis Band.space (Band.combined (z t) t.b t.chi) x

def X (t : Tables) (x : Wide) : ℝ := synthesis Extra.kept (upper t) x

def correction (t : Tables) (x : Wide) : ℝ :=
  (1.00634458 * Y t x + 0.92161016 * X t x) / volume

theorem erase (t : Tables) (i : Owner) (x : Wide) :
    ∑ a : Fin 5904, h * correction t (Function.update x i a) = 0 := by
  simp only [correction,Y,X,← mul_sum,← sum_div,sum_add_distrib,
    Extra.old_erase,Extra.erase,mul_zero,add_zero,zero_div]

theorem orthogonal (t : Tables) : ∑ x : Wide, Y t x * X t x = 0 :=
  Extra.pair (z t) t.b t.chi (upper t)

private theorem low_support (t : Tables) (x : Wide) (hx : Y t x ≠ 0) :
    H * ∑ i, ((x i).val + 1 : ℝ) ≤ 0.49999 := by
  have hi (i : Owner) : (x i).val < 2952 := by
    by_contra! hn
    exact hx (Extra.off_old_box _ hn)
  let p : Box.Grid := fun i => ⟨(x i).val,hi i⟩
  have he : Extra.embed p = x := rfl
  have hu : synthesis Band.space (Band.combined (z t) t.b t.chi) p ≠ 0 := by
    rw [← Extra.embed_value,he]
    exact hx
  exact Band.support_combined _ _ _ p hu

theorem support (t : Tables) (x : Wide) (hx : correction t x ≠ 0) :
    H * ∑ i, ((x i).val + 1 : ℝ) ≤ 0.49999 := by
  by_cases hY : Y t x = 0
  · have hX : X t x ≠ 0 := by
      intro hz
      exact hx (by simp [correction,hY,hz])
    exact Extra.support _ _ hX
  exact low_support t x hY

theorem rescaled (t : Tables) (x : Wide) :
    h^37 * correction t x ^ 2 =
      (1.00634458 * Y t x + 0.92161016 * X t x) ^ 2 := by
  rw [correction, ← volume_sq, div_pow]
  have h0 := volume_pos.ne'
  field_simp

theorem energy (t : Tables) :
    ∑ x : Wide, h^37 * correction t x ^ 2 =
      1.00634458^2 * ∑ x : Wide, Y t x ^ 2 +
      0.92161016^2 * ∑ x : Wide, X t x ^ 2 := by
  have each (x : Wide) : h^37 * correction t x ^ 2 =
      1.00634458^2 * Y t x ^ 2 + 0.92161016^2 * X t x ^ 2 +
      (2*1.00634458*0.92161016) * (Y t x * X t x) := by rw [rescaled]; ring
  simp only [each,sum_add_distrib,← mul_sum,orthogonal,mul_zero,add_zero]

#print axioms scale_eq
#print axioms h_pos
#print axioms volume_pos
#print axioms volume_sq
#print axioms core_first
#print axioms core_last
#print axioms upper_row
#print axioms erase
#print axioms orthogonal
#print axioms support
#print axioms rescaled
#print axioms energy
end
end PrimeGap37.Helmert.Bridge

end

section


/-! target168_helmcert_audit.md §4. Lebesgue integrals after the actual
total-mass pushforward on [0,5904h). Zero extension off the physical box.
The Poisson realization theorem is used separately in the natural proof. -/
open MeasureTheory Finset
namespace PrimeGap37.Helmert.RealCell
noncomputable section
open Box (Owner)
open Extra (Wide)
open Bridge (Tables correction h h_pos)
abbrev Slot := Fin 5904
abbrev Totals := Owner → ℝ

def cell (a : Slot) : Set ℝ := Set.Ico ((a.val : ℝ)*h) (((a.val : ℝ)+1)*h)
def box (x : Wide) : Set Totals := Set.pi Set.univ fun i => cell (x i)
def lifted (t : Tables) (q : Totals) : ℝ :=
  ∑ x : Wide, (box x).indicator (fun _ => correction t x) q

theorem cell_unique {a b : Slot} {x : ℝ} (ha : x ∈ cell a) (hb : x ∈ cell b) : a = b := by
  have step {j k : Slot} (hjk : j.val < k.val) : ((j.val : ℝ)+1)*h ≤ k.val*h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) h_pos.le
  rcases lt_trichotomy a.val b.val with h₁|h₁|h₁
  · exact (ha.2.not_ge ((step h₁).trans hb.1)).elim
  · exact Fin.ext h₁
  · exact (hb.2.not_ge ((step h₁).trans ha.1)).elim

theorem box_unique {x y : Wide} {q : Totals} (hx : q ∈ box x) (hy : q ∈ box y) : x = y := by
  funext i
  exact cell_unique (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i))

theorem on_box (t : Tables) {x : Wide} {q : Totals} (hx : q ∈ box x) :
    lifted t q = correction t x := by
  unfold lifted
  rw [sum_eq_single x]
  · rw [Set.indicator_of_mem hx]
  · exact fun y _ hy => Set.indicator_of_notMem (fun he => hy (box_unique he hx)) _
  · simp

theorem outside (t : Tables) {q : Totals} (h0 : ∀ x, q ∉ box x) : lifted t q = 0 :=
  sum_eq_zero fun x _ => Set.indicator_of_notMem (h0 x) _

theorem nonzero (t : Tables) {q : Totals} (hv : lifted t q ≠ 0) :
    ∃ x : Wide, q ∈ box x ∧ correction t x ≠ 0 := by
  by_cases hu : ∃ x, q ∈ box x
  · obtain ⟨x,hx⟩ := hu
    exact ⟨x,hx,fun e => hv ((on_box t hx).trans e)⟩
  exact (hv (outside t (not_exists.mp hu))).elim

theorem support (t : Tables) {q : Totals} (hv : lifted t q ≠ 0) :
    Bridge.rho * ∑ i, q i ≤ 0.49999 := by
  obtain ⟨x,hx,h₀⟩ := nonzero t hv
  refine le_trans ?_ (Bridge.support t x h₀)
  rw [← Bridge.scale_eq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num [Bridge.rho])
  rw [mul_sum]
  exact sum_le_sum fun i _ => by rw [mul_comm h]; exact (hx i (Set.mem_univ i)).2.le

private theorem cell_volume (a : Slot) : volume (cell a) = ENNReal.ofReal h := by
  rw [cell, Real.volume_Ico]
  congr 1
  ring

theorem box_volume (x : Wide) : volume (box x) = ENNReal.ofReal h ^ 37 := by
  rw [box,MeasureTheory.volume_pi_pi]
  simp [cell_volume,Owner]

private theorem meas (x : Wide) : MeasurableSet (box x) :=
  MeasurableSet.pi (Set.countable_univ) (fun _ _ => measurableSet_Ico)

private theorem box_integral (x : Wide) (c : ℝ) :
    Integrable ((box x).indicator fun _ => c) volume := by
  refine (integrable_indicator_iff (meas x)).mpr (integrableOn_const ?_ enorm_ne_top)
  rw [box_volume]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

private theorem fiber (t : Tables) (q : Totals) (i : Owner) (x : Wide)
    (hx : ∀ k, k ≠ i → q k ∈ cell (x k)) (v : ℝ) :
    lifted t (Function.update q i v) =
      ∑ a : Slot, (cell a).indicator (fun _ => correction t (Function.update x i a)) v := by
  by_cases h₀ : ∃ a : Slot, v ∈ cell a
  · obtain ⟨a,ha⟩ := h₀
    have hb : Function.update q i v ∈ box (Function.update x i a) := by
      intro k _
      by_cases hk : k = i
      · subst k
        simpa using ha
      simpa [hk] using hx k hk
    rw [on_box t hb,sum_eq_single a]
    · rw [Set.indicator_of_mem ha]
    · exact fun b _ hba => Set.indicator_of_notMem (fun e => hba (cell_unique e ha)) _
    · simp
  have hn := not_exists.mp h₀
  have no : ∀ y, Function.update q i v ∉ box y := by
    intro y h
    exact hn (y i) (by simpa using h i (Set.mem_univ i))
  rw [outside t no]
  exact (sum_eq_zero fun a _ => Set.indicator_of_notMem (hn a) _).symm

theorem marginal (t : Tables) (q : Totals) (i : Owner) :
    ∫ v : ℝ, lifted t (Function.update q i v) = 0 := by
  by_cases hw : ∃ x : Wide, ∀ k, k ≠ i → q k ∈ cell (x k)
  · obtain ⟨x,hx⟩ := hw
    simp_rw [fiber t q i x hx]
    rw [integral_finsetSum]
    · refine Eq.trans ?_ (Bridge.erase t i x)
      refine sum_congr rfl fun a _ => ?_
      rw [integral_indicator_const _ (show MeasurableSet (cell a) from measurableSet_Ico),
        Measure.real,cell_volume,ENNReal.toReal_ofReal h_pos.le,smul_eq_mul]
    · intro a _
      exact (integrable_indicator_iff (show MeasurableSet (cell a) from measurableSet_Ico)).mpr
        (integrableOn_const (by rw [cell_volume]; exact ENNReal.ofReal_ne_top))
  have no (v : ℝ) (x : Wide) : Function.update q i v ∉ box x := by
    intro h
    apply hw
    exact ⟨x,fun k hk => by simpa [hk] using h k (Set.mem_univ k)⟩
  simp_rw [fun v => outside t (no v)]
  simp

private theorem sq_point (t : Tables) (q : Totals) :
    lifted t q ^ 2 = ∑ x : Wide, (box x).indicator (fun _ => correction t x ^ 2) q := by
  by_cases h : ∃ x, q ∈ box x
  · obtain ⟨x,hx⟩ := h
    rw [on_box t hx, sum_eq_single x]
    · rw [Set.indicator_of_mem hx]
    · exact fun y _ hy => Set.indicator_of_notMem (fun he => hy (box_unique he hx)) _
    · simp
  have hn := not_exists.mp h
  rw [outside t hn,zero_pow (by decide : 2 ≠ 0)]
  exact (sum_eq_zero fun x _ => Set.indicator_of_notMem (hn x) _).symm

theorem ordinary (t : Tables) :
    ∫ q : Totals, lifted t q ^ 2 =
      1.00634458^2 * ∑ x : Wide, Bridge.Y t x ^ 2 +
      0.92161016^2 * ∑ x : Wide, Bridge.X t x ^ 2 := by
  refine Eq.trans ?_ (Bridge.energy t)
  simp_rw [sq_point]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun x _ => ?_
    rw [integral_indicator_const _ (meas x),Measure.real,box_volume,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal h_pos.le,smul_eq_mul]
  · intro x _
    exact box_integral x _

#print axioms cell_unique
#print axioms box_unique
#print axioms on_box
#print axioms outside
#print axioms nonzero
#print axioms support
#print axioms box_volume
#print axioms marginal
#print axioms ordinary
end
end PrimeGap37.Helmert.RealCell

end

section


/-! target168_helmcert_audit.md §4.1 and Song–Yue 92:1710–1755.
Finite identities for the actual additive 37-owner direction. There
is no claim that the finite harmonic erasure vanishes pointwise. -/
open Finset
namespace PrimeGap37.Helmert.Harmonic
noncomputable section
open Box (Owner)
open Bridge (Tables rho)
open RealCell (lifted Totals)

def shift : Owner → ℕ :=
  ![0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,100,106,
    112,118,120,126,132,136,138,142,148,150,156,160,162,166,168]

def Bx (x W : ℕ) : ℝ := (Nat.totient W : ℝ)/W*Real.log x
def BR (x W : ℕ) : ℝ := rho * Bx x W
def Dscale (x W : ℕ) : ℝ := (x:ℝ)/W*(BR x W)⁻¹^37
def Pscale (x W : ℕ) : ℝ := (x:ℝ)/(Nat.totient W*Real.log x)*(BR x W)⁻¹^36

abbrev Axis (x : ℕ) := Fin (x-1)
abbrev Roots (x : ℕ) := Owner → Axis x
abbrev Others (i : Owner) := {k : Owner // k ≠ i}
abbrev Ret (i : Owner) (x : ℕ) := Others i → Axis x
variable {x : ℕ}

def ownerRoot (b : Axis x) : ℕ := b.val+1
def product (r : Roots x) : ℕ := ∏ k, ownerRoot (r k)
def totals (r : Roots x) : Totals :=
  fun k => Real.log (ownerRoot (r k)) / (rho*Real.log x)

def permitted (W : ℕ) (r : Roots x) : Prop :=
  Squarefree (product r) ∧ Nat.Coprime (product r) W
def value (t : Tables) (W : ℕ) (r : Roots x) : ℝ := by
  classical
  exact if permitted W r then lifted t (totals r) else 0

def contrast (p n : ℕ) (i : Owner) : ℝ :=
  (1 - p * (if p ∣ n + shift i then (1:ℝ) else 0))/(p-1:ℝ)
def localProduct (b n : ℕ) (i : Owner) : ℝ :=
  ∏ p ∈ b.primeFactors, contrast p n i
def full (n : ℕ) (r : Roots x) : ℝ :=
  ∏ i, localProduct (ownerRoot (r i)) n i
def retained (i : Owner) (n : ℕ) (s : Ret i x) : ℝ :=
  ∏ j, localProduct (ownerRoot (s j)) n j.val

def restore (i : Owner) (b : Axis x) (s : Ret i x) : Roots x :=
  (Equiv.funSplitAt i (Axis x)).symm (b,s)
def remove (i : Owner) (r : Roots x) : Ret i x := fun j => r j.val

def erased (t : Tables) (W : ℕ) (i : Owner) (s : Ret i x) : ℝ :=
  (BR x W)⁻¹ * ∑ b : Axis x, value t W (restore i b s) / Nat.totient (ownerRoot b)
def original (t : Tables) (x W n : ℕ) : ℝ :=
  (BR x W)⁻¹^37 * ∑ r : Roots x, value t W r * full n r
def detected (t : Tables) (x W n : ℕ) (i : Owner) : ℝ :=
  (BR x W)⁻¹^36 * ∑ s : Ret i x, erased t W i s * retained i n s

theorem owner_bound (b : Axis x) : ownerRoot b < x := by
  unfold ownerRoot
  have := b.isLt
  omega

theorem restore_value (i : Owner) (b : Axis x) (s : Ret i x) : restore i b s i = b := by
  exact congrArg Prod.fst ((Equiv.funSplitAt i (Axis x)).apply_symm_apply (b,s))

theorem remove_restore (i : Owner) (b : Axis x) (s : Ret i x) :
    remove i (restore i b s) = s := by
  exact congrArg Prod.snd ((Equiv.funSplitAt i (Axis x)).apply_symm_apply (b,s))

theorem cutoff (t : Tables) (W : ℕ) (r : Roots x) (hx : 1 < x) (hv : value t W r ≠ 0) :
    (product r : ℝ) ≤ (x:ℝ)^(0.49999:ℝ) := by
  have hl : lifted t (totals r) ≠ 0 := by
    intro hz
    exact hv (by simp [value,hz])
  have hh := RealCell.support t hl
  have x1 : (1:ℝ) < x := by exact_mod_cast hx
  have xp : (0:ℝ) < x := by linarith
  have lp := Real.log_pos x1
  have hr : 0 < rho := by norm_num [rho]
  have hpos (j : Owner) : (0:ℝ) < ownerRoot (r j) := by
    unfold ownerRoot
    positivity
  have pp : (0:ℝ) < product r := by
    rw [product,Nat.cast_prod]
    exact prod_pos fun j _ => hpos j
  rw [← Real.log_le_log_iff pp (by positivity),Real.log_rpow xp,product,Nat.cast_prod,
    Real.log_prod (fun j _ => (hpos j).ne')]
  unfold totals at hh
  rw [← sum_div,← mul_div_assoc] at hh
  have hh' := (div_le_iff₀ (mul_pos hr lp)).mp hh
  exact le_of_mul_le_mul_left (by linarith only [hh']) hr

theorem squarefree_axis (W : ℕ) (r : Roots x) (h : permitted W r) (i : Owner) :
    Squarefree (ownerRoot (r i)) :=
  h.1.squarefree_of_dvd (dvd_prod_of_mem (fun j => ownerRoot (r j)) (mem_univ i))

theorem totient_factor {b : ℕ} (hb : Squarefree b) :
    (Nat.totient b : ℝ) = ∏ p ∈ b.primeFactors, ((p:ℝ) - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree hb,
    Nat.div_self (Nat.pos_of_ne_zero hb.ne_zero),one_mul,Nat.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  rw [Nat.cast_sub (Nat.one_le_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt),Nat.cast_one]

theorem prime_local {b n : ℕ} (i : Owner) (hb : Squarefree b) (hlt : b < n + shift i)
    (hp : (n + shift i).Prime) :
    localProduct b n i = 1 / Nat.totient b := by
  rw [localProduct,totient_factor hb,one_div,← prod_inv_distrib]
  refine prod_congr rfl fun p he => ?_
  have pp := Nat.prime_of_mem_primeFactors he
  have pb := Nat.le_of_dvd (Nat.pos_of_ne_zero hb.ne_zero) (Nat.dvd_of_mem_primeFactors he)
  have hnd : ¬ p ∣ n + shift i := fun h =>
    (lt_of_le_of_lt pb hlt).ne ((Nat.prime_dvd_prime_iff_eq pp hp).mp h)
  simp [contrast,hnd,one_div]

theorem separate (i : Owner) (n : ℕ) (r : Roots x) :
    full n r = localProduct (ownerRoot (r i)) n i * retained i n (remove i r) := by
  rw [full,← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  exact prod_subtype (p:=fun j => j ≠ i) (univ.erase i) (by simp)
    (fun k => localProduct (ownerRoot (r k)) n k)

theorem prime_split (t : Tables) (W n : ℕ) (i : Owner) (r : Roots x)
    (hn : x ≤ n) (hp : (n+shift i).Prime) :
    value t W r * full n r =
      value t W r / Nat.totient (ownerRoot (r i)) * retained i n (remove i r) := by
  by_cases hw : permitted W r
  · rw [separate i,prime_local i (squarefree_axis W r hw i)
      ((owner_bound (r i)).trans_le (hn.trans (Nat.le_add_right _ _))) hp]
    ring
  simp [value,hw]

theorem exact_erasure (t : Tables) (W n : ℕ) (i : Owner) (hn : x ≤ n)
    (hp : (n+shift i).Prime) : original t x W n = detected t x W n i := by
  let f := fun r : Roots x => value t W r * full n r
  have e := (Equiv.funSplitAt i (Axis x)).symm.sum_comp f
  rw [Fintype.sum_prod_type,sum_comm] at e
  change (BR x W)⁻¹^37 * ∑ r, f r = _
  rw [← e,detected]
  change (BR x W)⁻¹^37 * ∑ s : Ret i x, ∑ b : Axis x, f (restore i b s) = _
  simp only [f,prime_split t W n i _ hn hp,remove_restore,restore_value,erased,mul_sum,sum_mul]
  refine sum_congr rfl fun s _ => sum_congr rfl fun b _ => ?_
  ring

#print axioms owner_bound
#print axioms restore_value
#print axioms remove_restore
#print axioms cutoff
#print axioms squarefree_axis
#print axioms totient_factor
#print axioms prime_local
#print axioms separate
#print axioms prime_split
#print axioms exact_erasure
end
end PrimeGap37.Helmert.Harmonic

end

section


/-! target168_helmcert_audit.md §4.1. The unmarked support and independent
energy for the extra array only. No gcd is imposed between the auxiliary
index and retained roots. -/
open Finset
namespace PrimeGap37.Helmert.Harmonic
noncomputable section
open Box (Owner)
open Bridge (Tables rho)
variable {x W n : ℕ}

def cut (x : ℕ) : ℕ := ⌊(x:ℝ)^(0.000005:ℝ)⌋₊
def allowed (x W : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (cut x)).filter fun b => Squarefree b ∧ Nat.Coprime b W

def G (x W : ℕ) : ℝ := ∑ b ∈ allowed x W, 1 / (Nat.totient b : ℝ)
def aux (x W n : ℕ) (i : Owner) : ℝ :=
  (∑ b ∈ allowed x W, localProduct b n i) / G x W
def wheel (x W b : ℕ) : Finset ℕ :=
  (Ico x (2*x)).filter fun n => n % W = b % W
def hits (x W b : ℕ) (i : Owner) : Finset ℕ :=
  (wheel x W b).filter fun n => (n+shift i).Prime
def actual (t : Tables) (x W b : ℕ) (i : Owner) : ℝ :=
  ∑ n ∈ hits x W b i, (original t x W n)^2
def majorant (t : Tables) (x W b : ℕ) (i : Owner) : ℝ :=
  ∑ n ∈ wheel x W b, (detected t x W n i * aux x W n i)^2

theorem cut_bounds (hx : 1 < x) : 1 ≤ cut x ∧ cut x < x := by
  have h : (1:ℝ) < x := by exact_mod_cast hx
  constructor
  · apply Nat.le_floor
    simpa using Real.one_le_rpow h.le (show (0:ℝ) ≤ 0.000005 by norm_num)
  · rw [cut,Nat.floor_lt (by positivity)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt h (show (0.000005:ℝ) < 1 by norm_num)

theorem allowed_iff {b : ℕ} : b ∈ allowed x W ↔
    (1 ≤ b ∧ b ≤ cut x) ∧ Squarefree b ∧ Nat.Coprime b W := by
  classical
  simp only [allowed,mem_filter,mem_Icc]

theorem G_pos (hx : 1 < x) (W : ℕ) : 0 < G x W := by
  refine sum_pos' (fun _ _ => by positivity) ⟨1,allowed_iff.mpr ?_,by simp⟩
  exact ⟨⟨le_rfl,(cut_bounds hx).1⟩,squarefree_one,Nat.coprime_one_left W⟩

theorem aux_prime (i : Owner) (hx : 1 < x) (hn : x ≤ n) (hp : (n+shift i).Prime) :
    aux x W n i = 1 := by
  have h : (∑ b ∈ allowed x W, localProduct b n i) = G x W := by
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨⟨_,hu⟩,hs,_⟩ := allowed_iff.mp hb
    exact prime_local i hs ((hu.trans_lt (cut_bounds hx).2).trans_le
      (hn.trans (Nat.le_add_right _ _))) hp
  rw [aux,h,div_self (G_pos hx W).ne']

theorem positive_comparison (t : Tables) (b : ℕ) (i : Owner) (hx : 1 < x) :
    actual t x W b i ≤ majorant t x W b i := by
  have he : actual t x W b i = ∑ n ∈ hits x W b i, (detected t x W n i * aux x W n i)^2 := by
    refine sum_congr rfl fun n h => ?_
    obtain ⟨hn,hp⟩ := mem_filter.mp h
    have h₀ := (mem_Ico.mp (mem_filter.mp hn).1).1
    rw [exact_erasure t W n i h₀ hp,aux_prime i hx h₀ hp,mul_one]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

def retProduct {i : Owner} (s : Ret i x) : ℕ := ∏ k, ownerRoot (s k)

theorem restore_product (i : Owner) (a : Axis x) (s : Ret i x) :
    product (restore i a s) = ownerRoot a * retProduct s := by
  let r := restore i a s
  have he : product r = ownerRoot (r i) * retProduct (remove i r) := by
    rw [product,← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    exact prod_subtype (p:=fun j => j ≠ i) (univ.erase i) (by simp)
      (fun k => ownerRoot (r k))
  simpa only [r,restore_value,remove_restore] using he

theorem erased_support (t : Tables) (i : Owner) (s : Ret i x) (hx : 1 < x)
    (he : erased t W i s ≠ 0) : (retProduct s:ℝ) ≤ (x:ℝ)^(0.49999:ℝ) := by
  have hw : ∃ a : Axis x, value t W (restore i a s) ≠ 0 := by
    by_contra! h
    exact he (by simp [erased,h])
  obtain ⟨a,ha⟩ := hw
  have hu := cutoff t W _ hx ha
  rw [restore_product,Nat.cast_mul] at hu
  exact le_trans (le_mul_of_one_le_left (by positivity)
    (show (1:ℝ) ≤ ownerRoot a by exact_mod_cast (Nat.succ_pos a.val))) hu

theorem leg_support (t : Tables) (i : Owner) (s : Ret i x) (hx : 1 < x)
    (he : erased t W i s ≠ 0) {b : ℕ} (hb : b ∈ allowed x W) :
    (retProduct s:ℝ)*b ≤ (x:ℝ)^(0.499995:ℝ) := by
  have h : (b:ℝ) ≤ (x:ℝ)^(0.000005:ℝ) :=
    (Nat.cast_le.mpr (allowed_iff.mp hb).1.2).trans (Nat.floor_le (by positivity))
  have h₀ : (0:ℝ) < x := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  rw [show (0.499995:ℝ) = 0.49999+0.000005 by norm_num,Real.rpow_add h₀]
  exact mul_le_mul (erased_support t i s hx he) h (by positivity) (by positivity)

theorem two_legs (t : Tables) (i : Owner) (s r : Ret i x) (hx : 1 < x)
    (hs : erased t W i s ≠ 0) (hr : erased t W i r ≠ 0) {b c : ℕ}
    (hb : b ∈ allowed x W) (hc : c ∈ allowed x W) :
    (retProduct s:ℝ)*b*((retProduct r:ℝ)*c) ≤ (x:ℝ)^(0.99999:ℝ) := by
  have h₀ : (0:ℝ) < x := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  rw [show (0.99999:ℝ) = 0.499995+0.499995 by norm_num,Real.rpow_add h₀]
  exact mul_le_mul (leg_support t i s hx hs hb) (leg_support t i r hx hr hc)
    (by positivity) (by positivity)

def phiRet {i : Owner} (s : Ret i x) : ℝ := ∏ k, (Nat.totient (ownerRoot (s k)) : ℝ)
def rawEnergy (t : Tables) (x W : ℕ) (i : Owner) : ℝ :=
  ∑ s : Ret i x, (erased t W i s)^2 / phiRet s
def J (t : Tables) (x W : ℕ) (i : Owner) : ℝ :=
  (BR x W)⁻¹^36 * rawEnergy t x W i
def independent (t : Tables) (x W : ℕ) (i : Owner) : ℝ :=
  (BR x W)⁻¹^72 * ∑ s : Ret i x, ∑ b ∈ allowed x W,
    (1 / (Nat.totient b : ℝ)) * ((erased t W i s / G x W)^2 / phiRet s)

theorem diagonal (t : Tables) (W : ℕ) (i : Owner) (hx : 1 < x) :
    independent t x W i = (BR x W)⁻¹^72 * (rawEnergy t x W i / G x W) := by
  unfold independent rawEnergy
  rw [sum_div]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul]
  change G x W * _ = _
  have hg := (G_pos hx W).ne'
  rw [div_pow,div_eq_mul_inv _ (phiRet s),div_eq_mul_inv _ (phiRet s)]
  field_simp

#print axioms cut_bounds
#print axioms allowed_iff
#print axioms G_pos
#print axioms aux_prime
#print axioms positive_comparison
#print axioms restore_product
#print axioms erased_support
#print axioms leg_support
#print axioms two_legs
#print axioms diagonal
end
end PrimeGap37.Helmert.Harmonic

end

section


/-! target168_helmcert_audit.md §§4.1–4.2. Fixed wheel, ordinary and prime
scales. The asymptotic consequence at the end uses only the three stated
limits on the actual arrays. It is conditional on those limits. -/
open Filter
open scoped Topology
namespace PrimeGap37.Helmert.Harmonic
noncomputable section
open Box (Owner)
open Bridge (Tables rho)
variable {x W : ℕ}

theorem Bx_pos (hx : 1 < x) (hW : 0 < W) : 0 < Bx x W := by
  have p : (0:ℝ) < Nat.totient W := by exact_mod_cast Nat.totient_pos.mpr hW
  exact mul_pos (div_pos p (by positivity)) (Real.log_pos (by exact_mod_cast hx))

theorem BR_pos (hx : 1 < x) (hW : 0 < W) : 0 < BR x W :=
  mul_pos (by norm_num [rho]) (Bx_pos hx hW)

theorem Dscale_pos (hx : 1 < x) (hW : 0 < W) : 0 < Dscale x W :=
  mul_pos (div_pos (by exact_mod_cast Nat.zero_lt_of_lt hx) (by positivity))
    (pow_pos (inv_pos.mpr (BR_pos hx hW)) _)

theorem Pscale_eq (x W : ℕ) :
    Pscale x W = ((x:ℝ)/W) / Bx x W * (BR x W)⁻¹^36 := by
  unfold Pscale Bx
  by_cases hW : W = 0
  · simp [hW]
  have h : (W:ℝ) ≠ 0 := by exact_mod_cast hW
  rw [div_mul_eq_div_div,div_mul_eq_div_div,div_div_eq_mul_div,div_mul_cancel₀ _ h]

theorem relative_scale (hx : 1 < x) (hW : 0 < W) :
    Pscale x W = rho * Dscale x W := by
  have hρ : rho ≠ 0 := by norm_num [rho]
  have hb := (Bx_pos hx hW).ne'
  rw [Pscale_eq,Dscale,BR]
  field_simp

theorem Pscale_pos (hx : 1 < x) (hW : 0 < W) : 0 < Pscale x W := by
  rw [Pscale_eq]
  exact mul_pos (div_pos (div_pos (by exact_mod_cast Nat.zero_lt_of_lt hx) (by positivity))
    (Bx_pos hx hW)) (pow_pos (inv_pos.mpr (BR_pos hx hW)) _)

theorem diagonal_normalized (t : Tables) (i : Owner) (hx : 1 < x) (hW : 0 < W) :
    (x:ℝ)/W * independent t x W i / Pscale x W = Bx x W / G x W * J t x W i := by
  have x₀ : (x:ℝ) ≠ 0 := (show (0:ℝ)<x by exact_mod_cast Nat.zero_lt_of_lt hx).ne'
  have w₀ : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have b₀ := (Bx_pos hx hW).ne'
  have r₀ := (BR_pos hx hW).ne'
  have g₀ := (G_pos hx W).ne'
  rw [diagonal t W i hx,Pscale_eq,J]
  field_simp

theorem tensor_prime_factor (hx : 1 < x) (hW : 0 < W) :
    (x:ℝ)/W * (BR x W)⁻¹^72 * (G x W)⁻¹^2 * (Bx x W)^37 / Pscale x W =
      rho⁻¹^36 * (Bx x W / G x W)^2 := by
  have x₀ : (x:ℝ) ≠ 0 := (show (0:ℝ)<x by exact_mod_cast Nat.zero_lt_of_lt hx).ne'
  have w₀ : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hρ : rho ≠ 0 := by norm_num [rho]
  have b₀ := (Bx_pos hx hW).ne'
  have g₀ := (G_pos hx W).ne'
  rw [Pscale_eq,BR]
  field_simp

theorem tensor_ordinary_factor (hx : 1 < x) (hW : 0 < W) :
    (x:ℝ)/W * (BR x W)⁻¹^74 * (Bx x W)^37 / Dscale x W = rho⁻¹^37 := by
  have x₀ : (x:ℝ) ≠ 0 := (show (0:ℝ)<x by exact_mod_cast Nat.zero_lt_of_lt hx).ne'
  have w₀ : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hρ : rho ≠ 0 := by norm_num [rho]
  have b₀ := (Bx_pos hx hW).ne'
  rw [Dscale,BR]
  field_simp

theorem finite_prime_comparison (t : Tables) (i : Owner) (b : ℕ) (hx : 1 < x) (hW : 0 < W) :
    actual t x W b i / Pscale x W ≤ Bx x W / G x W * J t x W i +
      |majorant t x W b i - (x:ℝ)/W * independent t x W i| / Pscale x W := by
  rw [← diagonal_normalized t i hx hW,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Pscale_pos hx hW).le
  exact (positive_comparison t b i hx).trans (by
    linarith only [le_abs_self (majorant t x W b i - (x:ℝ)/W * independent t x W i)])

theorem auxiliary_limit (t : Tables) (i : Owner) (W b : ℕ → ℕ)
    (hw : ∀ᶠ x in atTop, 0 < W x)
    (hg : Tendsto (fun x => G x (W x) / Bx x (W x)) atTop (𝓝 0.000005))
    (hj : Tendsto (fun x => J t x (W x) i) atTop (𝓝 0))
    (hc : Tendsto (fun x => |majorant t x (W x) (b x) i -
        (x:ℝ)/W x * independent t x (W x) i| / Pscale x (W x)) atTop (𝓝 0)) :
    Tendsto (fun x => actual t x (W x) (b x) i / Pscale x (W x)) atTop (𝓝 0) := by
  have gu := hg.inv₀ (by norm_num)
  simp only [inv_div] at gu
  have hu := (gu.mul hj).add hc
  rw [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 1, hw] with x hx hxW
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Pscale_pos hx hxW).le
  · filter_upwards [eventually_gt_atTop 1, hw] with x hx hxW
    exact finite_prime_comparison t i _ hx hxW

#print axioms Bx_pos
#print axioms BR_pos
#print axioms Dscale_pos
#print axioms Pscale_eq
#print axioms relative_scale
#print axioms Pscale_pos
#print axioms diagonal_normalized
#print axioms tensor_prime_factor
#print axioms tensor_ordinary_factor
#print axioms finite_prime_comparison
#print axioms auxiliary_limit
end
end PrimeGap37.Helmert.Harmonic

end

section


/-! target168_helmcert_audit.md §6 and Song–Yue 92:1823–1868.
Actual residues of the 37 shifts. Empty, retained, auxiliary, and shared
prime states are treated by the same finite formula. -/
open Finset
namespace PrimeGap37.Helmert.Local
noncomputable section
open Box (Owner)
open Harmonic (shift contrast)
variable {p : ℕ}

theorem shift_bound : ∀ i : Owner, shift i ≤ 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem shift_injective : Function.Injective shift := by
  have h : ∀ i j : Owner, shift i = shift j → i = j := by decide
  exact fun i j => h i j

def residue (p : ℕ) (i : Owner) : ZMod p := -(shift i : ZMod p)
def hit (a : ZMod p) (i : Owner) : ℝ := if a = residue p i then 1 else 0
def count (S : Finset Owner) (a : ZMod p) : ℝ := ∑ i ∈ S, hit a i
def factors (S : Finset Owner) (a : ZMod p) : ℝ :=
  ∏ i ∈ S, (1 - p * hit a i) / (p-1:ℝ)
def kernel (p : ℕ) [NeZero p] (S T : Finset Owner) : ℝ :=
  (∑ a : ZMod p, factors S a * factors T a) / p

theorem residue_injective (hp : 168 < p) : Function.Injective (residue p) := by
  intro i j h
  have he : (shift i : ZMod p) = shift j := neg_injective h
  have h₀ := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt ((shift_bound i).trans_lt hp),
    ZMod.val_natCast_of_lt ((shift_bound j).trans_lt hp)] at h₀
  exact shift_injective h₀

theorem indicator (n : ℕ) (i : Owner) :
    hit (n : ZMod p) i = (if p ∣ n+shift i then (1:ℝ) else 0) := by
  have h : (n : ZMod p) = residue p i ↔ p ∣ n+shift i := by
    rw [residue,eq_neg_iff_add_eq_zero,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
  simp [hit,h]

theorem actual (n : ℕ) (S : Finset Owner) :
    factors S (n : ZMod p) = ∏ i ∈ S, contrast p n i := by
  simp only [factors,indicator,contrast]

theorem root_count (hp : 168 < p) (S : Finset Owner) (i : Owner) :
    count S (residue p i) = if i ∈ S then 1 else 0 := by
  have he (j : Owner) : residue p i = residue p j ↔ i = j :=
    (residue_injective hp).eq_iff
  simp [count,hit,he]

theorem product (hp : 168 < p) (S : Finset Owner) (a : ZMod p) :
    factors S a = (1-p*count S a) / (p-1:ℝ)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [factors,count]
  | @insert i S hi ih =>
    have e : factors (insert i S) a = (1-p*hit a i) / (p-1:ℝ) * factors S a := by
      exact prod_insert hi
    have u : count (insert i S) a = hit a i + count S a := sum_insert hi
    rw [e,u,ih,div_mul_div_comm,card_insert_of_notMem hi,pow_succ',hit]
    by_cases h : a = residue p i
    · rw [ite_eq_left h,h,root_count hp,ite_eq_right hi]
      ring
    rw [ite_eq_right h]
    ring

variable [NeZero p]

theorem integrate (S : Finset Owner) (f : ZMod p → ℝ) :
    ∑ a : ZMod p, count S a * f a = ∑ i ∈ S, f (residue p i) := by
  simp only [count,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [hit,ite_mul]

theorem single (p : ℕ) [NeZero p] (S : Finset Owner) :
    ∑ a : ZMod p, count S a = (S.card : ℝ) := by
  simpa using integrate S (fun _ : ZMod p => (1:ℝ))

theorem collision (hp : 168 < p) (S T : Finset Owner) :
    ∑ a : ZMod p, count S a * count T a = ((S ∩ T).card : ℝ) := by
  rw [integrate S (count T)]
  simp_rw [root_count hp]
  rw [← sum_filter,filter_mem_eq_inter]
  simp

private theorem numerator (hp : 168 < p) (S T : Finset Owner) :
    ∑ a : ZMod p, (1-p*count S a)*(1-p*count T a) =
      p * (1 - S.card - T.card + (p:ℝ)*(S ∩ T).card) := by
  have e (a : ZMod p) :
      (1-p*count S a)*(1-p*count T a) =
        1 - p*count S a - p*count T a + (p:ℝ)^2*(count S a*count T a) := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,single,collision hp,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  ring

theorem kernel_formula (hp : 168 < p) (S T : Finset Owner) :
    kernel p S T = (1 - S.card - T.card + (p:ℝ)*(S ∩ T).card) /
      (p-1:ℝ)^(S.card+T.card) := by
  have hp₀ : (p:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  simp only [kernel,product hp,div_mul_div_comm,← sum_div,numerator hp,← pow_add]
  rw [div_right_comm, mul_div_cancel_left₀ _ hp₀]

#print axioms shift_bound
#print axioms shift_injective
#print axioms residue_injective
#print axioms indicator
#print axioms actual
#print axioms root_count
#print axioms product
#print axioms integrate
#print axioms single
#print axioms collision
#print axioms kernel_formula
end
end PrimeGap37.Helmert.Local

end

section


/-! target168_helmcert_audit.md §6. The full state space, including a
retained and an auxiliary occurrence of the same prime. -/
open Finset
namespace PrimeGap37.Helmert.Local
noncomputable section
open Box (Owner)
open Harmonic (Others)
abbrev State (i : Owner) := Bool × Option (Others i)
variable {i : Owner} {p : ℕ}

def positions : State i → Finset Owner
  | (false,none) => ∅
  | (true,none) => {i}
  | (false,some j) => {j.val}
  | (true,some j) => {i,j.val}

theorem aux_bit (a : State i) : i ∈ positions a ↔ a.1 = true := by
  rcases a with ⟨b,_|j⟩ <;> cases b <;> simp [positions]
  exact j.property.symm

theorem retained_bit (a : State i) (k : Others i) :
    k.val ∈ positions a ↔ a.2 = some k := by
  rcases a with ⟨b,_|j⟩ <;> cases b <;>
    simp [positions,k.property,Subtype.ext_iff,eq_comm]

theorem injective (i : Owner) : Function.Injective (@positions i) := by
  intro a b e
  have h : a.1 = true ↔ b.1 = true := by rw [← aux_bit,← aux_bit,e]
  have f (k : Others i) : a.2 = some k ↔ b.2 = some k := by rw [← retained_bit,← retained_bit,e]
  apply Prod.ext
  · exact Bool.eq_iff_iff.mpr h
  · cases ha : a.2 with
    | none =>
      cases hb : b.2 with
      | none => rfl
      | some k => exact ha.symm.trans ((f k).mpr hb)
    | some k => exact ((f k).mp ha).symm

theorem order (a : State i) : (positions a).card ≤ 2 := by
  rcases a with ⟨b,_|j⟩ <;> cases b <;> simp [positions]
  exact (card_insert_le _ _).trans (by simp)

theorem other_count (i : Owner) : Fintype.card (Others i) = 36 := by
  change Fintype.card {j : Owner // ¬ j = i} = 36
  rw [Fintype.card_subtype_compl (fun j => j = i)]
  simp [Owner]

theorem state_count (i : Owner) : Fintype.card (State i) = 74 := by
  simp [State]

def D (p : ℕ) (a b : State i) : ℝ :=
  if a = b then 1 / (p-1:ℝ)^(positions a).card else 0

theorem diagonal_sum (p : ℕ) (i : Owner) (hp : 168 < p) :
    ∑ a : State i, ∑ b, |D p a b| =
      (1 + 36 / ((p:ℝ)-1))*(1+1/((p:ℝ)-1)) := by
  have h (a : State i) :
      ∑ b, |D p a b| = 1 / |(p:ℝ)-1|^(positions a).card := by
    rw [sum_eq_single a]
    · simp [D]
    · intro b _ hb
      simp [D,hb.symm]
    · simp
  simp_rw [h]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  have hcard (j : Others i) : (positions (true,some j)).card = 2 := by
    simp [positions,j.property.symm]
  simp only [Fintype.sum_option,hcard]
  have hpos : 0 < (p:ℝ)-1 := by linarith [show (168:ℝ) < p by exact_mod_cast hp]
  simp [positions,abs_of_pos hpos]
  field_simp
  ring

private theorem off_card {S T : Finset Owner} (hs : S.card ≤ 2) (ht : T.card ≤ 2)
    (hne : S ≠ T) :
    1 ≤ S.card+T.card ∧ S.card+T.card ≤ 4 ∧ (S∩T).card ≤ 1 ∧
    ((S∩T).card = 1 → 3 ≤ S.card+T.card) := by
  have h₁ : S∩T ⊆ S := inter_subset_left
  have h₂ : S∩T ⊆ T := inter_subset_right
  have a := card_le_card h₁
  have b := card_le_card h₂
  have h : ¬(S.card ≤ (S∩T).card ∧ T.card ≤ (S∩T).card) :=
    fun q => hne ((eq_of_subset_of_card_le h₁ q.1).symm.trans (eq_of_subset_of_card_le h₂ q.2))
  omega

private theorem unequal (u : ℝ) (hu : 168 < u) {S T : Finset Owner} (hs : S.card ≤ 2)
    (ht : T.card ≤ 2) (hne : S ≠ T) :
    |((1:ℝ) - S.card - T.card + u*(S ∩ T).card) / (u-1)^(S.card+T.card)| ≤
      8/(u-1)^2 := by
  obtain ⟨lo,hi,hc,h₃⟩ := off_card hs ht hne
  have a : 1 ≤ u-1 := by linarith
  have b : 0 < u-1 := by linarith
  have m : (1:ℝ) ≤ (S.card:ℝ)+T.card := by exact_mod_cast lo
  have n : (S.card:ℝ)+T.card ≤ 4 := by exact_mod_cast hi
  rw [abs_div,abs_of_pos (pow_pos b _)]
  by_cases hd : (S∩T).card = 0
  · rw [hd,Nat.cast_zero,mul_zero,add_zero]
    by_cases h1 : S.card + T.card = 1
    · have h2 : (S.card:ℝ)+T.card = 1 := by exact_mod_cast h1
      rw [show (1:ℝ)-S.card-T.card = 0 by linarith,abs_zero,zero_div]
      positivity
    exact div_le_div₀ (by norm_num) (abs_le.mpr ⟨by linarith,by linarith⟩)
      (by positivity) (pow_le_pow_right₀ a (by omega))
  · have he : (S∩T).card = 1 := by omega
    rw [he,Nat.cast_one,mul_one]
    have h : |(1:ℝ)-S.card-T.card+u| ≤ 8*(u-1) :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    refine (div_le_div₀ (by positivity) h (by positivity)
      (pow_le_pow_right₀ a (h₃ he))).trans ?_
    exact le_of_eq (by field_simp)

private theorem equal (u : ℝ) (hu : 168 < u) {S : Finset Owner} (hs : S.card ≤ 2) :
    |((1:ℝ)-S.card-S.card+u*(S∩S).card)/(u-1)^(S.card+S.card) -
       1/(u-1)^S.card| ≤ 8/(u-1)^2 := by
  have b : 0 < u-1 := by linarith
  rw [inter_self]
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hc with h|h|h
  · simp only [h]; norm_num; positivity
  · rw [h]
    apply abs_le.mpr
    constructor <;> norm_num <;> field_simp <;> linarith
  · rw [h]
    apply abs_le.mpr
    constructor <;> norm_num <;> field_simp <;> nlinarith [sq_nonneg (u-168)]

variable [NeZero p]

theorem entry (hp : 168 < p) (a b : State i) :
    |kernel p (positions a) (positions b) - D p a b| ≤ 32/(p:ℝ)^2 := by
  have hu : (168:ℝ) < p := by exact_mod_cast hp
  have hh : 0 < (p:ℝ)-1 := by linarith
  have hp0 : (0:ℝ) < p := by linarith
  have he : 8/((p:ℝ)-1)^2 ≤ 32/(p:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((p:ℝ)-168)]
  rw [kernel_formula hp,D]
  refine le_trans ?_ he
  split_ifs with h
  · subst b
    exact equal _ hu (order a)
  · rw [sub_zero]
    exact unequal _ hu (order a) (order b) (fun e => h (injective i e))

theorem total_error (hp : 168 < p) (i : Owner) :
    ∑ a : State i, ∑ b, |kernel p (positions a) (positions b) - D p a b| ≤
      128 * 37^2 / (p:ℝ)^2 := by
  refine le_trans (b:=∑ _ : State i, ∑ _ : State i, (32:ℝ)/(p:ℝ)^2)
    (sum_le_sum fun a _ => sum_le_sum fun b _ => entry hp a b) ?_
  simp only [sum_const,card_univ,state_count,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

#print axioms aux_bit
#print axioms retained_bit
#print axioms injective
#print axioms order
#print axioms other_count
#print axioms state_count
#print axioms diagonal_sum
#print axioms entry
#print axioms total_error
end
end PrimeGap37.Helmert.Local

end

section



/-! target168_helmcert_audit.md §7.1. Apply the general tensor lemma from
PrimeGaps186:179181 to the actual states and shifts of the new 37-axis term. -/
open Finset Filter PrimeGap186
open scoped Topology
namespace PrimeGap37.Helmert.Local
noncomputable section
open Box (Owner)
def primes (x W : ℕ) : Finset ℕ := fragmentPrimes W x 1
abbrev Index (x W : ℕ) := ↥(primes x W)
abbrev Config (x W : ℕ) (i : Owner) := Index x W → State i
variable {x W : ℕ} {i : Owner}

theorem is_prime (p : Index x W) : Nat.Prime p.val :=
  Nat.prime_of_mem_primesLE (mem_filter.mp p.property).1

theorem not_dvd (p : Index x W) : ¬p.val ∣ W := (mem_filter.mp p.property).2

instance (p : Index x W) : NeZero p.val := ⟨(is_prime p).ne_zero⟩

def K (p : Index x W) (a b : State i) : ℝ :=
  kernel p.val (positions a) (positions b)

def actualKernel (a b : Config x W i) : ℝ := ∏ p, K p (a p) (b p)
def principal (a b : Config x W i) : ℝ := ∏ p, D p.val (a p) (b p)
def localScale (p : ℕ) : ℝ := 1+1/((p:ℝ)-1)
def overlapError (x W : ℕ) : ℝ :=
  Real.exp (128*37^2 * ∑ p ∈ primes x W, 1/(p:ℝ)^2) - 1

theorem scale_product (x W : ℕ) :
    (∏ p : Index x W, localScale p.val) = harmonicFragmentMass W x 1 := by
  have h : ∀ p ∈ primes x W, Nat.Prime p := fun p hp => is_prime ⟨p,hp⟩
  rw [Finset.prod_coe_sort]
  simpa only [localScale,primes,Finset.prod_const_one,mul_one,harmonicFragmentMass] using
    (reciprocal_totient_prime_factor_product (primes x W) h (fun _ => 1)).symm

theorem d_pos (p : Index x W) (a b : State i) : 0 ≤ D p.val a b := by
  have h : (1:ℝ) < p.val := by exact_mod_cast (is_prime p).one_lt
  have : 0 < (p.val:ℝ)-1 := by linarith
  unfold D
  split_ifs <;> positivity

theorem d_sum (p : Index x W) (i : Owner) (hp : 168 < p.val) :
    ∑ a : State i, ∑ b, D p.val a b =
      (1+36/((p.val:ℝ)-1))*localScale p.val := by
  simpa only [abs_of_nonneg (d_pos p _ _),localScale] using diagonal_sum p.val i hp

theorem d_range (p : Index x W) (i : Owner) (hp : 168 < p.val) :
    1 ≤ ∑ a : State i, ∑ b, D p.val a b ∧
    ∑ a : State i, ∑ b, D p.val a b ≤ (localScale p.val)^37 := by
  have h : (1:ℝ) < p.val := by exact_mod_cast (is_prime p).one_lt
  have : 0 < (p.val:ℝ)-1 := by linarith
  rw [d_sum p i hp,show 37 = 36 + 1 by rfl,pow_succ]
  constructor
  · exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  · refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ 1+1/((p.val:ℝ)-1) by positivity)
    have H := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/((p.val:ℝ)-1) by
      exact (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) 36
    norm_num [localScale] at H ⊢
    convert H using 1
    ring

theorem tensor (i : Owner) (hp : ∀ p : Index x W, 168 < p.val) :
    (∑ a : Config x W i, ∑ b, |actualKernel a b - principal a b|) ≤
      (harmonicFragmentMass W x 1)^37 * overlapError x W := by
  let e : Index x W → ℝ := fun p => 128 * 37^2 / (p.val:ℝ)^2
  have he (p) : 0 ≤ e p := by unfold e; positivity
  have hc : Real.exp (∑ p, e p) - 1 = overlapError x W := by
    unfold overlapError
    rw [← Finset.sum_coe_sort (primes x W) (fun p : ℕ => 1/(p:ℝ)^2),Finset.mul_sum]
    simp only [e,div_eq_mul_inv,one_mul]
  have h₀ : 0 ≤ Real.exp (∑ p, e p) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (sum_nonneg fun p _ => he p))
  refine (auxiliary_tensor_perturbation (@K x W i)
    (fun p : Index x W => @D i p.val) e (fun p a b => d_pos p a b) he
    (fun p => (d_range p i (hp p)).1) (fun p => total_error (hp p) i)).trans ?_
  rw [← hc,← scale_product,← Finset.prod_pow]
  exact mul_le_mul_of_nonneg_right (prod_le_prod₀
    (fun p _ => zero_le_one.trans (d_range p i (hp p)).1)
    (fun p _ => (d_range p i (hp p)).2)) h₀

theorem overlapError_zero (H : Finset ℕ) :
    Tendsto (fun x : ℕ => overlapError x (presievingModulus H x)) atTop (𝓝 0) := by
  have h := (presieved_prime_square_tail_tendsto H).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have g : Tendsto (fun x : ℕ =>
      ∑ p ∈ primes x (presievingModulus H x), 1/(p:ℝ)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sum_nonneg fun _ _ => by positivity)
      (fun x => fragmentPrimes_sum_inv_sq_le_presieved_prime_tail H x x 1) h
  simpa only [overlapError,mul_zero,Real.exp_zero,sub_self] using
    ((g.const_mul (128*37^2)).rexp.sub_const 1)

#print axioms PrimeGap186.auxiliary_tensor_perturbation
#print axioms PrimeGap186.presieved_prime_square_tail_tendsto
#print axioms is_prime
#print axioms not_dvd
#print axioms scale_product
#print axioms d_pos
#print axioms d_sum
#print axioms d_range
#print axioms tensor
#print axioms overlapError_zero
end
end PrimeGap37.Helmert.Local

end
