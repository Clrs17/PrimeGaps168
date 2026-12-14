import Target168GateAuditPhysical
section



/-! target168_gateaudit_ordinary.md §8. Encode both the genuine mother
and each of the three augmented legs in the existing 74 local states.
The detected integer and the remaining product may share primes. -/
open Finset
open scoped Classical
namespace PrimeGap37.GateAuditCRT
open PrimeGap37.Helmert
open Box (Owner)
open Local (Index Config positions principal)
open Harmonic (ownerRoot product Roots Others Axis Ret remove restore retProduct)
open GateAuditSource (phi)
open GateAuditOrdinary (Trial Arm mother eraseValue G indices cell)
open GateAuditRestore (select)
noncomputable section
variable {x w : ℕ} {i : Owner}

inductive Leg where
  | original
  | augmented (j : ℕ) (check : Bool) (a : Arm)

def allowed : Leg → Prop
  | .original => True
  | .augmented j _ a => a = .terminal → j ≤ 26248

def coeff (t : Trial) (i : Owner) (w : ℕ) (r : Roots x) : Leg → ℝ
  | .original => mother t w r
  | .augmented j check a =>
    if ownerRoot (r i) ∈ indices x w a ∧ select j check (remove i r) then
      Harmonic.BR x w / G x w a * eraseValue t w i (remove i r)
    else 0

def fits (i : Owner) (w : ℕ) (r : Roots x) : Prop :=
  (∀ j, Squarefree (ownerRoot (r j)) ∧ Nat.Coprime (ownerRoot (r j)) w) ∧
  Squarefree (retProduct (remove i r)) ∧
  (product r : ℝ) ≤ (x:ℝ)^(0.499995:ℝ)

abbrev Entry (i : Owner) (x w : ℕ) := {r : Roots x // fits i w r}

theorem split_root (i : Owner) (r : Roots x) : restore i (r i) (remove i r) = r :=
  (Equiv.funSplitAt i (Axis x)).symm_apply_apply r

theorem split_prod (i : Owner) (r : Roots x) :
    product r = ownerRoot (r i) * retProduct (remove i r) := by
  simpa only [split_root] using Harmonic.restore_product i (r i) (remove i r)

theorem mother_fits (t : Trial) (i : Owner) (hx : 1 < x) {r : Roots x}
    (hn : mother t w r ≠ 0) : fits i w r := by
  have hp := (GateAuditOrdinary.legal_of_nonzero hn).1
  refine ⟨fun j => ⟨Harmonic.squarefree_axis w r hp j,
    Nat.coprime_fintype_prod_left_iff.mp hp.2 j⟩,
    hp.1.squarefree_of_dvd (by rw [split_prod i]; exact dvd_mul_left _ _),?_⟩
  have h1 : (1:ℝ) < x := by exact_mod_cast hx
  have h0 : (0:ℝ) < x := by linarith
  have ha (j : Owner) : (0:ℝ) < ownerRoot (r j) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hr : (0:ℝ) < product r := by
    rw [product,Nat.cast_prod]
    exact prod_pos fun j _ => ha j
  have ht := GateAuditOrdinary.total_support t r hn
  rw [←Real.log_le_log_iff hr (by positivity),Real.log_rpow h0,product,Nat.cast_prod,
    Real.log_prod (fun j _ => (ha j).ne')]
  unfold GateAuditOrdinary.physical at ht
  rw [←sum_div] at ht
  exact (div_le_iff₀ (Real.log_pos h1)).mp (ht.le.trans (by norm_num))

theorem augmented_fits (t : Trial) (i : Owner) (hx : 1 < x) (r : Roots x)
    {j : ℕ} {check : Bool} {a : Arm} (ha : a = .terminal → j ≤ 26248)
    (hn : coeff t i w r (.augmented j check a) ≠ 0) : fits i w r := by
  rw [coeff] at hn
  split_ifs at hn with h
  · have he := right_ne_zero_of_mul hn
    have hs : ∃ d : Axis x, mother t w (restore i d (remove i r)) ≠ 0 := by
      by_contra! hz
      exact he (by simp [eraseValue,hz])
    obtain ⟨d,hd⟩ := hs
    have hr := mother_fits t i hx hd
    rw [fits,Harmonic.remove_restore] at hr
    refine ⟨fun k => ?_,hr.2.1,?_⟩
    · by_cases heq : k = i
      · subst k
        exact (GateAuditOrdinary.indices_iff.mp h.1).2
      have hk := hr.1 k
      have hkr : restore i d (remove i r) k = r k :=
        congrFun (Harmonic.remove_restore i d (remove i r)) ⟨k,heq⟩
      rwa [hkr] at hk
    · rw [split_prod i,Nat.cast_mul,mul_comm]
      exact (GateAuditOrdinary.leg_support t i _ hx he
        (fun hit => h.2.1.le.trans (ha hit)) h.1).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx.le) (by norm_num))
  exact (hn rfl).elim

theorem coeff_fits (t : Trial) (i : Owner) (hx : 1 < x) {r : Roots x} {l : Leg}
    (hl : allowed l) (hn : coeff t i w r l ≠ 0) : fits i w r := by
  cases l with
  | original => exact mother_fits t i hx hn
  | augmented j k a => exact augmented_fits t i hx r hl hn

theorem unique_retained (u : Entry i x w) (p : Index x w) {j k : Others i}
    (hj : p.val ∣ ownerRoot (u.val j.val)) (hk : p.val ∣ ownerRoot (u.val k.val)) : j = k := by
  by_contra h
  have hd : p.val*p.val ∣ retProduct (remove i u.val) := by
    rw [retProduct,←mul_prod_erase _ _ (mem_univ j)]
    exact mul_dvd_mul hj (hk.trans (dvd_prod_of_mem (fun l => ownerRoot (remove i u.val l))
      (mem_erase.mpr ⟨Ne.symm h,mem_univ k⟩)))
  exact (Local.is_prime p).ne_one (Nat.isUnit_iff.mp (u.property.2.1 p.val hd))

def code (u : Entry i x w) : Config x w i := fun p =>
  (decide (p.val ∣ ownerRoot (u.val i)),
    if e : ∃ j : Others i, p.val ∣ ownerRoot (u.val j.val) then some e.choose else none)

theorem code_iff (u : Entry i x w) (p : Index x w) (j : Owner) :
    j ∈ positions (code u p) ↔ p.val ∣ ownerRoot (u.val j) := by
  by_cases hj : j = i
  · subst j
    rw [Local.aux_bit,code]
    exact decide_eq_true_iff
  let k : Others i := ⟨j,hj⟩
  rw [Local.retained_bit (code u p) k]
  dsimp only [code]
  split_ifs with h
  · constructor
    · intro e
      change p.val ∣ ownerRoot (u.val k.val)
      rw [←Option.some.inj e]
      exact h.choose_spec
    · intro h₁
      exact congrArg some (unique_retained u p h.choose_spec (k:=k) h₁)
  · exact iff_of_false (by simp) (not_exists.mp h k)

theorem recover (u : Entry i x w) (k : Owner) :
    ∏ p : Index x w, (if k ∈ positions (code u p) then p.val else 1) =
      ownerRoot (u.val k) := by
  obtain ⟨hs,hc⟩ := u.property.1 k
  have eq (p : Index x w) : (if k ∈ positions (code u p) then p.val else 1) =
      if p.val ∣ ownerRoot (u.val k) then p.val else 1 :=
    if_congr (code_iff u p k) rfl rfl
  simp_rw [eq]
  exact (Period.select (Harmonic.owner_bound _) hs hc id).trans
    (Nat.prod_primeFactors_of_squarefree hs)

theorem injective (i : Owner) (x w : ℕ) : Function.Injective (@code x w i) := by
  intro u v e
  refine Subtype.ext (funext fun k => Mass.owner_inj x ?_)
  rw [←recover u k,←recover v k,e]

theorem factors (u : Entry i x w) {M : Type*} [CommMonoid M] (f : ℕ → Owner → M) :
    ∏ p : Index x w, ∏ j ∈ positions (code u p), f p.val j =
      ∏ k : Owner, ∏ p ∈ (ownerRoot (u.val k)).primeFactors, f p k := by
  have hs (p : Index x w) :
      ∏ j ∈ positions (code u p), f p.val j =
        ∏ k : Owner, if p.val ∣ ownerRoot (u.val k) then f p.val k else 1 := by
    rw [←prod_filter]
    exact prod_congr (Finset.ext fun j => by simp [code_iff]) (fun _ _ => rfl)
  simp_rw [hs]
  rw [prod_comm]
  exact prod_congr rfl fun k _ => Period.select (Harmonic.owner_bound _) (u.property.1 k).1
    (u.property.1 k).2 (fun p => f p k)

theorem pointwise (u : Entry i x w) (n : ℕ) :
    Period.value (code u) n = Harmonic.full n u.val := by
  simp only [Period.value,Local.actual]
  exact factors u (fun p j => Harmonic.contrast p n j)

theorem totients (u : Entry i x w) :
    ∏ p : Index x w, ∏ _j ∈ positions (code u p), ((p.val:ℝ)-1) = phi u.val := by
  refine (factors u (fun p _ => ((p:ℝ)-1))).trans ?_
  exact prod_congr rfl fun k _ => (Harmonic.totient_factor (u.property.1 k).1).symm

theorem on_diagonal (u : Entry i x w) :
    principal (code u) (code u) = 1 / phi u.val := by
  rw [principal,←totients u,one_div,←prod_inv_distrib]
  exact prod_congr rfl fun p _ => by simp only [Local.D,ite_true,Finset.prod_const,one_div]

theorem off_diagonal {u v : Entry i x w} (hne : u ≠ v) :
    principal (code u) (code v) = 0 := by
  have he : ∃ p, code u p ≠ code v p := by
    by_contra! h
    exact hne (injective i x w (funext h))
  obtain ⟨p,hp⟩ := he
  exact prod_eq_zero (mem_univ p) (by simp [Local.D,hp])

#print axioms split_root
#print axioms split_prod
#print axioms mother_fits
#print axioms augmented_fits
#print axioms coeff_fits
#print axioms unique_retained
#print axioms code_iff
#print axioms recover
#print axioms injective
#print axioms factors
#print axioms pointwise
#print axioms totients
#print axioms on_diagonal
#print axioms off_diagonal
end
end PrimeGap37.GateAuditCRT

end
section


/-! target168_gateaudit_ordinary.md §8. Actual uniform bounds from the finite
stencil, the original harmonic product and the three sharp normalizers.
The auxiliary prime is allowed to share a factor with a retained root. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCRT
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (ownerRoot Roots Axis Ret restore BR Bx)
open Mass (fullMass Q W)
open GateAuditSource (phi)
open GateAuditOrdinary (Trial Arm mother eraseValue G indices cell radius)
noncomputable section
variable {x w : ℕ} {i : Owner}

theorem mother_uniform (t : Trial) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x w, ∀ r : Roots x, |mother t w r| ≤ C := by
  obtain ⟨C,hc,h⟩ := (GateAuditLaw.finite_spectrum t).isBounded.exists_pos_norm_le
  refine ⟨C,hc.le,fun x w r => ?_⟩
  rw [←Real.norm_eq_abs]
  apply h
  unfold mother
  split_ifs with hl
  · let v : Owner → Fin 1422 := fun l => ⟨GateAuditOrdinary.idx (r l), Nat.lt_succ_of_le
      ((single_le_sum (f:=fun k => GateAuditOrdinary.idx (r k))
        (fun _ _ => Nat.zero_le _) (mem_univ l)).trans hl.2.1)⟩
    exact Set.mem_insert_iff.mpr (Or.inr ⟨v,rfl⟩)
  exact Set.mem_insert _ _

theorem erasure_bound (t : Trial) (i : Owner) (hx : 1 < x) (hw : 0 < w)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ r : Roots x, |mother t w r| ≤ C)
    (s : Ret i x) :
    |eraseValue t w i s| ≤ (BR x w)⁻¹ * (C*fullMass x w) := by
  let f := fun a : Axis x => mother t w (restore i a s)
  let S := univ.filter (fun a => f a ≠ 0)
  have hS : S.image ownerRoot ⊆ Q x w := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    simpa only [Harmonic.restore_value] using
      Mass.permitted_Q hx _ (GateAuditOrdinary.legal_of_nonzero (mem_filter.mp ha).2).1 i
  have hm : (∑ a : Axis x, |f a / (ownerRoot a).totient|) ≤ C*fullMass x w := by
    rw [Period.mass_eq,mul_sum,←sum_subset (filter_subset (fun a => f a ≠ 0) univ)
      (fun a _ ha => by
        have he : f a = 0 := by simpa using ha
        rw [he,zero_div,abs_zero])]
    refine sum_le_sum_of_injOn ownerRoot (Mass.owner_inj x).injOn hS
      (fun a _ => ?_) (fun _ _ _ => by positivity)
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (ownerRoot a).totient :
      (0:ℝ) ≤ (ownerRoot a).totient),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hf _) (by positivity)
  rw [eraseValue,abs_mul,abs_of_pos (inv_pos.mpr (Harmonic.BR_pos hx hw))]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hm)
    (inv_pos.mpr (Harmonic.BR_pos hx hw)).le

theorem augmented_bound (t : Trial) (i : Owner) (hx : 1 < x) (hw : 0 < w)
    (j : ℕ) (check : Bool) (a : Arm)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ r : Roots x, |mother t w r| ≤ C)
    (r : Roots x) :
    |coeff t i w r (.augmented j check a)| ≤
      C * (fullMass x w / Bx x w) / (G x w a / Bx x w) := by
  have hB := Harmonic.BR_pos hx hw
  have hb := Harmonic.Bx_pos hx hw
  have hg := GateAuditOrdinary.G_pos hx w a
  have hm : 0 ≤ fullMass x w := by
    rw [Period.mass_eq]
    exact sum_nonneg fun _ _ => by positivity
  rw [coeff]
  split_ifs
  · rw [abs_mul,abs_of_pos (div_pos hB hg)]
    refine (mul_le_mul_of_nonneg_left (erasure_bound t i hx hw hc hf _)
      (div_pos hB hg).le).trans ?_
    exact le_of_eq (by field_simp)
  rw [abs_zero]
  positivity

theorem eventually_bound (t : Trial) (i : Owner) (l : Leg) (K : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop, ∀ r : Roots x, |coeff t i (W K x) r l| ≤ C := by
  obtain ⟨C,hc,h⟩ := mother_uniform t
  cases l with
  | original => exact ⟨C,hc,.of_forall fun x r => h x _ r⟩
  | augmented j check a =>
    have hr : 0 < radius a := by cases a <;> norm_num [radius]
    let L := C * Real.exp Real.eulerMascheroniConstant / radius a
    have hl : 0 ≤ L := by unfold L; positivity
    have ht := ((Mass.mass_limit K).const_mul C).div (GateAuditBand.sharp K a) hr.ne'
    refine ⟨L+1,by positivity,?_⟩
    filter_upwards [eventually_gt_atTop 1,ht.eventually (gt_mem_nhds
      (show C * Real.exp Real.eulerMascheroniConstant / radius a < L+1 from lt_add_one L))]
      with x hx hu
    exact fun r => (augmented_bound t i hx (Mass.W_positive K x) j check a hc (h x _) r).trans hu.le

theorem both_bound (t : Trial) (i : Owner) (l l' : Leg) (K : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop,
      (∀ r : Roots x, |coeff t i (W K x) r l| ≤ C) ∧
      (∀ r : Roots x, |coeff t i (W K x) r l'| ≤ C) := by
  obtain ⟨C,hc,h⟩ := eventually_bound t i l K
  obtain ⟨D,hd,g⟩ := eventually_bound t i l' K
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [h,g] with x hx gx
  exact ⟨fun r => (hx r).trans (le_add_of_nonneg_right hd),
    fun r => (gx r).trans (le_add_of_nonneg_left hc)⟩

theorem supported (u : Entry i x w) :
    1 ≤ (x:ℝ)^(0.499995:ℝ) * (phi u.val)⁻¹ := by
  rw [←div_eq_mul_inv,one_le_div₀ (show 0 < phi u.val from Ordinary.phi_pos _)]
  exact (Ordinary.phi_le _).trans u.property.2.2

theorem active_mass (i : Owner) (w : ℕ) (hx : 1 < x) :
    (∑ u : Entry i x w, (phi u.val)⁻¹) ≤ (fullMass x w)^37 := by
  let e := fun u : Entry i x w => fun j : Owner =>
    (⟨ownerRoot (u.val j),(Mass.Q_small hx (Harmonic.owner_bound _)).mpr (u.property.1 j)⟩ :
      ↥(Q x w))
  have hi : Function.Injective e := by
    intro a b h
    exact Subtype.ext (funext fun j => Mass.owner_inj x (congrArg Subtype.val (congrFun h j)))
  have hsum :
      (∑ v : Owner → ↥(Q x w), ∏ j, ((v j).val.totient:ℝ)⁻¹) = (fullMass x w)^37 := by
    rw [←Fintype.prod_sum (fun _ : Owner => fun a : ↥(Q x w) => (a.val.totient:ℝ)⁻¹)]
    simp only [prod_const,card_univ,Fintype.card_fin,Period.mass_eq,
      Finset.sum_coe_sort (Q x w) (fun a : ℕ => (a.totient:ℝ)⁻¹)]
  rw [←hsum]
  refine sum_le_sum_of_injOn e hi.injOn (subset_univ _) (fun u _ => ?_)
    (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
  rw [prod_inv_distrib]
  exact le_rfl

theorem entry_count (i : Owner) (w : ℕ) (hx : 1 < x) :
    (∑ _ : Entry i x w, (1:ℝ)) ≤ (x:ℝ)^(0.499995:ℝ) * (fullMass x w)^37 := by
  refine le_trans (sum_le_sum fun u _ => supported u) ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (active_mass i w hx) (by positivity)

def weight (t : Trial) (l : Leg) (u : Entry i x w) : ℝ := (BR x w)⁻¹^37 * coeff t i w u.val l
def normOne (t : Trial) (i : Owner) (l : Leg) (x w : ℕ) : ℝ := ∑ u : Entry i x w, |weight t l u|

theorem weight_bound (t : Trial) (l : Leg) (hx : 1 < x) (hw : 0 < w) {C : ℝ}
    (hf : ∀ r : Roots x, |coeff t i w r l| ≤ C) (u : Entry i x w) :
    |weight t l u| ≤ (BR x w)⁻¹^37 * C := by
  have hB := Harmonic.BR_pos hx hw
  rw [weight,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hf _) (by positivity)

theorem normOne_bound (t : Trial) (i : Owner) (l : Leg) (hx : 1 < x) (hw : 0 < w)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ r : Roots x, |coeff t i w r l| ≤ C) :
    normOne t i l x w ≤ (x:ℝ)^(0.499995:ℝ) * C * (fullMass x w / BR x w)^37 := by
  have hB := Harmonic.BR_pos hx hw
  let A := (BR x w)⁻¹^37 * C
  calc
    normOne t i l x w ≤ ∑ _ : Entry i x w, 1*A :=
      sum_le_sum fun u _ => by rw [one_mul]; exact weight_bound t l hx hw hf u
    _ ≤ (x:ℝ)^(0.499995:ℝ) * (fullMass x w)^37 * A := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (entry_count i w hx) (by unfold A; positivity)
    _ = _ := by
      unfold A
      field_simp

#print axioms mother_uniform
#print axioms erasure_bound
#print axioms augmented_bound
#print axioms eventually_bound
#print axioms both_bound
#print axioms supported
#print axioms active_mass
#print axioms entry_count
#print axioms weight_bound
#print axioms normOne_bound
end
end PrimeGap37.GateAuditCRT

end
section


/-! target168_gateaudit_ordinary.md §8. The bilinear finite comparison.
The true arithmetic interval, CRT mean and full independent diagonal are
separate sums. The wheel residue is arbitrary. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCRT
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (Roots BR Dscale wheel)
open Local (Index Config actualKernel principal overlapError)
open Mass (fullMass)
open GateAuditSource (phi)
open GateAuditOrdinary (Trial)
noncomputable section
variable {x w : ℕ} {i : Owner}

def eval (t : Trial) (i : Owner) (l : Leg) (x w n : ℕ) : ℝ :=
  (BR x w)⁻¹^37 * ∑ r : Roots x, coeff t i w r l * Harmonic.full n r

def actual (t : Trial) (i : Owner) (l l' : Leg) (x w b : ℕ) : ℝ :=
  ∑ n ∈ wheel x w b, eval t i l x w n * eval t i l' x w n

def period (t : Trial) (i : Owner) (l l' : Leg) (x w : ℕ) : ℝ :=
  ∑ u : Entry i x w, ∑ v : Entry i x w,
    weight t l u * weight t l' v * actualKernel (code u) (code v)

def main (t : Trial) (i : Owner) (l l' : Leg) (x w : ℕ) : ℝ :=
  ∑ u : Entry i x w, ∑ v : Entry i x w,
    weight t l u * weight t l' v * principal (code u) (code v)

def diagonal (t : Trial) (i : Owner) (l l' : Leg) (x w : ℕ) : ℝ :=
  (BR x w)⁻¹^37 * ∑ r : Roots x, coeff t i w r l * coeff t i w r l' / phi r

theorem entry_sum (i : Owner) (w : ℕ) (f : Roots x → ℝ) (hf : ∀ r, f r ≠ 0 → fits i w r) :
    ∑ u : Entry i x w, f u.val = ∑ r : Roots x, f r := by
  refine sum_bij_ne_zero (fun u _ _ => u.val) (fun _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ e => Subtype.ext e) ?_ (fun _ _ _ => rfl)
  intro r _ h
  exact ⟨⟨r,hf r h⟩,mem_univ _,h,rfl⟩

theorem expansion (t : Trial) (i : Owner) {l : Leg} (hl : allowed l)
    (hx : 1 < x) (w n : ℕ) :
    eval t i l x w n = ∑ u : Entry i x w, weight t l u * Period.value (code u) n := by
  rw [eval,←entry_sum i w (fun r : Roots x => coeff t i w r l * Harmonic.full n r)
    (fun _ hn => coeff_fits t i hx hl (left_ne_zero_of_mul hn)),mul_sum]
  exact sum_congr rfl fun u _ => by rw [pointwise,weight,mul_assoc]

theorem actual_expansion (t : Trial) (i : Owner) {l l' : Leg} (hl : allowed l)
    (hl' : allowed l') (hx : 1 < x) (w b : ℕ) :
    actual t i l l' x w b =
      ∑ u : Entry i x w, ∑ v : Entry i x w,
        weight t l u * weight t l' v *
        ∑ n ∈ wheel x w b, Period.value (code u) n * Period.value (code v) n := by
  simp only [actual,expansion t i hl hx,expansion t i hl' hx,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  ring

theorem main_eq (t : Trial) (i : Owner) {l : Leg} (hl : allowed l) (l' : Leg)
    (hx : 1 < x) (w : ℕ) :
    main t i l l' x w = (BR x w)⁻¹^37 * diagonal t i l l' x w := by
  rw [main,diagonal,←entry_sum i w
    (fun r : Roots x => coeff t i w r l * coeff t i w r l' / phi r)
    (fun _ hn => coeff_fits t i hx hl (fun he => hn (by rw [he,zero_mul,zero_div]))),
    mul_sum,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single u]
  · rw [on_diagonal,weight,weight]
    ring
  · exact fun v _ hv => by rw [off_diagonal hv.symm,mul_zero]
  · simp

theorem main_normalized (t : Trial) (i : Owner) {l : Leg} (hl : allowed l) (l' : Leg)
    (hx : 1 < x) (hw : 0 < w) :
    (x:ℝ)/w * main t i l l' x w / Dscale x w = diagonal t i l l' x w := by
  rw [main_eq t i hl l' hx,←mul_assoc]
  exact mul_div_cancel_left₀ _ (Harmonic.Dscale_pos hx hw).ne'

theorem interval_bound (t : Trial) (i : Owner) {l l' : Leg} (hl : allowed l)
    (hl' : allowed l') (hx : 1 < x) (hw : 0 < w)
    (hp : ∀ p : Index x w, 168 < p.val) (b : ℕ) :
    |actual t i l l' x w b - (x:ℝ)/w * period t i l l' x w| ≤
      normOne t i l x w * normOne t i l' x w * (fullMass x w)^8 := by
  rw [actual_expansion t i hl hl' hx,period,normOne,normOne,sum_mul_sum]
  simp only [mul_sum,sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [←mul_sum,mul_left_comm ((x:ℝ)/w),←mul_sub,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (Interval.value_bound (code u) (code v) hw hp b)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem active_error (i : Owner) (x w : ℕ) :
    (∑ u : Entry i x w, ∑ v : Entry i x w, Period.variation (code u) (code v)) ≤
      ∑ a : Config x w i, ∑ b, Period.variation a b := by
  have hi := injective i x w
  refine sum_le_sum_of_injOn code hi.injOn (subset_univ _) (fun u _ => ?_) (fun a _ _ => ?_)
  · exact sum_le_sum_of_injOn code hi.injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => abs_nonneg _)
  · exact sum_nonneg fun _ _ => abs_nonneg _

theorem period_bound (t : Trial) (i : Owner) (l l' : Leg) (hx : 1 < x) (hw : 0 < w)
    (hp : ∀ p : Index x w, 168 < p.val) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ r : Roots x, |coeff t i w r l| ≤ C)
    (hf' : ∀ r : Roots x, |coeff t i w r l'| ≤ C) :
    |period t i l l' x w - main t i l l' x w| ≤
      ((BR x w)⁻¹^37 * C)^2 * ((fullMass x w)^37 * overlapError x w) := by
  have hB := Harmonic.BR_pos hx hw
  rw [period,main]
  simp_rw [←sum_sub_distrib,←mul_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((active_error i x w).trans (Local.tensor i hp)) (sq_nonneg _))
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul,abs_mul,pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (weight_bound t l hx hw hf u) (weight_bound t l' hx hw hf' v)
      (abs_nonneg _) (by positivity)) (abs_nonneg _)

#print axioms entry_sum
#print axioms expansion
#print axioms actual_expansion
#print axioms main_eq
#print axioms main_normalized
#print axioms interval_bound
#print axioms active_error
#print axioms period_bound
end
end PrimeGap37.GateAuditCRT

end
section


/-! target168_gateaudit_ordinary.md §8. The ordinary CRT comparison in the
original scale, using the existing 186-based interval and tensor envelopes. -/
open Filter Finset
open scoped Classical Topology
namespace PrimeGap37.GateAuditCRT
open PrimeGap37.Helmert
open Box (Owner)
open Bridge (rho)
open Harmonic (Roots BR Bx Dscale Pscale wheel)
open Local (Index)
open Mass (fullMass W)
open GateAuditSource (ordinary)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial sieve)
noncomputable section
variable {x w m : ℕ} {i : Owner}

theorem interval_le (t : Trial) (i : Owner) {l l' : Leg} (hl : allowed l)
    (hl' : allowed l') (b : ℕ) (hx : 1 < x) (hw : 0 < w)
    (hw' : (w:ℝ) ≤ Real.log x) (hp : ∀ p : Index x w, 168 < p.val)
    {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ r : Roots x, |coeff t i w r l| ≤ C)
    (hf' : ∀ r : Roots x, |coeff t i w r l'| ≤ C) :
    |actual t i l l' x w b - (x:ℝ)/w * period t i l l' x w| / Dscale x w ≤
      rho * Interval.envelope x w C := by
  have hn : 0 ≤ normOne t i l' x w := sum_nonneg fun _ _ => abs_nonneg _
  have hm : 0 ≤ normOne t i l x w := sum_nonneg fun _ _ => abs_nonneg _
  have h₁ := (interval_bound t i hl hl' hx hw hp b).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (normOne_bound t i l hx hw hc hf)
      (normOne_bound t i l' hx hw hc hf') hn (hm.trans (normOne_bound t i l hx hw hc hf)))
      (by positivity))
  rw [←sq] at h₁
  have hρ := Mass.rho_positive
  have ee (a : ℝ) : a / Dscale x w = rho * (a / Pscale x w) := by
    rw [Harmonic.relative_scale hx hw,div_mul_eq_div_div_swap,mul_div_cancel₀ _ hρ.ne']
  rw [ee]
  refine mul_le_mul_of_nonneg_left (le_trans
    (div_le_div_of_nonneg_right h₁ (Harmonic.Pscale_pos hx hw).le) ?_) hρ.le
  rw [Interval.normalized hx hw,Interval.envelope]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
    (by positivity)
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  rw [show (Real.log x)^46 = Real.log x * (Real.log x)^45 by exact pow_succ' _ 45]
  exact mul_le_mul hw' (pow_le_pow_left₀ (Harmonic.Bx_pos hx hw).le (Interval.B_log hx hw) _)
    (pow_nonneg (Harmonic.Bx_pos hx hw).le _) hlog.le

theorem period_le (t : Trial) (i : Owner) (l l' : Leg) (hx : 1 < x) (hw : 0 < w)
    (hp : ∀ p : Index x w, 168 < p.val)
    {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ r : Roots x, |coeff t i w r l| ≤ C)
    (hf' : ∀ r : Roots x, |coeff t i w r l'| ≤ C) :
    (x:ℝ)/w * |period t i l l' x w - main t i l l' x w| / Dscale x w ≤
      Ordinary.envelope x w C := by
  rw [←Ordinary.envelope_eq hx hw]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (period_bound t i l l' hx hw hp hc hf hf') (by positivity)) (Harmonic.Dscale_pos hx hw).le

theorem total_le (t : Trial) (i : Owner) {l l' : Leg} (hl : allowed l)
    (hl' : allowed l') (b : ℕ) (hx : 1 < x) (hw : 0 < w)
    (hw' : (w:ℝ) ≤ Real.log x) (hp : ∀ p : Index x w, 168 < p.val)
    {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ r : Roots x, |coeff t i w r l| ≤ C)
    (hf' : ∀ r : Roots x, |coeff t i w r l'| ≤ C) :
    |actual t i l l' x w b / Dscale x w - diagonal t i l l' x w| ≤
      rho * Interval.envelope x w C + Ordinary.envelope x w C := by
  refine le_trans ?_ (add_le_add (interval_le t i hl hl' b hx hw hw' hp hc hf hf')
    (period_le t i l l' hx hw hp hc hf hf'))
  rw [←main_normalized t i hl l' hx hw,←sub_div,abs_div,abs_of_pos (Harmonic.Dscale_pos hx hw),
    ←add_div]
  refine div_le_div_of_nonneg_right ?_ (Harmonic.Dscale_pos hx hw).le
  simpa only [←mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (x:ℝ)/w by positivity)] using
    abs_sub_le (actual t i l l' x w b) ((x:ℝ)/w * period t i l l' x w)
      ((x:ℝ)/w * main t i l l' x w)

theorem compare (t : Trial) (i : Owner) {l l' : Leg} (hl : allowed l)
    (hl' : allowed l') (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => actual t i l l' x (W K x) (b x) / Dscale x (W K x) -
      diagonal t i l l' x (W K x)) atTop (𝓝 0) := by
  obtain ⟨C,hc,hf⟩ := both_bound t i l l' K
  have h := ((Interval.envelope_zero K C).const_mul rho).add (Ordinary.envelope_zero K C)
  rw [mul_zero,zero_add] at h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 1,Interval.W_log K,Period.eventually_large K,hf]
    with x hx hw hp hg
  exact total_le t i hl hl' (b x) hx (Mass.W_positive K x) hw hp hc hg.1 hg.2

def trueDen (t : Trial) (x w b : ℕ) : ℝ :=
  (∑ n ∈ wheel x w b, (sieve t x w n)^2) / Dscale x w

theorem den_eq (t : Trial) (x w b : ℕ) :
    trueDen t x w b = actual t 0 .original .original x w b / Dscale x w := by
  simp only [trueDen,actual,eval,coeff,sieve,pow_two]

theorem den_diag (s : Spec m) (x w : ℕ) :
    diagonal s.t 0 .original .original x w = ordinary s x w := by
  simp only [diagonal,coeff,ordinary,pow_two,inv_pow]

theorem trueDen_limit (s : Spec m) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => trueDen s.t x (W K x) (b x)) atTop
      (𝓝 ((rho^37)⁻¹ * GateAuditLimit.physicalI s)) := by
  have h := (compare s.t 0 (l:=.original) (l':=.original) trivial trivial K b).add
    (GateAuditSource.ordinary_limit s K)
  simpa only [den_eq,den_diag,sub_add_cancel,zero_add] using h

theorem trueDen_frozen (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => trueDen RoughWitness.trial x (W GateAuditFrozen.H x) (b x)) atTop
      (𝓝 ((rho^37)⁻¹ * GateAuditLimit.physicalI GateAuditFrozen.fixed)) :=
  trueDen_limit GateAuditFrozen.fixed GateAuditFrozen.H b

#print axioms interval_le
#print axioms period_le
#print axioms total_le
#print axioms compare
#print axioms den_eq
#print axioms den_diag
#print axioms trueDen_limit
#print axioms trueDen_frozen
end
end PrimeGap37.GateAuditCRT

end
section


/-! target168_gateaudit_ordinary.md §8. The precise W_a auxiliary, the
masked retained layer and its unmasked specialization. Recovery of the
detected axis preserves every shared auxiliary–retained prime. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCRT
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (ownerRoot Axis Roots Ret restore remove BR retained phiRet localProduct)
open GateAuditOrdinary (Trial Arm indices G aux eraseValue piece)
open GateAuditRestore (select)
open GateAuditSource (phi)
noncomputable section
variable {x w : ℕ} {i : Owner}

structure Slot where
  j : ℕ
  check : Bool
  a : Arm

def Slot.leg (u : Slot) : Leg := .augmented u.j u.check u.a

def base (t : Trial) (i : Owner) (u : Slot) (x w : ℕ) (r : Ret i x) : ℝ :=
  if select u.j u.check r then eraseValue t w i r else 0

def masked (t : Trial) (i : Owner) (u : Slot) (x w n : ℕ) : ℝ :=
  (BR x w)⁻¹^36 * ∑ r : Ret i x, base t i u x w r * retained i n r

def legValue (t : Trial) (i : Owner) (u : Slot) (x w n : ℕ) : ℝ :=
  masked t i u x w n * aux x w n i u.a

theorem unmasked (t : Trial) (i : Owner) (j : ℕ) (a : Arm) (x w : ℕ) (r : Ret i x) :
    base t i ⟨j,false,a⟩ x w r = piece t w i j r := by
  simp [base,select,piece]

theorem root_sum (i : Owner) (f : Roots x → ℝ) :
    (∑ r, f r) = ∑ s : Ret i x, ∑ d : Axis x, f (restore i d s) := by
  have e := (Equiv.funSplitAt i (Axis x)).symm.sum_comp f
  rw [Fintype.sum_prod_type,sum_comm] at e
  exact e.symm

theorem axis_sum (S : Finset ℕ) (hs : ∀ d ∈ S, 0 < d ∧ d < x) (f : ℕ → ℝ) :
    (∑ a : Axis x, if ownerRoot a ∈ S then f (ownerRoot a) else 0) = ∑ d ∈ S, f d := by
  rw [←sum_filter]
  refine sum_bij (fun a _ => ownerRoot a) (fun _ he => (mem_filter.mp he).2)
    (fun _ _ _ _ he => Mass.owner_inj x he) ?_ (fun _ _ => rfl)
  intro d hd
  obtain ⟨a,ha⟩ := Mass.owner_exists (hs d hd).1 (hs d hd).2
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,by rw [ha]; exact hd⟩,ha⟩

theorem index_range (hx : 1 < x) (w : ℕ) (a : Arm) (d : ℕ) (hd : d ∈ indices x w a) :
    0 < d ∧ d < x :=
  ⟨(GateAuditOrdinary.indices_iff.mp hd).1.1,
    (GateAuditOrdinary.indices_iff.mp hd).1.2.trans_lt (GateAuditOrdinary.cut_bounds hx a).2⟩

theorem restore_coeff (t : Trial) (i : Owner) (u : Slot) (w : ℕ)
    (s : Ret i x) (d : Axis x) :
    coeff t i w (restore i d s) u.leg =
      if ownerRoot d ∈ indices x w u.a then BR x w / G x w u.a * base t i u x w s else 0 := by
  simp only [Slot.leg,coeff,Harmonic.remove_restore,Harmonic.restore_value,base]
  by_cases hm : ownerRoot d ∈ indices x w u.a <;> simp [hm,mul_ite]

theorem eval_inner (t : Trial) (i : Owner) (u : Slot) (hx : 1 < x) (w n : ℕ)
    (s : Ret i x) :
    (∑ d : Axis x, coeff t i w (restore i d s) u.leg * Harmonic.full n (restore i d s)) =
    BR x w * (base t i u x w s * retained i n s) * aux x w n i u.a := by
  rw [aux]
  let U := BR x w * (base t i u x w s * retained i n s)
  have h (d : Axis x) :
      coeff t i w (restore i d s) u.leg * Harmonic.full n (restore i d s) =
        if ownerRoot d ∈ indices x w u.a then U * localProduct (ownerRoot d) n i / G x w u.a
        else 0 := by
    rw [restore_coeff,Harmonic.separate i,Harmonic.restore_value,Harmonic.remove_restore]
    split
    · unfold U
      ring
    rw [zero_mul]
  simp_rw [h]
  rw [axis_sum _ (index_range hx w u.a) (fun b => U * localProduct b n i / G x w u.a),
    ←sum_div,←mul_sum]
  exact div_eq_mul_inv _ _ |>.trans (by unfold U; ring)

theorem eval_leg (t : Trial) (i : Owner) (u : Slot) (hx : 1 < x) (hw : 0 < w) (n : ℕ) :
    eval t i u.leg x w n = legValue t i u x w n := by
  have hB := Harmonic.BR_pos hx hw
  rw [eval,root_sum i]
  simp_rw [eval_inner t i u hx]
  rw [←sum_mul,←mul_sum,legValue,masked]
  field_simp

theorem phi_restore (i : Owner) (s : Ret i x) (d : Axis x) :
    phi (restore i d s) = (Nat.totient (ownerRoot d) : ℝ) * phiRet s := by
  let r := restore i d s
  have h : phi r = (Nat.totient (ownerRoot (r i)) : ℝ) * phiRet (remove i r) := by
    rw [phi,←mul_prod_erase _ _ (mem_univ i)]
    congr 1
    exact prod_subtype (p:=fun j => j ≠ i) (univ.erase i) (by simp)
      (fun k => (Nat.totient (ownerRoot (r k)) : ℝ))
  simpa only [r,Harmonic.restore_value,Harmonic.remove_restore] using h

def commonG (x w : ℕ) (a b : Arm) : ℝ :=
  ∑ d ∈ indices x w a ∩ indices x w b, 1 / (Nat.totient d : ℝ)

theorem diagonal_inner (t : Trial) (i : Owner) (u v : Slot) (hx : 1 < x) (w : ℕ)
    (s : Ret i x) :
    (∑ d : Axis x, coeff t i w (restore i d s) u.leg * coeff t i w (restore i d s) v.leg /
      phi (restore i d s)) =
    ((BR x w)^2 * commonG x w u.a v.a / G x w u.a / G x w v.a) *
      (base t i u x w s * base t i v x w s / phiRet s) := by
  let S := indices x w u.a ∩ indices x w v.a
  let D := ((BR x w)^2 / G x w u.a / G x w v.a) *
      (base t i u x w s * base t i v x w s / phiRet s)
  have h (d : Axis x) :
      coeff t i w (restore i d s) u.leg * coeff t i w (restore i d s) v.leg /
        phi (restore i d s) =
        if ownerRoot d ∈ S then D * (1 / (Nat.totient (ownerRoot d) : ℝ)) else 0 := by
    rw [restore_coeff,restore_coeff,phi_restore]
    by_cases h1 : ownerRoot d ∈ indices x w u.a <;>
      by_cases h2 : ownerRoot d ∈ indices x w v.a <;>
      simp [S,h1,h2]
    unfold D
    ring
  have hr : ∀ d ∈ S, 0 < d ∧ d < x :=
    fun d hd => index_range hx w u.a d (mem_inter.mp hd).1
  simp_rw [h]
  rw [axis_sum S hr (fun d => D * (1 / (Nat.totient d : ℝ))),←mul_sum]
  change D * commonG x w u.a v.a = _
  unfold D
  ring

#print axioms unmasked
#print axioms root_sum
#print axioms axis_sum
#print axioms index_range
#print axioms restore_coeff
#print axioms eval_inner
#print axioms eval_leg
#print axioms phi_restore
#print axioms diagonal_inner
end
end PrimeGap37.GateAuditCRT

end
section


/-! target168_gateaudit_ordinary.md §§2,8. Equality of the two auxiliary
integers on the independent diagonal gives exactly the smaller sharp
normalizer, including for mixed radii. The retained gates are intersected. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCRT
open PrimeGap37.Helmert
open Box (Owner)
open Bridge (rho)
open Harmonic (ownerRoot Axis Roots Ret restore remove BR Bx Pscale wheel phiRet Dscale)
open Mass (W)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial Arm indices G eraseValue radius)
open GateAuditRestore (select erasedMass)
open GateAuditLimit (physicalJ)
noncomputable section
variable {x w m : ℕ} {i : Owner}

theorem commonG_left (hx : 1 < x) (w : ℕ) {a b : Arm} (hab : radius a ≤ radius b) :
    commonG x w a b = G x w a := by
  have h : indices x w a ⊆ indices x w b := by
    intro d hd
    rw [GateAuditOrdinary.indices_iff] at hd ⊢
    exact ⟨⟨hd.1.1,hd.1.2.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hx.le) hab))⟩,hd.2⟩
  rw [commonG,inter_eq_left.mpr h,G]

theorem commonG_right (hx : 1 < x) (w : ℕ) {a b : Arm} (hab : radius b ≤ radius a) :
    commonG x w a b = G x w b := by
  rw [←commonG_left hx w hab,commonG,commonG,inter_comm]

def price (x w : ℕ) (a b : Arm) : ℝ :=
  Bx x w * commonG x w a b / G x w a / G x w b

theorem price_eq (hx : 1 < x) (w : ℕ) (a b : Arm) :
    price x w a b = if radius a ≤ radius b then Bx x w / G x w b else Bx x w / G x w a := by
  have ha := GateAuditOrdinary.G_pos hx w a
  have hb := GateAuditOrdinary.G_pos hx w b
  unfold price
  split_ifs with h
  · rw [commonG_left hx w h]
    field_simp
  rw [commonG_right hx w (le_of_not_ge h)]
  field_simp

theorem price_limit (K : Finset ℕ) (a b : Arm) :
    Tendsto (fun x : ℕ => price x (W K x) a b) atTop (𝓝 (1 / max (radius a) (radius b))) := by
  have ha : 0 < radius a := by cases a <;> norm_num [radius]
  have hb : 0 < radius b := by cases b <;> norm_num [radius]
  by_cases h : radius a ≤ radius b
  · rw [max_eq_right h,one_div]
    refine ((GateAuditBand.sharp K b).inv₀ hb.ne').congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [price_eq hx,ite_eq_left h,inv_div]
  rw [max_eq_left (le_of_not_ge h),one_div]
  refine ((GateAuditBand.sharp K a).inv₀ ha.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [price_eq hx,ite_eq_right h,inv_div]

theorem base_pair (t : Trial) (i : Owner) (u v : Slot) (x w : ℕ) (r : Ret i x) :
    base t i u x w r * base t i v x w r / phiRet r =
      if u.j = v.j then
        (if select u.j (u.check || v.check) r then eraseValue t w i r ^ 2 / phiRet r else 0)
      else 0 := by
  by_cases he : u.j = v.j
  · have hp : select u.j (u.check || v.check) r ↔
         select u.j u.check r ∧ select v.j v.check r := by
      unfold select
      rw [he,Bool.or_eq_true]
      tauto
    rw [ite_eq_left he,base,base,hp]
    by_cases hu : select u.j u.check r <;> by_cases hv : select v.j v.check r <;>
      simp [hu,hv,pow_two]
  have h : ¬(select u.j u.check r ∧ select v.j v.check r) :=
    fun f => he (f.1.1.symm.trans f.2.1)
  rw [ite_eq_right he,base,base]
  by_cases hu : select u.j u.check r
  · rw [ite_eq_right (show ¬select v.j v.check r from fun hv => h ⟨hu,hv⟩),mul_zero,zero_div]
  rw [ite_eq_right hu,zero_mul,zero_div]

def stored (s : Spec m) (i : Owner) (u v : Slot) (x w : ℕ) :=
  price x w u.a v.a *
    (if u.j = v.j then erasedMass s i u.j (u.check || v.check) x w else 0)

theorem diagonal_eq (s : Spec m) (i : Owner) (u v : Slot) (hx : 1 < x) (hw : 0 < w) :
    diagonal s.t i u.leg v.leg x w / rho = stored s i u v x w := by
  have hr := Mass.rho_positive
  have hB := Harmonic.BR_pos hx hw
  have hq : (BR x w)⁻¹^37 * (BR x w)^2 / rho = Bx x w * (BR x w)⁻¹^36 := by
    rw [pow_succ _ 36]
    calc
      _ = (BR x w)⁻¹^36 * ((BR x w)⁻¹ * BR x w) * (BR x w / rho) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hB.ne',mul_one,BR,mul_div_cancel_left₀ _ hr.ne',mul_comm]
  rw [diagonal,root_sum i]
  simp_rw [diagonal_inner s.t i u v hx,base_pair]
  rw [←mul_sum,stored,price]
  by_cases he : u.j = v.j
  · simp only [he,ite_true,erasedMass]
    calc
      _ = ((BR x w)⁻¹^37 * (BR x w)^2 / rho) *
          (commonG x w u.a v.a / G x w u.a / G x w v.a) *
           ∑ r : Ret i x, (if select v.j (u.check || v.check) r then
             eraseValue s.t w i r ^ 2 / phiRet r else 0) := by ring
      _ = _ := by rw [hq]; ring
  simp [he]

def trueGram (t : Trial) (i : Owner) (u v : Slot) (x w b : ℕ) : ℝ :=
  (∑ n ∈ wheel x w b, legValue t i u x w n * legValue t i v x w n) / Pscale x w

theorem trueGram_eq (t : Trial) (i : Owner) (u v : Slot) (hx : 1 < x) (hw : 0 < w) (b : ℕ) :
    trueGram t i u v x w b = actual t i u.leg v.leg x w b / Dscale x w / rho := by
  rw [trueGram,actual,Harmonic.relative_scale hx hw,div_mul_eq_div_div_swap]
  simp only [eval_leg t i _ hx hw]

theorem compare_gram (s : Spec m) (i : Owner) (u v : Slot)
    (hu : allowed u.leg) (hv : allowed v.leg) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => trueGram s.t i u v x (W K x) (b x) -
      stored s i u v x (W K x)) atTop (𝓝 0) := by
  have h := (compare s.t i hu hv K b).div_const rho
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [sub_div,diagonal_eq s i u v hx (Mass.W_positive _ _),
    trueGram_eq s.t i u v hx (Mass.W_positive _ _)]

def target (s : Spec m) (i : Owner) (u v : Slot) : ℝ :=
  (1 / max (radius u.a) (radius v.a)) *
    (if u.j = v.j then
      (rho^38)⁻¹ * physicalJ s i u.j (u.check || v.check) else 0)

theorem stored_limit (s : Spec m) (i : Owner) (u v : Slot) (K : Finset ℕ) :
    Tendsto (fun x : ℕ => stored s i u v x (W K x)) atTop (𝓝 (target s i u v)) := by
  rw [target]
  unfold stored
  refine (price_limit K u.a v.a).mul ?_
  by_cases h : u.j = v.j
  · simp only [h,ite_true]
    exact GateAuditRestore.erased_limit s K i v.j _
  simp only [h,ite_false]
  exact tendsto_const_nhds

theorem trueGram_limit (s : Spec m) (i : Owner) (u v : Slot)
    (hu : allowed u.leg) (hv : allowed v.leg) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => trueGram s.t i u v x (W K x) (b x)) atTop
      (𝓝 (target s i u v)) := by
  simpa only [sub_add_cancel,zero_add] using
    (compare_gram s i u v hu hv K b).add (stored_limit s i u v K)

#print axioms commonG_left
#print axioms commonG_right
#print axioms price_eq
#print axioms price_limit
#print axioms base_pair
#print axioms diagonal_eq
#print axioms trueGram_eq
#print axioms compare_gram
#print axioms stored_limit
#print axioms trueGram_limit
end
end PrimeGap37.GateAuditCRT

end
section


/-! target168_gateaudit_ordinary.md §§2,8 and target168_rough_tail.md §3.
Ordinary vector products for the true V and U∞, including the rejected
part of the retained (36-axis) masks. No distribution bound is used. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCRT
open PrimeGap37.Helmert
open Box (Owner)
open Bridge (rho)
open Harmonic (Pscale wheel)
open Mass (W)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial Arm radius)
open GateAuditLimit (physicalJ)
noncomputable section
variable {x w m : ℕ} {i : Owner}

abbrev Vec := ℝ × ℝ
def dot (a b : Vec) : ℝ := a.1 * b.1 + a.2 * b.2
def direction : Vec := (Real.sqrt 0.996,Real.sqrt 0.004)
def cost : ℝ := 0.996 / 0.208 + 0.004 / 0.089

inductive Frame where
  | outer
  | last

def firstArm : Frame → Arm
  | .outer => .wide
  | .last => .terminal
def secondArm : Frame → Arm
  | .outer => .small
  | .last => .terminal
def inside : Frame → ℕ → Prop
  | .outer,_ => True
  | .last,j => j ≤ 26248

def vector (t : Trial) (i : Owner) (f : Frame) (j : ℕ) (c : Bool) (x w n : ℕ) : Vec :=
  (direction.1 * legValue t i ⟨j,c,firstArm f⟩ x w n,
   direction.2 * legValue t i ⟨j,c,secondArm f⟩ x w n)

def frameGram (t : Trial) (i : Owner) (f g : Frame) (j k : ℕ) (c d : Bool) (x w b : ℕ) :=
  (∑ n ∈ wheel x w b, dot (vector t i f j c x w n) (vector t i g k d x w n)) / Pscale x w

theorem direction_one : dot direction direction = 1 := by
  change Real.sqrt 0.996 * Real.sqrt 0.996 + Real.sqrt 0.004 * Real.sqrt 0.004 = 1
  rw [←sq,←sq,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  norm_num

theorem prime_vector (t : Trial) (i : Owner) (f : Frame) (j : ℕ) (c : Bool)
    (hx : 1 < x) (w n : ℕ) (hn : x ≤ n) (hp : (n+Harmonic.shift i).Prime) :
    vector t i f j c x w n =
      (direction.1 * masked t i ⟨j,c,.wide⟩ x w n,
       direction.2 * masked t i ⟨j,c,.wide⟩ x w n) := by
  simp only [vector,legValue,GateAuditOrdinary.aux_prime i hx hn hp,mul_one,masked,base]

theorem frame_eq (t : Trial) (i : Owner) (f g : Frame) (j k : ℕ) (c d : Bool) (x w b : ℕ) :
    frameGram t i f g j k c d x w b =
      0.996 * trueGram t i ⟨j,c,firstArm f⟩ ⟨k,d,firstArm g⟩ x w b +
      0.004 * trueGram t i ⟨j,c,secondArm f⟩ ⟨k,d,secondArm g⟩ x w b := by
  rw [frameGram,trueGram,trueGram,←mul_div_assoc,←mul_div_assoc,←add_div,
    mul_sum,mul_sum,←sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  have h (a b u : ℝ) (hu : 0 ≤ u) :
      Real.sqrt u * a * (Real.sqrt u * b) = u * (a*b) := by
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt hu]
  simp only [vector,dot,direction,h _ _ 0.996 (by norm_num),h _ _ 0.004 (by norm_num)]

theorem valid_frame {f : Frame} {j : ℕ} (hf : inside f j) (c : Bool) :
    allowed (Slot.leg ⟨j,c,firstArm f⟩) ∧ allowed (Slot.leg ⟨j,c,secondArm f⟩) := by
  cases f <;> simp_all [inside,firstArm,secondArm,allowed,Slot.leg]

def constant (f g : Frame) : ℝ :=
  0.996 / max (radius (firstArm f)) (radius (firstArm g)) +
  0.004 / max (radius (secondArm f)) (radius (secondArm g))

def retainedJ (s : Spec m) (i : Owner) (j : ℕ) (c : Bool) : ℝ :=
  (rho^38)⁻¹ * physicalJ s i j c

theorem frame_limit (s : Spec m) (i : Owner) (f g : Frame) (j k : ℕ) (c d : Bool)
    (hf : inside f j) (hg : inside g k) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => frameGram s.t i f g j k c d x (W K x) (b x)) atTop
      (𝓝 (constant f g * (if j = k then retainedJ s i j (c || d) else 0))) := by
  have h := ((trueGram_limit s i _ _ (valid_frame hf c).1 (valid_frame hg d).1 K b).const_mul
    0.996).add ((trueGram_limit s i _ _ (valid_frame hf c).2 (valid_frame hg d).2 K b).const_mul
      0.004)
  simp only [frame_eq,constant,retainedJ]
  simp only [target] at h
  convert h using 2
  ring

theorem outer_limit (s : Spec m) (i : Owner) (j k : ℕ) (c d : Bool)
    (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => frameGram s.t i .outer .outer j k c d x (W K x) (b x)) atTop
      (𝓝 (cost * (if j = k then retainedJ s i j (c || d) else 0))) := by
  simpa only [constant,max_self,firstArm,secondArm,radius,cost] using
    frame_limit s i .outer .outer j k c d trivial trivial K b

theorem last_limit (s : Spec m) (i : Owner) (j k : ℕ) (c d : Bool)
    (hj : j ≤ 26248) (hk : k ≤ 26248) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => frameGram s.t i .last .last j k c d x (W K x) (b x)) atTop
      (𝓝 ((1 / 0.237) * (if j = k then retainedJ s i j (c || d) else 0))) := by
  rw [show (1:ℝ)/0.237 = constant .last .last by
    norm_num [constant,firstArm,secondArm,radius]]
  exact frame_limit s i .last .last j k c d hj hk K b

theorem mixed_limit (s : Spec m) (i : Owner) (j k : ℕ) (c d : Bool)
    (hj : j ≤ 26248) (hk : 26248 < k) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => frameGram s.t i .last .outer j k c d x (W K x) (b x)) atTop
      (𝓝 0) := by
  simpa only [ite_eq_right (hj.trans_lt hk).ne,mul_zero] using
    frame_limit s i .last .outer j k c d hj trivial K b

def failed (t : Trial) (i : Owner) (j : ℕ) (x w n : ℕ) : Vec :=
  vector t i .outer j false x w n - vector t i .outer j true x w n

def failedGram (t : Trial) (i : Owner) (j k x w b : ℕ) :=
  (∑ n ∈ wheel x w b, dot (failed t i j x w n) (failed t i k x w n)) / Pscale x w

theorem dot_sub (a b c d : Vec) :
    dot (a-b) (c-d) = dot a c - dot a d - dot b c + dot b d := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

theorem failed_eq (t : Trial) (i : Owner) (j k x w b : ℕ) :
    failedGram t i j k x w b =
      frameGram t i .outer .outer j k false false x w b -
      frameGram t i .outer .outer j k false true x w b -
      frameGram t i .outer .outer j k true false x w b +
      frameGram t i .outer .outer j k true true x w b := by
  simp only [failedGram,failed,dot_sub,sum_add_distrib,sum_sub_distrib,add_div,sub_div,frameGram]

def failedJ (s : Spec m) (i : Owner) (j : ℕ) := retainedJ s i j false - retainedJ s i j true

theorem failed_limit (s : Spec m) (i : Owner) (j k : ℕ) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => failedGram s.t i j k x (W K x) (b x)) atTop
      (𝓝 (if j = k then cost * failedJ s i j else 0)) := by
  have h := (((outer_limit s i j k false false K b).sub
    (outer_limit s i j k false true K b)).sub
    (outer_limit s i j k true false K b)).add (outer_limit s i j k true true K b)
  by_cases he : j = k
  · simpa only [he,ite_true,failed_eq,failedJ,Bool.false_or,Bool.true_or,
      sub_add_cancel,mul_sub] using h
  simpa only [he,ite_false,failed_eq,mul_zero,sub_zero,zero_add] using h

#print axioms direction_one
#print axioms prime_vector
#print axioms frame_eq
#print axioms valid_frame
#print axioms frame_limit
#print axioms outer_limit
#print axioms last_limit
#print axioms mixed_limit
#print axioms dot_sub
#print axioms failed_eq
#print axioms failed_limit
end
end PrimeGap37.GateAuditCRT

end
section


/-! target168_rough_tail.md §3. The rejected 36-axis samples are an actual
difference of the unscreened and screened V vectors at all 29141 layers.
The final C J_fail term in the ordinary norm uses every one of 37 owners. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCRT
open PrimeGap37.Helmert
open Box (Owner)
open Bridge (rho)
open Harmonic (Ret BR retained Pscale wheel)
open Mass (W)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial eraseValue cell)
open GateAuditLimit (physicalJ)
noncomputable section
variable {x w m : ℕ} {i : Owner}

def layers : Finset ℕ := range 29141

theorem layer_active (t : Trial) (i : Owner) (s : Ret i x)
    (hn : eraseValue t w i s ≠ 0) : cell s ∈ layers := by
  rw [layers,mem_range,Nat.lt_succ_iff,cell,Nat.ceil_le]
  have h := GateAuditOrdinary.retained_support t i s hn
  push_cast
  linarith

theorem base_sum (t : Trial) (i : Owner) (w : ℕ) (s : Ret i x) :
    (∑ j ∈ layers, base t i ⟨j,false,.wide⟩ x w s) = eraseValue t w i s := by
  by_cases h : eraseValue t w i s = 0
  · simp [base,h]
  simp [base,GateAuditRestore.select,layer_active t i s h]

theorem erase_complete (t : Trial) (i : Owner) (x w n : ℕ) :
    (∑ j ∈ layers, masked t i ⟨j,false,.wide⟩ x w n) =
      GateAuditOrdinary.erasedSieve t x w n i := by
  simp only [masked,GateAuditOrdinary.erasedSieve]
  rw [←mul_sum,sum_comm]
  simp_rw [←sum_mul,base_sum]

def accepted (t : Trial) (i : Owner) (x w n : ℕ) : Vec :=
  ∑ j ∈ layers, vector t i .outer j true x w n

def failure (t : Trial) (i : Owner) (x w n : ℕ) : Vec :=
  ∑ j ∈ layers, failed t i j x w n

theorem categories (t : Trial) (i : Owner) (x w n : ℕ) :
    accepted t i x w n + failure t i x w n =
      ∑ j ∈ layers, vector t i .outer j false x w n := by
  rw [accepted,failure]
  simp only [failed,sum_sub_distrib]
  abel

theorem prime_complete (t : Trial) (i : Owner) (hx : 1 < x) (w n : ℕ)
    (hn : x ≤ n) (hp : (n+Harmonic.shift i).Prime) :
    accepted t i x w n + failure t i x w n =
      (direction.1 * GateAuditOrdinary.sieve t x w n,
       direction.2 * GateAuditOrdinary.sieve t x w n) := by
  rw [categories,GateAuditOrdinary.true_erasure t w n i hn hp,←erase_complete]
  simp only [prime_vector t i .outer _ _ hx w n hn hp,mul_sum]
  apply Prod.ext <;> simp only [Prod.fst_sum,Prod.snd_sum]

theorem dot_sum (a b : ℕ → Vec) (S : Finset ℕ) :
    dot (∑ j ∈ S, a j) (∑ k ∈ S, b k) =
      ∑ j ∈ S, ∑ k ∈ S, dot (a j) (b k) := by
  simp only [dot,Prod.fst_sum,Prod.snd_sum,sum_mul_sum,sum_add_distrib]

def failureNorm (t : Trial) (i : Owner) (x w b : ℕ) : ℝ :=
  (∑ n ∈ wheel x w b, dot (failure t i x w n) (failure t i x w n)) / Pscale x w

theorem failureNorm_eq (t : Trial) (i : Owner) (x w b : ℕ) :
    failureNorm t i x w b = ∑ j ∈ layers, ∑ k ∈ layers, failedGram t i j k x w b := by
  simp only [failureNorm,failure,dot_sum,failedGram]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,sum_div]

theorem failureNorm_limit (s : Spec m) (i : Owner) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => failureNorm s.t i x (W K x) (b x)) atTop
      (𝓝 (cost * ∑ j ∈ layers, failedJ s i j)) := by
  simp only [failureNorm_eq,mul_sum]
  refine tendsto_finsetSum layers fun j hj => ?_
  have h := tendsto_finsetSum layers fun k _ => failed_limit s i j k K b
  simpa only [sum_ite_eq,ite_eq_left hj] using h

def failureTotal (t : Trial) (x w b : ℕ) : ℝ :=
  ∑ i : Owner, failureNorm t i x w b

def physicalFailure (s : Spec m) : ℝ :=
  ∑ i : Owner, ∑ j ∈ layers, (physicalJ s i j false - physicalJ s i j true)

theorem failureTotal_limit (s : Spec m) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => failureTotal s.t x (W K x) (b x)) atTop
      (𝓝 (cost * ((rho^38)⁻¹ * physicalFailure s))) := by
  simp only [failureTotal,physicalFailure,mul_sum,mul_sub]
  have h := tendsto_finsetSum (univ : Finset Owner) fun i _ => failureNorm_limit s i K b
  simpa only [failedJ,retainedJ,mul_sum,mul_sub] using h

theorem failureTotal_frozen (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => failureTotal RoughWitness.trial x (W GateAuditFrozen.H x) (b x)) atTop
      (𝓝 (cost * ((rho^38)⁻¹ * physicalFailure GateAuditFrozen.fixed))) :=
  failureTotal_limit GateAuditFrozen.fixed GateAuditFrozen.H b

#print axioms layer_active
#print axioms base_sum
#print axioms erase_complete
#print axioms categories
#print axioms prime_complete
#print axioms dot_sum
#print axioms failureNorm_eq
#print axioms failureNorm_limit
#print axioms failureTotal_limit
#print axioms failureTotal_frozen
end
end PrimeGap37.GateAuditCRT

end
