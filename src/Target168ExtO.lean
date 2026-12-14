import Target168GateAuditCenter
import Target168RoughInteger
import Target168RoughLookup

/-! True two-leg support for target168_rough_inverse.md §§1 and 6.
The nonzero premises are those of one (u,v,e) summand in
Target168GateAuditCenterLimit.lean:106--109. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.ExtO
open PrimeGap37.Helmert
open Box (Owner)
open Local (Index)
open Harmonic (Axis Roots Others Ret ownerRoot restore retProduct)
open GateAuditOrdinary (Trial physical cell y eraseValue)
open GateAuditCenter
open MissingMacro (Root mass)
open RoughWitness (trial)
noncomputable section
variable {x w n : ℕ} {i : Owner}

theorem select_of_coeff_nonzero {t : Trial} {j : ℕ} {u : Item i x w}
    (h : coeff t (GateAuditSel.smallSlot j) u ≠ 0) :
    GateAuditRestore.select j true (roots u) ∧ eraseValue t w i (roots u) ≠ 0 := by
  simp only [coeff,GateAuditCRT.base,GateAuditSel.smallSlot] at h
  by_cases hs : GateAuditRestore.select j true (roots u)
  · refine ⟨hs,?_⟩
    intro he
    exact h (by simp [hs,he])
  · exact (h (by simp [hs])).elim

theorem mother_witness_legal {j : ℕ} {u : Item i x w}
    (h : coeff trial (GateAuditSel.smallSlot j) u ≠ 0) :
    ∃ a : Axis x, GateAuditOrdinary.mother trial w (restore i a (roots u)) ≠ 0 ∧
      GateAuditOrdinary.legal trial w (restore i a (roots u)) := by
  have he := (select_of_coeff_nonzero h).2
  have hm : ∃ a : Axis x, GateAuditOrdinary.mother trial w (restore i a (roots u)) ≠ 0 := by
    by_contra! hz
    exact he (by simp [GateAuditOrdinary.eraseValue,hz])
  obtain ⟨a,ha⟩ := hm
  exact ⟨a,ha,GateAuditOrdinary.legal_of_nonzero ha⟩

theorem leg_certificate {j : ℕ} {u : Item i x w} (hx : 1 < x)
    (h : coeff trial (GateAuditSel.smallSlot j) u ≠ 0) :
    (∃ a : Axis x, GateAuditOrdinary.mother trial w (restore i a (roots u)) ≠ 0 ∧
      GateAuditOrdinary.legal trial w (restore i a (roots u))) ∧
    Squarefree (retProduct (roots u)) ∧
    MissingMacro.RoughGates.mother (RoughInteger.marks x (retProduct (roots u))) ∧
    MissingMacro.RoughGates.smallOK (RoughInteger.marks x (retProduct (roots u))) ∧
    mass (RoughInteger.marks x (retProduct (roots u))) = y (roots u) ∧
    cell (roots u) = j := by
  have hs := select_of_coeff_nonzero h
  have hp : RoughCompare.passes (roots u) := hs.1.2 rfl
  have he := hs.2
  have hsq := (RoughInteger.erased_parent hx (roots u) he).1
  have hr := RoughInteger.root_ready hx (roots u) he hp
  exact ⟨mother_witness_legal h,hsq,hr.1.1,hr.1.2,hr.2,hs.1.1⟩

theorem axis_squarefree {s : Ret i x} (hs : Squarefree (retProduct s)) (k : Others i) :
    Squarefree (ownerRoot (s k)) := by
  apply hs.squarefree_of_dvd
  exact dvd_prod_of_mem (fun k => ownerRoot (s k)) (mem_univ k)

theorem primeFactors_disjoint {s : Ret i x} (hs : Squarefree (retProduct s))
    {a b : Others i} (hab : a ≠ b) :
    Disjoint (ownerRoot (s a)).primeFactors (ownerRoot (s b)).primeFactors := by
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hd : p*p ∣ retProduct s := by
    rw [retProduct,←mul_prod_erase _ _ (mem_univ a)]
    exact mul_dvd_mul (Nat.dvd_of_mem_primeFactors hpa)
      ((Nat.dvd_of_mem_primeFactors hpb).trans
        (dvd_prod_of_mem (fun k => ownerRoot (s k))
          (mem_erase.mpr ⟨Ne.symm hab,mem_univ b⟩)))
  exact (Nat.prime_of_mem_primeFactors hpa).ne_one (Nat.isUnit_iff.mp (hs p hd))

theorem physical_injOn (hx : 1 < x) (n : ℕ) : Set.InjOn (physical x) n.primeFactors := by
  intro p hp q hq he
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
  change Real.log p / Real.log x = Real.log q / Real.log x at he
  have hl := (div_left_inj' (Real.log_pos hx').ne').mp he
  have eq : (p : ℝ) = q := by
    have hb := congrArg Real.exp hl
    rwa [Real.exp_log hp',Real.exp_log hq'] at hb
  exact_mod_cast eq

theorem key_ne_none_of_amp {u v : Item i x w} {e : Hits x w}
    (ha : amp (key u) (key v) e ≠ 0) (p : Index x w) :
    (e p).1 = true → key u p ≠ none := by
  intro he hk
  have hp := (Finset.prod_ne_zero_iff.mp ha) p (mem_univ p)
  have hu := left_ne_zero_of_mul hp
  simp [GateAuditCenter.weight,he,hk] at hu

theorem key_ne_none_of_amp_right {u v : Item i x w} {e : Hits x w}
    (ha : amp (key u) (key v) e ≠ 0) (p : Index x w) :
    (e p).2 = true → key v p ≠ none := by
  intro he hk
  have hp := (Finset.prod_ne_zero_iff.mp ha) p (mem_univ p)
  have hv := right_ne_zero_of_mul hp
  simp [GateAuditCenter.weight,he,hk] at hv

theorem dvd_retProduct_of_key {u : Item i x w} {p : Index x w} {k : Others i}
    (hk : key u p = some k) : p.val ∣ retProduct (roots u) := by
  apply (key_iff u p k).mp hk |>.trans
  exact dvd_prod_of_mem (fun k => ownerRoot (roots u k)) (mem_univ k)

theorem hit_dvd_left_or_right {u v : Item i x w} {e : Hits x w}
    (ha : amp (key u) (key v) e ≠ 0) {p : Index x w} (hp : p ∈ support e) :
    p.val ∣ retProduct (roots u) ∨ p.val ∣ retProduct (roots v) := by
  have hne := mem_support.mp hp
  cases h1 : (e p).1 <;> cases h2 : (e p).2
  · exact (hne (Prod.ext h1 h2)).elim
  · have hk := key_ne_none_of_amp_right ha p h2
    cases hk' : key v p with
    | none => exact (hk hk').elim
    | some k => exact Or.inr (dvd_retProduct_of_key hk')
  · have hk := key_ne_none_of_amp ha p h1
    cases hk' : key u p with
    | none => exact (hk hk').elim
    | some k => exact Or.inl (dvd_retProduct_of_key hk')
  · have hk := key_ne_none_of_amp ha p h1
    cases hk' : key u p with
    | none => exact (hk hk').elim
    | some k => exact Or.inl (dvd_retProduct_of_key hk')

theorem product_primeFactors (e : Hits x w) :
    (product e).primeFactors = moduli e := by
  rw [product_eq,GateAuditSel.prodD,Nat.primeFactors_prod (primes e)]

theorem moduli_subset_retained {u v : Item i x w} {e : Hits x w}
    (ha : amp (key u) (key v) e ≠ 0) :
    moduli e ⊆ (retProduct (roots u)).primeFactors ∪ (retProduct (roots v)).primeFactors := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have hu : retProduct (roots u) ≠ 0 := u.val.property.2.1.ne_zero
  have hv : retProduct (roots v) ≠ 0 := v.val.property.2.1.ne_zero
  rcases hit_dvd_left_or_right ha hq with hd | hd
  · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨Local.is_prime q,hd,hu⟩)
  · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨Local.is_prime q,hd,hv⟩)

theorem hit_marks_subset {u v : Item i x w} {e : Hits x w}
    (ha : amp (key u) (key v) e ≠ 0) :
    RoughInteger.marks x (product e) ⊆
      RoughInteger.marks x (retProduct (roots u)) ∪ RoughInteger.marks x (retProduct (roots v)) := by
  unfold RoughInteger.marks
  rw [←image_union]
  apply image_mono
  rw [product_primeFactors]
  exact moduli_subset_retained ha

theorem marks_modulus (e : Hits x w) (hw : w ≠ 0) :
    RoughInteger.marks x (modulus e) = RoughInteger.marks x (product e) ∪ RoughInteger.marks x w := by
  have hp : product e ≠ 0 := (squarefree e).ne_zero
  unfold RoughInteger.marks modulus
  rw [Nat.primeFactors_mul hw hp,image_union,union_comm]

theorem modulus_squarefree (e : Hits x w) (hw : Squarefree w) : Squarefree (modulus e) := by
  rw [modulus,Nat.squarefree_mul_iff]
  exact ⟨(product_coprime e).symm,hw,squarefree e⟩

theorem marks_mass_log (hx : 1 < x) {n : ℕ} (hn : Squarefree n) :
    mass (RoughInteger.marks x n) = physical x n := by
  unfold mass RoughInteger.marks
  rw [sum_image (physical_injOn hx n)]
  conv_rhs => rw [←Nat.prod_primeFactors_of_squarefree hn]
  unfold physical
  rw [Nat.cast_prod,Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero),sum_div]

theorem physical_modulus (e : Hits x w) (hw : w ≠ 0) :
    physical x (modulus e) = physical x w + physical x (product e) := by
  have hp : product e ≠ 0 := (squarefree e).ne_zero
  unfold physical modulus
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hw) (Nat.cast_ne_zero.mpr hp),add_div]

theorem physical_nonneg (hx : 1 < x) {n : ℕ} (hn : 0 < n) : 0 ≤ physical x n := by
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (Real.log_nonneg hn') (Real.log_pos hx').le

theorem mass_product_le {u v : Item i x w} {e : Hits x w} (hx : 1 < x)
    (ha : amp (key u) (key v) e ≠ 0) :
    mass (RoughInteger.marks x (product e)) ≤
      mass (RoughInteger.marks x (retProduct (roots u))) +
        mass (RoughInteger.marks x (retProduct (roots v))) := by
  apply MissingMacro.union_price (hit_marks_subset ha)
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  exact physical_nonneg hx (Nat.prime_of_mem_primeFactors hp).pos
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  exact physical_nonneg hx (Nat.prime_of_mem_primeFactors hp).pos

theorem mass_product_le_y {j k : ℕ} {u v : Item i x w} {e : Hits x w} (hx : 1 < x)
    (hu : coeff trial (GateAuditSel.smallSlot j) u ≠ 0)
    (hv : coeff trial (GateAuditSel.smallSlot k) v ≠ 0)
    (ha : amp (key u) (key v) e ≠ 0) :
    mass (RoughInteger.marks x (product e)) ≤ y (roots u) + y (roots v) := by
  have hu' := leg_certificate hx hu
  have hv' := leg_certificate hx hv
  rw [←hu'.2.2.2.2.1,←hv'.2.2.2.2.1]
  exact mass_product_le hx ha

theorem modulus_gate {j k : ℕ} {H A : ℝ} {u v : Item i x w} {e : Hits x w}
    (hx : 1 < x) (hwSq : Squarefree w)
    (hu : coeff trial (GateAuditSel.smallSlot j) u ≠ 0)
    (hv : coeff trial (GateAuditSel.smallSlot k) v ≠ 0)
    (ha : amp (key u) (key v) e ≠ 0) (_hc : compatible (key u) (key v) e)
    (hH : 0.524960 ≤ H) (hy : y (roots u) + y (roots v) ≤ H)
    (hw : ∀ z ∈ RoughInteger.marks x w, z ≤ 0.000003) :
    Squarefree (modulus e) ∧
      MissingMacro.GateAudit.Reserved.Gate (RoughInteger.marks x (modulus e)) H A 0.000003 := by
  have hu' := leg_certificate hx hu
  have hv' := leg_certificate hx hv
  have hsum : mass (RoughInteger.marks x (retProduct (roots u))) +
      mass (RoughInteger.marks x (retProduct (roots v))) ≤ H := by
    rwa [hu'.2.2.2.2.1,hv'.2.2.2.2.1]
  refine ⟨modulus_squarefree e hwSq,?_⟩
  rw [marks_modulus e hwSq.ne_zero]
  have hH' : (0.52496 : ℝ) ≤ H := by
    norm_num at hH ⊢
    exact hH
  exact MissingMacro.RoughGates.actual_gate ⟨hu'.2.2.1,hu'.2.2.2.1⟩ ⟨hv'.2.2.1,hv'.2.2.2.1⟩
    hH' hsum (hit_marks_subset ha) hw

theorem y_le_cell {t : Trial} {j : ℕ} {u : Item i x w}
    (hu : coeff t (GateAuditSel.smallSlot j) u ≠ 0) : 100000 * y (roots u) ≤ (j : ℝ) := by
  have hc := Nat.le_ceil (100000 * y (roots u))
  change 100000 * y (roots u) ≤ (cell (roots u) : ℝ) at hc
  rwa [(select_of_coeff_nonzero hu).1.1] at hc

theorem y_sum_le_inner {j k : ℕ} {u v : Item i x w}
    (hu : coeff trial (GateAuditSel.smallSlot j) u ≠ 0)
    (hv : coeff trial (GateAuditSel.smallSlot k) v ≠ 0)
    (hj : j ≤ 26248) (hk : k ≤ 26248) : y (roots u) + y (roots v) ≤ 0.524960 := by
  have hu' := y_le_cell hu
  have hv' := y_le_cell hv
  have hjk : (j : ℝ) + (k : ℝ) ≤ 52496 := by exact_mod_cast Nat.add_le_add hj hk
  linarith

theorem y_sum_le_single {j k a : ℕ} {u v : Item i x w}
    (hu : coeff trial (GateAuditSel.smallSlot j) u ≠ 0)
    (hv : coeff trial (GateAuditSel.smallSlot k) v ≠ 0)
    (_hj : j ≤ 26248) (_hk : 26249 ≤ k) (_hk' : k ≤ 29140) (ha : a < 18)
    (hjk : 10*j+10*k ≤ RoughPrice.sectionT a) :
    y (roots u) + y (roots v) ≤ ((RoughSchedule.grid[a]!).1 : ℝ) / 1000000 := by
  have hu' := y_le_cell hu
  have hv' := y_le_cell hv
  have hsec : (10*(j : ℝ)+10*(k : ℝ)) ≤ ((RoughSchedule.grid[a]!).1 : ℝ) := by
    rw [←RoughLookup.section_at ha]
    exact_mod_cast hjk
  linarith

theorem single_level_lower {a : ℕ} (ha : a < 18) :
    0.524960 ≤ ((RoughSchedule.grid[a]!).1 : ℝ) / 1000000 := by
  have h0 : RoughPrice.sectionT 0 = 524960 := by
    rw [RoughLookup.section_at (by decide : 0 < 18)]
    norm_num [RoughSchedule.grid]
  have hn : 524960 ≤ RoughPrice.sectionT a := by
    rw [←h0]
    exact RoughPrice.monoT (Nat.zero_le a)
  have hr : (524960 : ℝ) ≤ (RoughPrice.sectionT a : ℝ) := by exact_mod_cast hn
  rw [RoughLookup.section_at ha] at hr
  convert (div_le_div_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 1000000)) using 1 ; norm_num

def microFloor (z : ℝ) : ℝ := (⌊1000000*z⌋₊ : ℝ) / 1000000

theorem microFloor_bounds {z : ℝ} (hz : 0 ≤ z) :
    microFloor z ≤ z ∧ z < microFloor z + 0.000001 := by
  constructor
  · have h := Nat.floor_le (mul_nonneg hz (by norm_num : (0:ℝ) ≤ 1000000))
    unfold microFloor
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1000000)).mpr
    rw [mul_comm 1000000 z]
    exact h
  · have h := Nat.lt_floor_add_one (1000000*z)
    unfold microFloor
    linarith

theorem modulus_length {e : Hits x w} {H : ℝ} (hx : 1 < x)
    (hwSq : Squarefree w)
    (hw : mass (RoughInteger.marks x w) ≤ 0.000001)
    (hp : mass (RoughInteger.marks x (product e)) ≤ H) (hH : H ≤ 0.537) :
    microFloor (physical x (product e)) ≤ physical x (modulus e) ∧
      physical x (modulus e) ≤ microFloor (physical x (product e)) + 0.000004 ∧
      physical x (modulus e) < 0.539 := by
  have hmW := marks_mass_log hx hwSq
  have hmP := marks_mass_log hx (squarefree e)
  rw [hmW] at hw
  rw [hmP] at hp
  have hq := physical_modulus e hwSq.ne_zero
  have hP0 : 0 ≤ physical x (product e) :=
    physical_nonneg hx (Nat.pos_of_ne_zero (squarefree e).ne_zero)
  have hW0 : 0 ≤ physical x w := physical_nonneg hx (Nat.pos_of_ne_zero hwSq.ne_zero)
  obtain ⟨hl,hu⟩ := microFloor_bounds hP0
  rw [hq]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem modulus_mass_le {e : Hits x w} {H : ℝ} (hx : 1 < x)
    (hwSq : Squarefree w) (hw : mass (RoughInteger.marks x w) ≤ 0.000001)
    (hp : mass (RoughInteger.marks x (product e)) ≤ H) :
    mass (RoughInteger.marks x (modulus e)) ≤ H + 0.000001 := by
  have hmW := marks_mass_log hx hwSq
  have hmP := marks_mass_log hx (squarefree e)
  rw [hmW] at hw
  rw [hmP] at hp
  rw [marks_mass_log hx (modulus_squarefree e hwSq),physical_modulus e hwSq.ne_zero]
  linarith

theorem inner_modulus_mass_le {j k : ℕ} {u v : Item i x w} {e : Hits x w}
    (hx : 1 < x) (hwSq : Squarefree w)
    (hu : coeff trial (GateAuditSel.smallSlot j) u ≠ 0)
    (hv : coeff trial (GateAuditSel.smallSlot k) v ≠ 0)
    (ha : amp (key u) (key v) e ≠ 0) (hj : j ≤ 26248) (hk : k ≤ 26248)
    (hwMass : mass (RoughInteger.marks x w) ≤ 0.000001) :
    mass (RoughInteger.marks x (modulus e)) ≤ 0.524961 := by
  have hp := (mass_product_le_y hx hu hv ha).trans (y_sum_le_inner hu hv hj hk)
  have hm := modulus_mass_le (H:=0.524960) hx hwSq hwMass hp
  norm_num at hm ⊢
  exact hm

theorem single_modulus_mass_le {j k a : ℕ} {u v : Item i x w} {e : Hits x w}
    (hx : 1 < x) (hwSq : Squarefree w)
    (hu : coeff trial (GateAuditSel.smallSlot j) u ≠ 0)
    (hv : coeff trial (GateAuditSel.smallSlot k) v ≠ 0)
    (ha : amp (key u) (key v) e ≠ 0)
    (hj : j ≤ 26248) (hk : 26249 ≤ k) (hk' : k ≤ 29140) (ha18 : a < 18)
    (hjk : 10*j+10*k ≤ RoughPrice.sectionT a)
    (hwMass : mass (RoughInteger.marks x w) ≤ 0.000001) :
    mass (RoughInteger.marks x (modulus e)) ≤
      ((RoughSchedule.grid[a]!).1 : ℝ) / 1000000 + 0.000001 := by
  have hp := (mass_product_le_y hx hu hv ha).trans (y_sum_le_single hu hv hj hk hk' ha18 hjk)
  exact modulus_mass_le hx hwSq hwMass hp

theorem inner_modulus_certificate {j k : ℕ} {u v : Item i x w} {e : Hits x w}
    (hx : 1 < x) (hwSq : Squarefree w)
    (hu : coeff trial (GateAuditSel.smallSlot j) u ≠ 0)
    (hv : coeff trial (GateAuditSel.smallSlot k) v ≠ 0)
    (ha : amp (key u) (key v) e ≠ 0) (hc : compatible (key u) (key v) e)
    (hj : j ≤ 26248) (hk : k ≤ 26248)
    (hw : ∀ z ∈ RoughInteger.marks x w, z ≤ 0.000003)
    (hwMass : mass (RoughInteger.marks x w) ≤ 0.000001) :
    Squarefree (modulus e) ∧
      (∀ A : ℝ, MissingMacro.GateAudit.Reserved.Gate
        (RoughInteger.marks x (modulus e)) 0.524960 A 0.000003) ∧
      mass (RoughInteger.marks x (product e)) ≤ 0.524960 ∧
      microFloor (physical x (product e)) ≤ physical x (modulus e) ∧
      physical x (modulus e) ≤ microFloor (physical x (product e)) + 0.000004 ∧
      physical x (modulus e) < 0.539 := by
  have hy := y_sum_le_inner hu hv hj hk
  have hp := (mass_product_le_y hx hu hv ha).trans hy
  have hg (A : ℝ) := modulus_gate (A:=A) hx hwSq hu hv ha hc le_rfl hy hw
  have hl := modulus_length hx hwSq hwMass hp (by norm_num)
  exact ⟨(hg 0).1,fun A => (hg A).2,hp,hl.1,hl.2.1,hl.2.2⟩

theorem single_modulus_certificate {j k a : ℕ} {u v : Item i x w} {e : Hits x w}
    (hx : 1 < x) (hwSq : Squarefree w)
    (hu : coeff trial (GateAuditSel.smallSlot j) u ≠ 0)
    (hv : coeff trial (GateAuditSel.smallSlot k) v ≠ 0)
    (ha : amp (key u) (key v) e ≠ 0) (hc : compatible (key u) (key v) e)
    (hj : j ≤ 26248) (hk : 26249 ≤ k) (hk' : k ≤ 29140) (ha18 : a < 18)
    (hjk : 10*j+10*k ≤ RoughPrice.sectionT a)
    (hw : ∀ z ∈ RoughInteger.marks x w, z ≤ 0.000003)
    (hwMass : mass (RoughInteger.marks x w) ≤ 0.000001) :
    Squarefree (modulus e) ∧
      (∀ A : ℝ, MissingMacro.GateAudit.Reserved.Gate (RoughInteger.marks x (modulus e))
        (((RoughSchedule.grid[a]!).1 : ℝ) / 1000000) A 0.000003) ∧
      mass (RoughInteger.marks x (product e)) ≤ ((RoughSchedule.grid[a]!).1 : ℝ) / 1000000 ∧
      microFloor (physical x (product e)) ≤ physical x (modulus e) ∧
      physical x (modulus e) ≤ microFloor (physical x (product e)) + 0.000004 ∧
      physical x (modulus e) < 0.539 := by
  have hy := y_sum_le_single hu hv hj hk hk' ha18 hjk
  have hp := (mass_product_le_y hx hu hv ha).trans hy
  have hg (A : ℝ) := modulus_gate (A:=A) hx hwSq hu hv ha hc (single_level_lower ha18) hy hw
  have hmax : ((RoughSchedule.grid[a]!).1 : ℝ) / 1000000 ≤ 0.537 := by
    have hle : a ≤ 17 := by omega
    have hs : RoughPrice.sectionT a ≤ 537000 := by
      have h17 : RoughPrice.sectionT 17 = 537000 := by
        rw [RoughLookup.section_at (by decide : 17 < 18)]
        norm_num [RoughSchedule.grid]
      rw [←h17]
      exact RoughPrice.monoT hle
    have hr : (RoughPrice.sectionT a : ℝ) ≤ 537000 := by exact_mod_cast hs
    rw [RoughLookup.section_at ha18] at hr
    convert (div_le_div_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 1000000)) using 1 ; norm_num
  have hl := modulus_length hx hwSq hwMass hp hmax
  exact ⟨(hg 0).1,fun A => (hg A).2,hp,hl.1,hl.2.1,hl.2.2⟩

theorem presieving_squarefree (H : Finset ℕ) (x : ℕ) : Squarefree (Mass.W H x) := by
  unfold Mass.W PrimeGap186.presievingModulus
  apply PrimeGap186.squarefree_prime_prod
  intro p hp
  exact PrimeGap186.presieve_factor_prime H x hp

theorem wheel_marks_eventually (H : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, ∀ z ∈ RoughInteger.marks x (Mass.W H x), z < δ := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (PrimeGap186.eventually_presieving_factor_lt_rpow H δ hδ)] with x hx hp
  have hp' : ∀ p ∈ (Mass.W H x).primeFactors, (p : ℝ) < (x : ℝ)^δ := by
    simpa only [Mass.W] using hp
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  have hr := hp' p hp
  have hx0 : (0 : ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hr' : Real.log (p : ℝ) < Real.log ((x : ℝ)^δ) :=
    (Real.log_lt_log_iff (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
      (Real.rpow_pos_of_pos hx0 δ)).mpr hr
  rw [Real.log_rpow hx0] at hr'
  exact (div_lt_iff₀ (Real.log_pos (by exact_mod_cast hx))).mpr hr'

theorem W_log (H : Finset ℕ) : ∀ᶠ x : ℕ in atTop, (Mass.W H x : ℝ) ≤ Real.log x := by
  simpa only [Mass.W,one_mul] using (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (PrimeGap186.presieving_le_mul_log_eventually H 1 zero_lt_one)

theorem loglog_div_log_zero :
    Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).tendsto_div_nhds_zero
  simpa [Function.comp_def] using h

theorem wheel_mass_eventually (H : Finset ℕ) :
    ∀ᶠ x : ℕ in atTop, mass (RoughInteger.marks x (Mass.W H x)) ≤ 0.000001 := by
  have hs := (loglog_div_log_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (gt_mem_nhds (show (0 : ℝ) < 0.000001 by norm_num))
  filter_upwards [eventually_gt_atTop 1,W_log H,hs] with x hx hw hs
  rw [marks_mass_log hx (presieving_squarefree H x)]
  have hlog : Real.log (Mass.W H x) ≤ Real.log (Real.log x) :=
    Real.log_le_log (by exact_mod_cast Mass.W_positive H x) hw
  exact (div_le_div_of_nonneg_right hlog (Real.log_pos (by exact_mod_cast hx)).le).trans hs.le

theorem actual_wheel_eventually (H : Finset ℕ) :
    ∀ᶠ x : ℕ in atTop, 1 < x ∧ Squarefree (Mass.W H x) ∧
      (∀ z ∈ RoughInteger.marks x (Mass.W H x), z ≤ 0.000003) ∧
      mass (RoughInteger.marks x (Mass.W H x)) ≤ 0.000001 := by
  filter_upwards [eventually_gt_atTop 1,wheel_marks_eventually H (by norm_num : (0:ℝ) < 0.000003),
    wheel_mass_eventually H] with x hx hp hm
  exact ⟨hx,presieving_squarefree H x,fun z hz => (hp z hz).le,hm⟩

def RealHit (j k : ℕ) (u v : Item i x w) (e : Hits x w) : Prop :=
  coeff trial (GateAuditSel.smallSlot j) u ≠ 0 ∧
    coeff trial (GateAuditSel.smallSlot k) v ≠ 0 ∧
    amp (key u) (key v) e ≠ 0 ∧ compatible (key u) (key v) e

theorem realHit_of_term_nonzero {j k : ℕ} {u v : Item i x w} {e : Hits x w} {z : ℝ}
    (h : coeff trial (GateAuditSel.smallSlot j) u * coeff trial (GateAuditSel.smallSlot k) v *
      amp (key u) (key v) e * z ≠ 0) (hc : compatible (key u) (key v) e) :
    RealHit j k u v e := by
  have h3 := left_ne_zero_of_mul h
  have h2 := left_ne_zero_of_mul h3
  exact ⟨left_ne_zero_of_mul h2,right_ne_zero_of_mul h2,right_ne_zero_of_mul h3,hc⟩

theorem exists_inner_realHit_certificate {j k : ℕ} {u v : Item i x w} {e : Hits x w}
    (hx : 1 < x) (hwSq : Squarefree w) (h : RealHit j k u v e)
    (hj : j ≤ 26248) (hk : k ≤ 26248)
    (hw : ∀ z ∈ RoughInteger.marks x w, z ≤ 0.000003)
    (hwMass : mass (RoughInteger.marks x w) ≤ 0.000001) :
    ∃ (u v : Item i x w) (e : Hits x w), RealHit j k u v e ∧
      Squarefree (modulus e) ∧
      (∀ A : ℝ, MissingMacro.GateAudit.Reserved.Gate
        (RoughInteger.marks x (modulus e)) 0.524960 A 0.000003) ∧
      mass (RoughInteger.marks x (product e)) ≤ 0.524960 ∧
      microFloor (physical x (product e)) ≤ physical x (modulus e) ∧
      physical x (modulus e) ≤ microFloor (physical x (product e)) + 0.000004 ∧
      physical x (modulus e) < 0.539 := by
  exact ⟨u,v,e,h,inner_modulus_certificate hx hwSq h.1 h.2.1 h.2.2.1 h.2.2.2 hj hk hw hwMass⟩

theorem exists_single_realHit_certificate {j k a : ℕ} {u v : Item i x w} {e : Hits x w}
    (hx : 1 < x) (hwSq : Squarefree w) (h : RealHit j k u v e)
    (hj : j ≤ 26248) (hk : 26249 ≤ k) (hk' : k ≤ 29140) (ha18 : a < 18)
    (hjk : 10*j+10*k ≤ RoughPrice.sectionT a)
    (hw : ∀ z ∈ RoughInteger.marks x w, z ≤ 0.000003)
    (hwMass : mass (RoughInteger.marks x w) ≤ 0.000001) :
    ∃ (u v : Item i x w) (e : Hits x w), RealHit j k u v e ∧
      Squarefree (modulus e) ∧
      (∀ A : ℝ, MissingMacro.GateAudit.Reserved.Gate (RoughInteger.marks x (modulus e))
        (((RoughSchedule.grid[a]!).1 : ℝ) / 1000000) A 0.000003) ∧
      mass (RoughInteger.marks x (product e)) ≤ ((RoughSchedule.grid[a]!).1 : ℝ) / 1000000 ∧
      microFloor (physical x (product e)) ≤ physical x (modulus e) ∧
      physical x (modulus e) ≤ microFloor (physical x (product e)) + 0.000004 ∧
      physical x (modulus e) < 0.539 := by
  exact ⟨u,v,e,h,single_modulus_certificate hx hwSq h.1 h.2.1 h.2.2.1 h.2.2.2
    hj hk hk' ha18 hjk hw hwMass⟩

theorem inner_realHit_eventually (H : Finset ℕ) (j k : ℕ)
    (hj : j ≤ 26248) (hk : k ≤ 26248) :
    ∀ᶠ x : ℕ in atTop, ∀ (u v : Item i x (Mass.W H x)) (e : Hits x (Mass.W H x)),
      RealHit j k u v e →
      Squarefree (modulus e) ∧
      (∀ A : ℝ, MissingMacro.GateAudit.Reserved.Gate
        (RoughInteger.marks x (modulus e)) 0.524960 A 0.000003) ∧
      mass (RoughInteger.marks x (product e)) ≤ 0.524960 ∧
      microFloor (physical x (product e)) ≤ physical x (modulus e) ∧
      physical x (modulus e) ≤ microFloor (physical x (product e)) + 0.000004 ∧
      physical x (modulus e) < 0.539 := by
  filter_upwards [actual_wheel_eventually H] with x hx
  intro u v e h
  exact inner_modulus_certificate hx.1 hx.2.1 h.1 h.2.1 h.2.2.1 h.2.2.2 hj hk hx.2.2.1 hx.2.2.2

theorem single_realHit_eventually (H : Finset ℕ) (j k a : ℕ)
    (hj : j ≤ 26248) (hk : 26249 ≤ k) (hk' : k ≤ 29140) (ha18 : a < 18)
    (hjk : 10*j+10*k ≤ RoughPrice.sectionT a) :
    ∀ᶠ x : ℕ in atTop, ∀ (u v : Item i x (Mass.W H x)) (e : Hits x (Mass.W H x)),
      RealHit j k u v e →
      Squarefree (modulus e) ∧
      (∀ A : ℝ, MissingMacro.GateAudit.Reserved.Gate (RoughInteger.marks x (modulus e))
        (((RoughSchedule.grid[a]!).1 : ℝ) / 1000000) A 0.000003) ∧
      mass (RoughInteger.marks x (product e)) ≤ ((RoughSchedule.grid[a]!).1 : ℝ) / 1000000 ∧
      microFloor (physical x (product e)) ≤ physical x (modulus e) ∧
      physical x (modulus e) ≤ microFloor (physical x (product e)) + 0.000004 ∧
      physical x (modulus e) < 0.539 := by
  filter_upwards [actual_wheel_eventually H] with x hx
  intro u v e h
  exact single_modulus_certificate hx.1 hx.2.1 h.1 h.2.1 h.2.2.1 h.2.2.2
    hj hk hk' ha18 hjk hx.2.2.1 hx.2.2.2

end
end PrimeGap37.ExtO
