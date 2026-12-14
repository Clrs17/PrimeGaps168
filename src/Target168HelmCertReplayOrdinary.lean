import Target168HelmCertReplayMother

section


/-! target168_helmcert_audit.md §11. A record of the original 37-axis
root product. Only states with at most one occurrence are used. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Ordinary
noncomputable section
open Box (Owner)
open Bridge (Tables)
open Local (Index Config positions principal)
open F3 (candidate)
open Harmonic (ownerRoot product Roots Others)
abbrev Entry (t : Tables) (x w : ℕ) := {r : Roots x // candidate t w r ≠ 0}
variable {x w : ℕ} {t : Tables}

theorem root_good (u : Entry t x w) (j : Owner) :
    Squarefree (ownerRoot (u.val j)) ∧ Nat.Coprime (ownerRoot (u.val j)) w := by
  have h := F3.permitted_of_candidate t w u.val u.property
  exact ⟨Harmonic.squarefree_axis _ _ h j,
    h.2.of_dvd_left (dvd_prod_of_mem (fun l => ownerRoot (u.val l)) (mem_univ j))⟩

theorem unique_owner (u : Entry t x w) (p : Index x w) {j k : Owner}
    (hj : p.val ∣ ownerRoot (u.val j)) (hk : p.val ∣ ownerRoot (u.val k)) : j = k := by
  by_contra h
  have hd : p.val*p.val ∣ product u.val := by
    rw [product,←mul_prod_erase _ _ (mem_univ j)]
    exact mul_dvd_mul hj (hk.trans (dvd_prod_of_mem (fun l => ownerRoot (u.val l))
      (mem_erase.mpr ⟨Ne.symm h,mem_univ k⟩)))
  exact (Local.is_prime p).ne_one (Nat.isUnit_iff.mp
    ((F3.permitted_of_candidate t w _ u.property).1 p.val hd))

def code (u : Entry t x w) : Config x w 0 := fun p =>
  (decide (p.val ∣ ownerRoot (u.val 0)),
    if e : ∃ j : Others 0, p.val ∣ ownerRoot (u.val j.val) then some e.choose else none)

theorem code_iff (u : Entry t x w) (p : Index x w) (j : Owner) :
    j ∈ positions (code u p) ↔ p.val ∣ ownerRoot (u.val j) := by
  by_cases hj : j = 0
  · subst j
    rw [Local.aux_bit,code]
    exact decide_eq_true_iff
  let k : Others 0 := ⟨j,hj⟩
  rw [Local.retained_bit (code u p) k]
  dsimp only [code]
  split_ifs with h
  · constructor
    · intro e
      change p.val ∣ ownerRoot (u.val k.val)
      rw [←Option.some.inj e]
      exact h.choose_spec
    · intro h₁
      exact congrArg some (Subtype.ext (unique_owner u p h.choose_spec h₁))
  · exact iff_of_false (by simp) (not_exists.mp h k)

theorem no_double (u : Entry t x w) (p : Index x w) : (positions (code u p)).card ≤ 1 :=
  card_le_one.mpr (fun j hj k hk =>
    unique_owner u p ((code_iff u p j).mp hj) ((code_iff u p k).mp hk))

theorem recover (u : Entry t x w) (k : Owner) :
    ∏ p : Index x w, (if k ∈ positions (code u p) then p.val else 1) =
      ownerRoot (u.val k) := by
  obtain ⟨hs,hc⟩ := root_good u k
  have eq (p : Index x w) : (if k ∈ positions (code u p) then p.val else 1) =
      if p.val ∣ ownerRoot (u.val k) then p.val else 1 :=
    if_congr (code_iff u p k) rfl rfl
  simp_rw [eq]
  exact (Period.select (Harmonic.owner_bound _) hs hc id).trans
    (Nat.prod_primeFactors_of_squarefree hs)

theorem injective (t : Tables) (x w : ℕ) : Function.Injective (@code x w t) := by
  intro u v e
  refine Subtype.ext (funext fun k => Mass.owner_inj x ?_)
  rw [←recover u k,←recover v k,e]

theorem factors (u : Entry t x w) {M : Type*} [CommMonoid M] (f : ℕ → Owner → M) :
    ∏ p : Index x w, ∏ j ∈ positions (code u p), f p.val j =
      ∏ k : Owner, ∏ p ∈ (ownerRoot (u.val k)).primeFactors, f p k := by
  have hs (p : Index x w) :
      ∏ j ∈ positions (code u p), f p.val j =
        ∏ k : Owner, if p.val ∣ ownerRoot (u.val k) then f p.val k else 1 := by
    rw [←prod_filter]
    exact prod_congr (Finset.ext fun j => by simp [code_iff]) (fun _ _ => rfl)
  simp_rw [hs]
  rw [prod_comm]
  exact prod_congr rfl fun k _ => Period.select (Harmonic.owner_bound _) (root_good u k).1
    (root_good u k).2 (fun p => f p k)

theorem pointwise (u : Entry t x w) (n : ℕ) :
    Period.value (code u) n = Harmonic.full n u.val := by
  simp only [Period.value,Local.actual]
  exact factors u (fun p j => Harmonic.contrast p n j)

def phi (r : Roots x) : ℝ := ∏ j, ((ownerRoot (r j)).totient:ℝ)

theorem totients (u : Entry t x w) :
    ∏ p : Index x w, ∏ _j ∈ positions (code u p), ((p.val:ℝ)-1) = phi u.val := by
  refine (factors u (fun p _ => ((p:ℝ)-1))).trans ?_
  exact prod_congr rfl fun k _ => (Harmonic.totient_factor (root_good u k).1).symm

theorem on_diagonal (u : Entry t x w) :
    principal (code u) (code u) = 1 / phi u.val := by
  rw [principal,←totients u,one_div,←prod_inv_distrib]
  exact prod_congr rfl fun p _ => by simp only [Local.D,ite_true,Finset.prod_const,one_div]

theorem off_diagonal {u v : Entry t x w} (hne : u ≠ v) :
    principal (code u) (code v) = 0 := by
  have he : ∃ p, code u p ≠ code v p := by
    by_contra! h
    exact hne (injective t x w (funext h))
  obtain ⟨p,hp⟩ := he
  exact prod_eq_zero (mem_univ p) (by simp [Local.D,hp])

#print axioms root_good
#print axioms unique_owner
#print axioms code_iff
#print axioms no_double
#print axioms recover
#print axioms injective
#print axioms factors
#print axioms pointwise
#print axioms totients
#print axioms on_diagonal
#print axioms off_diagonal
end
end PrimeGap37.Helmert.Ordinary

end

section


/-! target168_helmcert_audit.md §11. The bounded finite profile of the
fixed projected F3, and the count of actual nonzero 37-root entries. -/
open Finset PrimeGap186
open scoped Classical
namespace PrimeGap37.Helmert.Ordinary
noncomputable section
open Box (Owner)
open Bridge (Tables)
open Harmonic (Roots ownerRoot BR)
open Mass (fullMass Q)
open F3 (labels candidate)
variable {x w : ℕ} {t : Tables}

abbrev Cell := Owner → Fin 8155
def cellWeight (a : Cell) : ℝ :=
  |F3.factor (fun i => (a i).val)| * ∑ j : Fin 3, |F3.polynomial j (fun i => (a i).val)|
def oldBound : ℝ := sSup (Set.range cellWeight)

theorem cell_nonneg (a : Cell) : 0 ≤ cellWeight a :=
  mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

theorem cell_bound (a : Cell) : cellWeight a ≤ oldBound :=
  le_csSup (Set.finite_range cellWeight).bddAbove (Set.mem_range_self a)

theorem old_nonneg : 0 ≤ oldBound := (cell_nonneg (fun _ => 0)).trans (cell_bound _)

theorem old_bound (w : ℕ) (r : Roots x) : |F3.projected w r| ≤ oldBound := by
  by_cases hv : F3.projected w r = 0
  · rw [hv,abs_zero]
    exact old_nonneg
  obtain ⟨hp,hh,hs,_⟩ := F3.projected_support w r hv
  let a : Cell := fun k => ⟨labels r k,
    (single_le_sum (f:=labels r) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans_lt hs⟩
  refine le_trans ?_ (cell_bound a)
  rw [F3.projected,ite_eq_left (And.intro hp hh),F3.raw,ite_eq_left hs,abs_mul,cellWeight]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => ?_)) (abs_nonneg _)
  split_ifs
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

theorem uniform (t : Tables) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x w : ℕ, ∀ r : Roots x, |candidate t w r| ≤ C := by
  obtain ⟨D,hD,h⟩ := Period.value_bound t
  refine ⟨oldBound+D,add_nonneg old_nonneg hD,fun x w r => ?_⟩
  refine le_trans (abs_sub _ _) (add_le_add (old_bound w r) ?_)
  rw [Harmonic.value]
  split_ifs
  · exact h _
  · rw [abs_zero]
    exact hD

theorem phi_pos (r : Roots x) : 0 < phi r := by
  refine prod_pos fun k _ => Nat.cast_pos.mpr (Nat.totient_pos.mpr ?_)
  exact Nat.succ_pos _

theorem phi_le (r : Roots x) : phi r ≤ (Harmonic.product r:ℝ) := by
  rw [Harmonic.product,Nat.cast_prod]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_le.mpr (Nat.totient_le _))

theorem supported (u : Entry t x w) (hx : 1 < x) :
    1 ≤ (x:ℝ)^(0.499995:ℝ) * (phi u.val)⁻¹ := by
  rw [←div_eq_mul_inv,one_le_div₀ (phi_pos _)]
  refine (phi_le _).trans ((F3.candidate_bound t u.val hx u.property).trans ?_)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx.le) (by norm_num)

theorem active_mass (t : Tables) (w : ℕ) (hx : 1 < x) :
    (∑ u : Entry t x w, (phi u.val)⁻¹) ≤ (fullMass x w)^37 := by
  let e := fun u : Entry t x w => fun j : Owner =>
    (⟨ownerRoot (u.val j), Mass.permitted_Q hx _ (F3.permitted_of_candidate t w _ u.property) j⟩ :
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

theorem entry_count (t : Tables) (w : ℕ) (hx : 1 < x) :
    (∑ _ : Entry t x w, (1:ℝ)) ≤ (x:ℝ)^(0.499995:ℝ) * (fullMass x w)^37 := by
  refine le_trans (sum_le_sum fun u _ => supported u hx) ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (active_mass t w hx) (by positivity)

def weight (u : Entry t x w) : ℝ := (BR x w)⁻¹^37 * candidate t w u.val
def normOne (t : Tables) (x w : ℕ) : ℝ := ∑ u : Entry t x w, |weight u|

theorem weight_bound (t : Tables) (hx : 1 < x) (hw : 0 < w) {C : ℝ}
    (hf : ∀ r : Roots x, |candidate t w r| ≤ C) (u : Entry t x w) :
    |weight u| ≤ (BR x w)⁻¹^37 * C := by
  have hB := Harmonic.BR_pos hx hw
  rw [weight,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hf _) (by positivity)

theorem normOne_bound (t : Tables) (hx : 1 < x) (hw : 0 < w)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ r : Roots x, |candidate t w r| ≤ C) :
    normOne t x w ≤ (x:ℝ)^(0.499995:ℝ) * C * (fullMass x w / BR x w)^37 := by
  have hB := Harmonic.BR_pos hx hw
  let A := (BR x w)⁻¹^37 * C
  calc
    normOne t x w ≤ ∑ _ : Entry t x w, 1*A :=
      sum_le_sum fun u _ => by rw [one_mul]; exact weight_bound t hx hw hf u
    _ ≤ (x:ℝ)^(0.499995:ℝ) * (fullMass x w)^37 * A := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (entry_count t w hx) (by unfold A; positivity)
    _ = _ := by
      unfold A
      field_simp

#print axioms cell_nonneg
#print axioms old_nonneg
#print axioms cell_bound
#print axioms old_bound
#print axioms uniform
#print axioms phi_pos
#print axioms phi_le
#print axioms supported
#print axioms active_mass
#print axioms entry_count
#print axioms weight_bound
#print axioms normOne_bound
end
end PrimeGap37.Helmert.Ordinary

end

section


/-! target168_helmcert_audit.md §11. Exact ordinary squared interval,
its period expression, principal part, and the two separate errors. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Ordinary
noncomputable section
open Box (Owner)
open Bridge (Tables)
open Local (Index Config actualKernel principal overlapError)
open F3 (candidate revised)
open Harmonic (Roots BR Dscale wheel)
open Mass (fullMass)
variable {x w : ℕ} {t : Tables}

theorem entry_sum (f : Roots x → ℝ) (hf : ∀ r, candidate t w r = 0 → f r = 0) :
    ∑ u : Entry t x w, f u.val = ∑ r : Roots x, f r := by
  refine sum_bij_ne_zero (fun u _ _ => u.val) (fun _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ e => Subtype.ext e) ?_ (fun _ _ _ => rfl)
  intro r _ h
  exact ⟨⟨r,mt (hf r) h⟩,mem_univ _,h,rfl⟩

theorem expansion (t : Tables) (x w n : ℕ) : revised t x w n =
    ∑ u : Entry t x w, weight u * Period.value (code u) n := by
  rw [revised,←entry_sum (t:=t) (w:=w) (fun r => candidate t w r * Harmonic.full n r)
    (fun _ he => by rw [he,zero_mul]),mul_sum]
  exact sum_congr rfl fun u _ => by rw [pointwise,weight,mul_assoc]

def square (t : Tables) (x w b : ℕ) : ℝ :=
  ∑ n ∈ wheel x w b, (revised t x w n)^2
def period (t : Tables) (x w : ℕ) : ℝ :=
  ∑ u : Entry t x w, ∑ v : Entry t x w,
    weight u * weight v * actualKernel (code u) (code v)
def main (t : Tables) (x w : ℕ) : ℝ :=
  ∑ u : Entry t x w, ∑ v : Entry t x w,
    weight u * weight v * principal (code u) (code v)
def diagonal (t : Tables) (x w : ℕ) : ℝ :=
  (BR x w)⁻¹^37 * ∑ r : Roots x, (candidate t w r)^2 / phi r

theorem square_expansion (t : Tables) (x w b : ℕ) :
    square t x w b =
      ∑ u : Entry t x w, ∑ v : Entry t x w,
        weight u * weight v *
        ∑ n ∈ wheel x w b, Period.value (code u) n * Period.value (code v) n := by
  simp only [square,expansion,pow_two,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  ring

theorem main_eq (t : Tables) (x w : ℕ) :
    main t x w = (BR x w)⁻¹^37 * diagonal t x w := by
  rw [main,diagonal,←entry_sum (t:=t) (w:=w) (fun r => (candidate t w r)^2 / phi r)
    (fun _ he => by rw [he]; simp),mul_sum,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single u]
  · rw [on_diagonal,weight]
    ring
  · exact fun v _ hv => by rw [off_diagonal hv.symm,mul_zero]
  · simp

theorem main_normalized (t : Tables) (hx : 1 < x) (hw : 0 < w) :
    (x:ℝ)/w * main t x w / Dscale x w = diagonal t x w := by
  rw [main_eq,←mul_assoc]
  exact mul_div_cancel_left₀ _ (Harmonic.Dscale_pos hx hw).ne'

theorem interval_bound (t : Tables) (hw : 0 < w) (hp : ∀ p : Index x w, 168 < p.val)
    (b : ℕ) : |square t x w b - (x:ℝ)/w * period t x w| ≤
      (normOne t x w)^2 * (fullMass x w)^8 := by
  rw [square_expansion,period,normOne,pow_two,sum_mul_sum]
  simp only [mul_sum,sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [←mul_sum,mul_left_comm ((x:ℝ)/w),←mul_sub,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (Interval.value_bound (code u) (code v) hw hp b)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem active_error (t : Tables) (x w : ℕ) :
    (∑ u : Entry t x w, ∑ v : Entry t x w, Period.variation (code u) (code v)) ≤
      ∑ a : Config x w 0, ∑ b, Period.variation a b := by
  have hi := injective t x w
  refine sum_le_sum_of_injOn code hi.injOn (subset_univ _) (fun u _ => ?_) (fun a _ _ => ?_)
  · exact sum_le_sum_of_injOn code hi.injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => abs_nonneg _)
  · exact sum_nonneg fun _ _ => abs_nonneg _

theorem period_bound (t : Tables) (hx : 1 < x) (hw : 0 < w)
    (hp : ∀ p : Index x w, 168 < p.val) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ r : Roots x, |candidate t w r| ≤ C) :
    |period t x w - main t x w| ≤
      ((BR x w)⁻¹^37 * C)^2 * ((fullMass x w)^37 * overlapError x w) := by
  have hB := Harmonic.BR_pos hx hw
  rw [period,main]
  simp_rw [←sum_sub_distrib,←mul_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((active_error t x w).trans (Local.tensor 0 hp)) (sq_nonneg _))
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul,abs_mul,pow_two]
  have h := weight_bound t hx hw hf
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h u) (h v) (abs_nonneg _) (by positivity))
    (abs_nonneg _)

#print axioms entry_sum
#print axioms expansion
#print axioms square_expansion
#print axioms main_eq
#print axioms main_normalized
#print axioms interval_bound
#print axioms active_error
#print axioms period_bound
end
end PrimeGap37.Helmert.Ordinary

end

section


/-! target168_helmcert_audit.md §11. The ordinary square for the genuine
projected F3 minus the 37-axis correction has the stated harmonic diagonal
up to a vanishing error in the original ordinary scale. -/
open Finset Filter
open scoped Topology
namespace PrimeGap37.Helmert.Ordinary
noncomputable section
open Bridge (Tables rho)
open Harmonic (Roots BR Bx Dscale Pscale)
open F3 (candidate)
open Local (Index overlapError)
open Mass (fullMass W)
variable {x w : ℕ}

theorem interval_le (t : Tables) (b : ℕ) (hx : 1 < x) (hw : 0 < w)
    (hw' : (w:ℝ) ≤ Real.log x) (hp : ∀ p : Index x w, 168 < p.val)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ r : Roots x, |candidate t w r| ≤ C) :
    |square t x w b - (x:ℝ)/w * period t x w| / Dscale x w ≤ rho * Interval.envelope x w C := by
  have hn : 0 ≤ normOne t x w := sum_nonneg fun _ _ => abs_nonneg _
  have h₁ := (interval_bound t hw hp b).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (normOne_bound t hx hw hc hf) 2)
      (by positivity))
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

def envelope (x w : ℕ) (C : ℝ) : ℝ :=
  (C^2 * rho⁻¹^37) * (fullMass x w / Bx x w)^37 * overlapError x w

theorem envelope_eq (hx : 1 < x) (hw : 0 < w) (C : ℝ) :
    (x:ℝ)/w * (((BR x w)⁻¹^37 * C)^2 * ((fullMass x w)^37 * overlapError x w)) /
      Dscale x w = envelope x w C := by
  have hb := Harmonic.Bx_pos hx hw
  rw [envelope,←Harmonic.tensor_ordinary_factor hx hw]
  field_simp

theorem period_le (t : Tables) (hx : 1 < x) (hw : 0 < w)
    (hp : ∀ p : Index x w, 168 < p.val)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ r : Roots x, |candidate t w r| ≤ C) :
    (x:ℝ)/w * |period t x w - main t x w| / Dscale x w ≤ envelope x w C := by
  rw [←envelope_eq hx hw]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (period_bound t hx hw hp hc hf)
    (by positivity)) (Harmonic.Dscale_pos hx hw).le

theorem total_le (t : Tables) (b : ℕ) (hx : 1 < x) (hw : 0 < w)
    (hw' : (w:ℝ) ≤ Real.log x) (hp : ∀ p : Index x w, 168 < p.val)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ r : Roots x, |candidate t w r| ≤ C) :
    |square t x w b / Dscale x w - diagonal t x w| ≤
      rho * Interval.envelope x w C + envelope x w C := by
  refine le_trans ?_ (add_le_add (interval_le t b hx hw hw' hp hc hf)
    (period_le t hx hw hp hc hf))
  rw [←main_normalized t hx hw,←sub_div,abs_div,abs_of_pos (Harmonic.Dscale_pos hx hw),
    ←add_div]
  refine div_le_div_of_nonneg_right ?_ (Harmonic.Dscale_pos hx hw).le
  simpa only [←mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ (x:ℝ)/w by positivity)] using
    abs_sub_le (square t x w b) ((x:ℝ)/w * period t x w) ((x:ℝ)/w * main t x w)

theorem envelope_zero (K : Finset ℕ) (C : ℝ) :
    Tendsto (fun x : ℕ => envelope x (W K x) C) atTop (𝓝 0) := by
  simpa only [envelope,W,mul_zero] using
    ((((Mass.mass_limit K).pow 37).const_mul (C^2 * rho⁻¹^37)).mul (Local.overlapError_zero K))

theorem compare (t : Tables) (K : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => square t x (W K x) (b x) / Dscale x (W K x) -
      diagonal t x (W K x)) atTop (𝓝 0) := by
  obtain ⟨C,hc,hf⟩ := uniform t
  have h := ((Interval.envelope_zero K C).const_mul rho).add (envelope_zero K C)
  rw [mul_zero,zero_add] at h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 1,Interval.W_log K,Period.eventually_large K]
    with x hx hw hp
  exact total_le t (b x) hx (Mass.W_positive K x) hw hp hc (hf _ _)

#print axioms interval_le
#print axioms envelope_eq
#print axioms period_le
#print axioms total_le
#print axioms envelope_zero
#print axioms compare
end
end PrimeGap37.Helmert.Ordinary

end
