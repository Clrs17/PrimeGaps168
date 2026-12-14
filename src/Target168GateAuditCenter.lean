import Target168GateAuditSpectrum
import Target168RoughLabel
section


/-! target168_gateaudit_center.md §§1–2. Local joint hits at one
non-wheel prime. Each state's optional retained owner is the actual
translated congruence. In particular a shared hit contributes 1/(p-1)
only once, and a divisor of m forbids all hits in the unit centre. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

abbrev Key (i : Owner) := Option (Others i)
abbrev Word (x w : ℕ) (i : Owner) := Index x w → Key i
def pos (a : Key i) := positions (i:=i) (false,a)
def diag (p : ℕ) (a b : Key i) := D (i:=i) p (false,a) (false,b)
def free (p : ℕ) (a : Key i) : ℝ := 1 / ((p:ℝ)-1)^(pos a).card

def weight (p : ℕ) (a : Key i) (s : Bool) : ℝ :=
  if s then (if a = none then 0 else -(p:ℝ)/(p-1:ℝ)) else free p a

def pairOK (a b : Key i) (e : Bool × Bool) : Prop :=
  e.1 = true → e.2 = true → a = b

def density (p m : ℕ) (a b : Key i) (e : Bool × Bool) : ℝ :=
  if e = (false,false) then 1
  else if pairOK a b e ∧ ¬ p ∣ m then 1 / (p-1:ℝ) else 0

def hit (p m : ℕ) (a b : Key i) (e : Bool × Bool) :=
  weight p a e.1 * weight p b e.2 * density p m a b e

def sumHit (p m : ℕ) (a b : Key i) := ∑ e, hit p m a b e

variable [NeZero p]

def kernel (p : ℕ) [NeZero p] (m : ℕ) (a b : Key i) : ℝ :=
  if p ∣ m then free p a * free p b else unitKernel p i (pos a) (pos b)

theorem unit_right (hp : 168 < p) (i : Owner) (l : Others i) :
    unitKernel p i ∅ {l.val} = -1/(p-1:ℝ)^2 := by
  rw [GateAuditOrdinary.unit_formula hp i _ _ (by simp) (by simpa using l.property.symm)]
  norm_num

theorem sumHit_eq (hp : 168 < p) (m : ℕ) (a b : Key i) :
    sumHit p m a b = kernel p m a b := by
  have h : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h₀ : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr h.ne'
  by_cases hm : p ∣ m
  · simp [sumHit,hit,density,kernel,hm,weight]
  have he := GateAuditOrdinary.unit_empty hp i
  cases a with
  | none =>
    cases b with
    | none =>
      simp [sumHit,hit,density,Fintype.sum_prod_type,kernel,hm,weight,
        free,pos,Local.positions,he]
    | some k =>
      simp [sumHit,hit,density,pairOK,Fintype.sum_prod_type,kernel,hm,weight,
        free,pos,Local.positions,unit_right hp i k]
      field_simp
      ring
  | some l =>
    cases b with
    | none =>
      simp [sumHit,hit,density,pairOK,Fintype.sum_prod_type,kernel,hm,weight,
        free,pos,Local.positions,GateAuditOrdinary.unit_single hp i l]
      field_simp
      ring
    | some k =>
      by_cases hkl : l = k
      · subst k
        simp [sumHit,hit,density,pairOK,Fintype.sum_prod_type,kernel,hm,weight,
          free,pos,Local.positions,GateAuditOrdinary.unit_square hp i l]
        field_simp
        ring
      simp [sumHit,hit,density,pairOK,Fintype.sum_prod_type,kernel,hm,weight,
        free,pos,Local.positions,hkl,GateAuditOrdinary.unit_distinct hp i l k hkl]
      field_simp
      ring

theorem diag_nonneg (p : Index x w) (a b : Key i) : 0 ≤ diag p.val a b :=
  Local.d_pos p _ _

theorem diag_sum (p : Index x w) (i : Owner) :
    ∑ a : Key i, ∑ b, diag p.val a b = 1+36/((p.val:ℝ)-1) := by
  have h (a : Key i) : (∑ b, diag p.val a b) = free p.val a := by
    rw [sum_eq_single a]
    · simp [diag,Local.D,free,pos]
    · intro b _ hn
      simp [diag,Local.D,hn.symm]
    · simp
  simp_rw [h]
  simp [Fintype.sum_option,free,pos,Local.positions]
  ring

theorem diag_range (p : Index x w) (i : Owner) :
    1 ≤ ∑ a : Key i, ∑ b, diag p.val a b ∧
    ∑ a : Key i, ∑ b, diag p.val a b ≤ Local.localScale p.val^36 := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast (Local.is_prime p).one_lt
  have hh : (0:ℝ) < (p.val:ℝ)-1 := by linarith
  rw [diag_sum]
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/((p.val:ℝ)-1) by
    exact (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)) 36
  norm_num [Local.localScale] at h ⊢
  convert h using 1
  ring

theorem normal_entry (hp : 168 < p) (a b : Key i) :
    |unitKernel p i (pos a) (pos b) - diag p a b| ≤ 8/(p:ℝ)^2 := by
  have hp' : (168:ℝ) < p := by exact_mod_cast hp
  have h : (0:ℝ) < p := by linarith
  have h₀ : 0 < (p:ℝ)-1 := by linarith
  have h₂ := sq_nonneg ((p:ℝ)-168)
  have h₃ := pow_nonneg (show 0 ≤ (p:ℝ)-168 by linarith) 3
  cases a with
  | none =>
    cases b with
    | none =>
      simp [pos,diag,Local.D,Local.positions,GateAuditOrdinary.unit_empty hp]
      positivity
    | some k =>
      simp [pos,diag,Local.D,Local.positions,unit_right hp i k,abs_le]
      constructor <;> field_simp <;> linarith
  | some l =>
    cases b with
    | none =>
      simp [pos,diag,Local.D,Local.positions,GateAuditOrdinary.unit_single hp i l,abs_le]
      constructor <;> field_simp <;> linarith
    | some k =>
      by_cases hl : l = k
      · subst k
        simp [pos,diag,Local.D,Local.positions,GateAuditOrdinary.unit_square hp i l,abs_le]
        constructor <;> field_simp <;> linarith
      simp [pos,diag,Local.D,Local.positions,hl,GateAuditOrdinary.unit_distinct hp i l k hl,abs_le]
      constructor <;> field_simp <;> linarith

omit [NeZero p] in
theorem exceptional_entry (hp : 168 < p) (a b : Key i) :
    |free p a * free p b - diag p a b| ≤ 2/(p:ℝ) := by
  have hp' : (168:ℝ) < p := by exact_mod_cast hp
  have h : (0:ℝ) < p := by linarith
  have h₀ : 0 < (p:ℝ)-1 := by linarith
  have h₂ := sq_nonneg ((p:ℝ)-168)
  cases a with
  | none =>
    cases b with
    | none => simp [free,pos,diag,Local.D,Local.positions]; positivity
    | some k =>
      simp [free,pos,diag,Local.D,Local.positions,abs_of_pos h₀]
      field_simp
      linarith
  | some l =>
    cases b with
    | none =>
      simp [free,pos,diag,Local.D,Local.positions,abs_of_pos h₀]
      field_simp
      linarith
    | some k =>
      by_cases hl : l = k
      · subst k
        simp [free,pos,diag,Local.D,Local.positions,abs_le]
        constructor <;> field_simp <;> linarith
      simp [free,pos,diag,Local.D,Local.positions,hl,abs_of_pos h₀]
      field_simp
      linarith

def budget (p m : ℕ) : ℝ :=
  128*37^2/(p:ℝ)^2 + if p ∣ m then (2:ℝ)*37^2/p else 0

theorem total_entry (hp : 168 < p) (m : ℕ) (i : Owner) :
    ∑ a : Key i, ∑ b, |kernel p m a b - diag p a b| ≤ budget p m := by
  have h : Fintype.card (Key i) = 37 := by simp [Key]
  by_cases hm : p ∣ m
  · refine (sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ)
      (fun b _ => show |kernel p m a b - diag p a b| ≤ 2/(p:ℝ) from by
        rw [kernel,ite_eq_left hm]; exact exceptional_entry hp a b))).trans ?_
    rw [budget,ite_eq_left hm]
    simp only [sum_const,card_univ,h,nsmul_eq_mul]
    refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
    norm_num
    ring
  refine (sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ)
    (fun b _ => show |kernel p m a b - diag p a b| ≤ 8/(p:ℝ)^2 from by
      rw [kernel,ite_eq_right hm]; exact normal_entry hp a b))).trans ?_
  rw [budget,ite_eq_right hm,add_zero]
  simp only [sum_const,card_univ,h,nsmul_eq_mul]
  norm_num
  simp only [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

#print axioms unit_right
#print axioms sumHit_eq
#print axioms diag_nonneg
#print axioms diag_sum
#print axioms diag_range
#print axioms normal_entry
#print axioms exceptional_entry
#print axioms total_entry
end
end PrimeGap37.GateAuditCenter

end
section


/-! target168_gateaudit_center.md §2. Uniform perturbation of the actual
unit centre, without discarding its coprimality mask on the rough label. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

def scale (x w : ℕ) :=
  128*37^2*(∑ p ∈ Local.primes x w, 1/(p:ℝ)^2) + 11*(2*37^2/(x:ℝ)^(0.089:ℝ))

def envelope (x w : ℕ) := Real.exp (scale x w)-1
def matrix (m : ℕ) (a b : Word x w i) := ∏ p : Index x w, kernel p.val m (a p) (b p)
def independent (a b : Word x w i) := ∏ p : Index x w, diag p.val (a p) (b p)

theorem envelope_nonneg (x w : ℕ) : 0 ≤ envelope x w := by
  apply sub_nonneg.mpr
  apply Real.one_le_exp
  unfold scale
  positivity

theorem envelope_zero (H : Finset ℕ) :
    Tendsto (fun x : ℕ => envelope x (W H x)) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 0.089 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h : Tendsto (fun x : ℕ => 2*37^2/(x:ℝ)^(0.089:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  simpa only [envelope,scale,W,Real.exp_add,Local.overlapError,sub_add_cancel,zero_add,
    mul_zero,Real.exp_zero,mul_one,sub_self] using
    ((((Local.overlapError_zero H).add_const 1).mul (h.const_mul 11).rexp).sub_const 1)

theorem budget_nonneg (p m : ℕ) : 0 ≤ budget p m := by
  unfold budget
  split_ifs <;> positivity

theorem budget_sum (hm : many x m) (hc : m.primeFactors.card ≤ 11)
    (h₀ : 1 < x) (w : ℕ) : ∑ p : Index x w, budget p.val m ≤ scale x w := by
  have hx : 0 < (x:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h₀
  let f := fun p : ℕ => (2:ℝ)*37^2/p
  have hb : (∑ p ∈ (Local.primes x w).filter (fun p => p ∣ m), f p) ≤
      11*(2*37^2/(x:ℝ)^(0.089:ℝ)) := by
    have hs : (Local.primes x w).filter (fun p => p ∣ m) ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Local.is_prime ⟨p,h⟩,h',hm.1.ne'⟩
    refine (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by unfold f; positivity)).trans ?_
    refine (sum_le_sum (s:=m.primeFactors) (g:=fun _ => 2*37^2/(x:ℝ)^(0.089:ℝ)) ?_).trans ?_
    · intro p hp
      have hd : ⌊(x:ℝ)^(0.089:ℝ)⌋₊ < p := hm.2.2 p hp
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((Nat.floor_lt (by positivity)).mp hd).le
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  rw [sum_filter] at hb
  rw [Finset.sum_coe_sort (Local.primes x w) (fun p => budget p m),scale]
  simp only [budget,Finset.sum_add_distrib]
  rw [mul_sum]
  apply add_le_add _ hb
  exact le_of_eq (sum_congr rfl (fun p _ => by ring))

theorem tensor (i : Owner) (hx : 1 < x) (hp : ∀ p : Index x w, 168 < p.val)
    (hm : many x m) (hc : m.primeFactors.card ≤ 11) :
    (∑ a : Word x w i, ∑ b, |matrix m a b - independent a b|) ≤
      (fullMass x w)^36 * envelope x w := by
  refine (PrimeGap186.auxiliary_tensor_perturbation
    (fun p : Index x w => @kernel i p.val _ m) (fun p : Index x w => @diag i p.val)
    (fun p => budget p.val m) (fun p a b => diag_nonneg p a b)
    (fun p => budget_nonneg p.val m) (fun p => (diag_range p i).1)
    (fun p => total_entry (hp p) m i)).trans ?_
  have he : 0 ≤ Real.exp (∑ p : Index x w, budget p.val m) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (sum_nonneg fun p _ => budget_nonneg p.val m))
  refine mul_le_mul ?_ (sub_le_sub (Real.exp_le_exp.mpr (budget_sum hm hc hx w)) le_rfl) he (by positivity)
  rw [fullMass,←Local.scale_product,←prod_pow]
  exact prod_le_prod₀ (fun p _ => zero_le_one.trans (diag_range p i).1)
    (fun p _ => (diag_range p i).2)

#print axioms PrimeGap186.auxiliary_tensor_perturbation

#print axioms envelope_nonneg
#print axioms envelope_zero
#print axioms budget_nonneg
#print axioms budget_sum
#print axioms tensor
end
end PrimeGap37.GateAuditCenter

end
section


/-! target168_gateaudit_center.md §§1–2. The true retained arrays use
exactly one optional owner at each prime (no auxiliary). We reuse the
existing Entry coding by pinning the detected axis to its unit integer. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

open GateAuditCRT (Entry code)
abbrev Item (i : Owner) (x w : ℕ) := {u : Entry i x w // ownerRoot (u.val i) = 1}
def roots (u : Item i x w) := remove i u.val.val
def key (u : Item i x w) : Word x w i := fun p => (code u.val p).2
def coeff (t : Trial) (a : Slot) (u : Item i x w) := base t i a x w (roots u)
def localValue (p n : ℕ) (a : Key i) := ∏ k ∈ pos a, Harmonic.contrast p n k
def value (n : ℕ) (a : Word x w i) := ∏ p : Index x w, localValue p.val n (a p)

theorem roots_injective (i : Owner) (x w : ℕ) :
    Function.Injective (@roots x w i) := by
  intro u v h
  have hd := Mass.owner_inj x (u.property.trans v.property.symm)
  apply Subtype.ext
  apply Subtype.ext
  rw [←GateAuditCRT.split_root i u.val.val,←GateAuditCRT.split_root i v.val.val,hd]
  exact congrArg (restore i (v.val.val i)) h

theorem unit_bit (u : Item i x w) (p : Index x w) :
    code u.val p = (false,key u p) := by
  have h : i ∉ positions (code u.val p) := by
    rw [GateAuditCRT.code_iff,u.property]
    exact (Local.is_prime p).not_dvd_one
  rw [Local.aux_bit] at h
  exact Prod.ext (Bool.eq_false_iff.mpr h) rfl

theorem key_iff (u : Item i x w) (p : Index x w) (k : Others i) :
    key u p = some k ↔ p.val ∣ ownerRoot (roots u k) := by
  rw [key,←Local.retained_bit]
  exact GateAuditCRT.code_iff u.val p k.val

theorem key_injective (i : Owner) (x w : ℕ) :
    Function.Injective (@key x w i) := by
  intro u v e
  refine Subtype.ext (GateAuditCRT.injective i x w (funext fun p => ?_))
  rw [unit_bit u,unit_bit v,e]

theorem independent_eq (u : Item i x w) :
    independent (key u) (key u) = 1 / phiRet (roots u) := by
  have h := GateAuditCRT.on_diagonal u.val
  have e : GateAuditSource.phi u.val.val = phiRet (roots u) := by
    have he := GateAuditCRT.phi_restore i (roots u) (u.val.val i)
    rw [show restore i (u.val.val i) (roots u) = u.val.val from GateAuditCRT.split_root i _,
      u.property,Nat.totient_one,Nat.cast_one,one_mul] at he
    exact he
  rw [←e,←h,Local.principal,independent]
  exact prod_congr rfl fun p _ => by rw [unit_bit u]; rfl

theorem independent_off {u v : Item i x w} (hne : u ≠ v) :
    independent (key u) (key v) = 0 := by
  have h := GateAuditCRT.off_diagonal (u:=u.val) (v:=v.val)
    (fun e => hne (Subtype.ext e))
  rw [←h,Local.principal,independent]
  exact prod_congr rfl fun p _ => by rw [unit_bit u,unit_bit v]; rfl

theorem key_value (u : Item i x w) (n : ℕ) : value n (key u) = retained i n (roots u) := by
  have h := GateAuditCRT.pointwise u.val n
  rw [Harmonic.separate i,u.property,show Harmonic.localProduct 1 n i = 1 by
    simp [Harmonic.localProduct],one_mul] at h
  refine Eq.trans ?_ h
  rw [value,Period.value]
  exact prod_congr rfl fun p _ => by rw [unit_bit u,Local.actual]; rfl

theorem item_exists (t : Trial) (a : Slot) (hx : 1 < x) (hw : 0 < w)
    {r : Ret i x} (hr : base t i a x w r ≠ 0) : ∃ u : Item i x w, roots u = r := by
  obtain ⟨d,hd⟩ := Mass.owner_exists zero_lt_one hx
  let c : Slot := ⟨a.j,a.check,.small⟩
  have h1 : ownerRoot d ∈ GateAuditOrdinary.indices x w c.a :=
    GateAuditOrdinary.indices_iff.mpr (by rw [hd]; exact
      ⟨⟨le_rfl,(GateAuditOrdinary.cut_bounds hx c.a).1⟩,squarefree_one,Nat.coprime_one_left _⟩)
  have hc : GateAuditCRT.coeff t i w (restore i d r) c.leg ≠ 0 := by
    rw [GateAuditCRT.restore_coeff,ite_eq_left h1]
    exact mul_ne_zero (div_ne_zero (Harmonic.BR_pos hx hw).ne'
      (GateAuditOrdinary.G_pos hx w c.a).ne') hr
  have ha : GateAuditCRT.allowed c.leg := by
    simp [c,GateAuditCRT.Slot.leg,GateAuditCRT.allowed]
  exact ⟨⟨⟨restore i d r,GateAuditCRT.coeff_fits t i hx ha hc⟩,
    (congrArg ownerRoot (Harmonic.restore_value i d r)).trans hd⟩,Harmonic.remove_restore _ _ _⟩

theorem item_sum (i : Owner) (w : ℕ) (f : Ret i x → ℝ)
    (h : ∀ r, f r ≠ 0 → ∃ u : Item i x w, roots u = r) :
    ∑ u : Item i x w, f (roots u) = ∑ r, f r := by
  refine sum_bij_ne_zero (fun u _ _ => roots u) (fun _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ e => roots_injective i x w e) ?_ (fun _ _ _ => rfl)
  intro r _ hr
  obtain ⟨u,rfl⟩ := h r hr
  exact ⟨u,mem_univ _,hr,rfl⟩

theorem masked_eq (t : Trial) (i : Owner) (a : Slot) (hx : 1 < x) (hw : 0 < w) (n : ℕ) :
    masked t i a x w n = (BR x w)⁻¹^36 *
      ∑ u : Item i x w, coeff t a u * value n (key u) := by
  rw [masked,←item_sum i w (fun r : Ret i x => base t i a x w r * retained i n r)
    (fun _ he => item_exists t a hx hw (left_ne_zero_of_mul he))]
  simp only [key_value,coeff]

def centered (t : Trial) (i : Owner) (a b : Slot) (x w m : ℕ) :=
  (BR x w)⁻¹^36 * ∑ u : Item i x w, ∑ v : Item i x w,
    coeff t a u * coeff t b v * matrix m (key u) (key v)
def main (t : Trial) (i : Owner) (a b : Slot) (x w : ℕ) :=
  (BR x w)⁻¹^36 * ∑ u : Item i x w, ∑ v : Item i x w,
    coeff t a u * coeff t b v * independent (key u) (key v)

theorem main_eq (s : Spec d) (i : Owner) (a b : Slot) (hx : 1 < x) (hw : 0 < w) :
    main s.t i a b x w =
      if a.j = b.j then GateAuditRestore.erasedMass s i a.j (a.check || b.check) x w else 0 := by
  have h (u : Item i x w) :
      (∑ v : Item i x w, coeff s.t a u * coeff s.t b v * independent (key u) (key v)) =
        base s.t i a x w (roots u) * base s.t i b x w (roots u) / phiRet (roots u) := by
    rw [sum_eq_single u]
    · rw [independent_eq,coeff,coeff,←mul_div_assoc,mul_one]
    · exact fun v _ hv => by rw [independent_off hv.symm,mul_zero]
    · simp
  rw [main]
  simp_rw [h]
  rw [item_sum i w (fun r => base s.t i a x w r * base s.t i b x w r / phiRet r)
    (fun _ he => item_exists s.t a hx hw (fun hh => he (by rw [hh,zero_mul,zero_div])))]
  simp_rw [GateAuditCRT.base_pair]
  by_cases hj : a.j = b.j
  · simp [hj,GateAuditRestore.erasedMass]
  simp [hj]

#print axioms roots_injective
#print axioms unit_bit
#print axioms key_iff
#print axioms key_injective
#print axioms independent_eq
#print axioms independent_off
#print axioms key_value
#print axioms item_exists
#print axioms item_sum
#print axioms masked_eq
#print axioms main_eq
end
end PrimeGap37.GateAuditCenter

end
section


/-! target168_gateaudit_center.md §2. A uniform retained-pair limit
on every actual strictly rough shifted integer. No distribution theorem
is assumed in the comparison of the true unit centre with the diagonal. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

open GateAuditOrdinary (mother)
open Bridge (rho)

def ratio (x w : ℕ) := fullMass x w / BR x w
def err (C : ℝ) (x w : ℕ) := ((C * ratio x w)^2 * ratio x w ^ 36) * envelope x w
def diagonal (s : Spec d) (i : Owner) (a b : Slot) : ℝ :=
  if a.j = b.j then (rho^38)⁻¹ * GateAuditLimit.physicalJ s i a.j (a.check || b.check) else 0

theorem ratio_pos (hx : 1 < x) (hw : 0 < w) : 0 < ratio x w :=
  div_pos (PrimeGap186.harmonic_fragment_mass_pos _ _ _) (Harmonic.BR_pos hx hw)

theorem ratio_limit (H : Finset ℕ) :
    Tendsto (fun x : ℕ => ratio x (W H x)) atTop (𝓝 (Real.exp Real.eulerMascheroniConstant / rho)) := by
  simpa only [ratio,BR,div_mul_eq_div_div_swap] using (Mass.mass_limit H).div_const rho

theorem err_zero (H : Finset ℕ) (C : ℝ) :
    Tendsto (fun x : ℕ => err C x (W H x)) atTop (𝓝 0) := by
  have h := ratio_limit H
  simpa only [err,mul_zero] using (((h.const_mul C).pow 2).mul (h.pow 36)).mul (envelope_zero H)

theorem coeff_bound (t : Trial) (a : Slot) (u : Item i x w)
    (hx : 1 < x) (hw : 0 < w) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ r, |mother t w (x:=x) r| ≤ C) :
    |coeff t a u| ≤ C * ratio x w := by
  rw [coeff,base]
  split_ifs
  · refine (GateAuditCRT.erasure_bound t i hx hw hc hf _).trans (le_of_eq ?_)
    rw [ratio]
    ring
  rw [abs_zero]
  exact mul_nonneg hc (ratio_pos hx hw).le

theorem error_sum (i : Owner) (m x w : ℕ) :
    (∑ u : Item i x w, ∑ v : Item i x w,
      |matrix m (key u) (key v) - independent (key u) (key v)|) ≤
      ∑ a : Word x w i, ∑ b, |matrix m a b - independent a b| := by
  have hi := key_injective i x w
  refine sum_le_sum_of_injOn key hi.injOn (subset_univ _) (fun u _ => ?_) (fun a _ _ => ?_)
  · exact sum_le_sum_of_injOn key hi.injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => abs_nonneg _)
  exact sum_nonneg fun _ _ => abs_nonneg _

theorem centered_error (t : Trial) (i : Owner) (a b : Slot)
    (hx : 1 < x) (hw : 0 < w) (hp : ∀ p : Index x w, 168 < p.val)
    (hm : many x m) (hcard : m.primeFactors.card ≤ 11)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ r, |mother t w (x:=x) r| ≤ C) :
    |centered t i a b x w m - main t i a b x w| ≤ err C x w := by
  have hB := Harmonic.BR_pos hx hw
  have hE : err C x w =
      (BR x w)⁻¹^36 * ((C * ratio x w)^2 * ((fullMass x w)^36 * envelope x w)) := by
    rw [err,ratio,div_pow,div_eq_mul_inv]
    ring
  rw [centered,main,←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (BR x w)⁻¹^36),hE]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [←sum_sub_distrib,←mul_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((error_sum i m x w).trans
    (tensor i hx hp hm hcard)) (sq_nonneg _))
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul,abs_mul,pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (coeff_bound t a u hx hw hc hf) (coeff_bound t b v hx hw hc hf)
      (abs_nonneg _) (mul_nonneg hc (ratio_pos hx hw).le)) (abs_nonneg _)

theorem main_limit (s : Spec d) (i : Owner) (a b : Slot) (H : Finset ℕ) :
    Tendsto (fun x : ℕ => main s.t i a b x (W H x)) atTop (𝓝 (diagonal s i a b)) := by
  by_cases hj : a.j = b.j
  · rw [diagonal,ite_eq_left hj]
    apply (GateAuditRestore.erased_limit s H i a.j (a.check || b.check)).congr'
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [main_eq s i a b hx (Mass.W_positive H x),ite_eq_left hj]
  rw [diagonal,ite_eq_right hj]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [main_eq s i a b hx (Mass.W_positive H x),ite_eq_right hj]

theorem uniform_center (s : Spec d) (i : Owner) (a b : Slot) (H : Finset ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ m, many x m →
      |centered s.t i a b x (W H x) m - diagonal s i a b| < ε := by
  obtain ⟨C,hc,hf⟩ := GateAuditCRT.mother_uniform s.t
  filter_upwards [eventually_gt_atTop 1,Period.eventually_large H,GateAuditSel.card_eventually,
    (err_zero H C).eventually (gt_mem_nhds (half_pos he)),
    Metric.tendsto_nhds.mp (main_limit s i a b H) _ (half_pos he)] with x hx hp hk h1 h2
  intro m hm
  rw [Real.dist_eq] at h2
  rw [←add_halves ε]
  exact (abs_sub_le _ _ _).trans_lt (add_lt_add
    ((centered_error s.t i a b hx (Mass.W_positive H x) hp hm (hk m hm) hc (hf x _)).trans_lt h1)
    h2)

#print axioms PrimeGap186.harmonic_fragment_mass_pos

#print axioms ratio_pos
#print axioms ratio_limit
#print axioms err_zero
#print axioms coeff_bound
#print axioms error_sum
#print axioms centered_error
#print axioms main_limit
#print axioms uniform_center
end
end PrimeGap37.GateAuditCenter

end
section


/-! target168_gateaudit_center.md §1. The actual modulus is the wheel
times the union of the two sets of hit primes. Its totient appears only
once for each prime, including a common hit in the same retained axis. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

abbrev Hits (x w : ℕ) := Index x w → Bool × Bool
def support (e : Hits x w) : Finset (Index x w) := univ.filter fun p => e p ≠ (false,false)
def moduli (e : Hits x w) := (support e).image Subtype.val
def product (e : Hits x w) := ∏ p ∈ support e, p.val
def modulus (e : Hits x w) := w * product e

def compatible (a b : Word x w i) (e : Hits x w) :=
  ∀ p, pairOK (a p) (b p) (e p)
def amp (a b : Word x w i) (e : Hits x w) :=
  ∏ p : Index x w, weight p.val (a p) (e p).1 * weight p.val (b p) (e p).2
def share (m : ℕ) (a b : Word x w i) (e : Hits x w) :=
  if compatible a b e ∧ Nat.Coprime m (modulus e) then 1/(Nat.totient (modulus e):ℝ) else 0

theorem mem_support {e : Hits x w} {p : Index x w} :
    p ∈ support e ↔ e p ≠ (false,false) := by simp [support]
theorem primes (e : Hits x w) : GateAuditSel.primes (moduli e) := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  exact Local.is_prime q
theorem product_eq (e : Hits x w) : product e = GateAuditSel.prodD (moduli e) := by
  rw [GateAuditSel.prodD,moduli,prod_image Subtype.val_injective.injOn]
  rfl
theorem squarefree (e : Hits x w) : Squarefree (product e) := by
  rw [product_eq]
  exact GateAuditSel.prodD_sf (primes e)

theorem product_coprime (e : Hits x w) : Nat.Coprime (product e) w :=
  Nat.Coprime.prod_left fun p _ => (Local.is_prime p).coprime_iff_not_dvd.mpr (Local.not_dvd p)

theorem phi_eq (e : Hits x w) :
    (Nat.totient (modulus e) : ℝ) = (w.totient:ℝ) * ∏ p ∈ support e, ((p.val:ℝ)-1) := by
  rw [modulus,Nat.totient_mul (product_coprime e).symm,Nat.cast_mul,
    Harmonic.totient_factor (squarefree e),product_eq,GateAuditSel.prodD,
    Nat.primeFactors_prod (primes e),moduli,prod_image Subtype.val_injective.injOn]

theorem coprime_iff (e : Hits x w) (hm : Nat.Coprime m w) :
    Nat.Coprime m (modulus e) ↔ ∀ p ∈ support e, ¬p.val ∣ m := by
  rw [modulus,Nat.coprime_mul_iff_right,and_iff_right hm,Nat.coprime_comm,product,
    Nat.coprime_prod_left_iff]
  exact forall_congr' fun p => forall_congr' fun _ => (Local.is_prime p).coprime_iff_not_dvd

theorem match_iff (e : Hits x w) (hm : Nat.Coprime m w) (a b : Word x w i) :
    compatible a b e ∧ Nat.Coprime m (modulus e) ↔
      ∀ p ∈ support e, pairOK (a p) (b p) (e p) ∧ ¬p.val ∣ m := by
  rw [coprime_iff e hm]
  refine ⟨fun h p hp => ⟨h.1 p,h.2 p hp⟩,fun h => ⟨fun p => ?_,fun p hp => (h p hp).2⟩⟩
  by_cases he : e p = (false,false)
  · simp [he,pairOK]
  exact (h p (mem_support.mpr he)).1

theorem sum_density (m : ℕ) (e : Hits x w) (hm : Nat.Coprime m w) (a b : Word x w i) :
    (∏ p : Index x w, density p.val m (a p) (b p) (e p)) / (w.totient:ℝ) = share m a b e := by
  simp only [share,match_iff e hm]
  unfold density
  have h : (∏ p : Index x w, (if e p = (false,false) then (1:ℝ)
        else if pairOK (a p) (b p) (e p) ∧ ¬p.val ∣ m then 1/((p.val:ℝ)-1) else 0)) =
      ∏ p ∈ support e,
        if pairOK (a p) (b p) (e p) ∧ ¬p.val ∣ m then 1/((p.val:ℝ)-1) else 0 := by
    rw [support,prod_filter]
    exact prod_congr rfl fun p _ => by simp only [ite_not]
  rw [h]
  split_ifs with hgood
  · rw [prod_congr rfl (fun p hp => ite_eq_left (hgood p hp)),phi_eq,prod_div_distrib,
      prod_const_one]
    ring
  obtain ⟨p,hp⟩ := not_forall.mp hgood
  obtain ⟨hp,h⟩ := not_forall.mp hp
  have hf : ¬(pairOK (a p) (b p) (e p) ∧ ¬ p.val ∣ m) := h
  rw [prod_eq_zero hp (by rw [ite_eq_right hf]),zero_div]

theorem weighted_hit (m : ℕ) (e : Hits x w) (hm : Nat.Coprime m w) (a b : Word x w i) :
    (∏ p : Index x w, hit p.val m (a p) (b p) (e p)) / (w.totient:ℝ) = amp a b e * share m a b e := by
  simp only [hit,prod_mul_distrib,amp,←sum_density m e hm]
  rw [mul_div_assoc]

theorem center_identity (m : ℕ) (hm : Nat.Coprime m w)
    (hp : ∀ p : Index x w, 168 < p.val) (a b : Word x w i) :
    matrix m a b / (w.totient:ℝ) = ∑ e, amp a b e * share m a b e := by
  have he (p : Index x w) : kernel p.val m (a p) (b p) =
      ∑ t, hit p.val m (a p) (b p) t := (sumHit_eq (hp p) _ _ _).symm
  rw [matrix]
  simp_rw [he]
  rw [Fintype.prod_sum (fun p t => hit p.val m (a p) (b p) t),sum_div]
  exact sum_congr rfl fun e _ => weighted_hit m e hm a b

#print axioms mem_support
#print axioms primes
#print axioms product_eq
#print axioms squarefree
#print axioms product_coprime
#print axioms phi_eq
#print axioms coprime_iff
#print axioms match_iff
#print axioms sum_density
#print axioms weighted_hit
#print axioms center_identity
end
end PrimeGap37.GateAuditCenter

end
section


/-! target168_gateaudit_center.md §1. Finite expansion with the actual
translated roots. A nonzero hit on either leg fixes n+h_i to h_i-h_l,
and a double hit forces the retained owners to coincide. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

def fired (p n : ℕ) (a : Key i) (s : Bool) : Prop :=
  s = true → ∃ k : Others i, a = some k ∧ p ∣ n+shift k.val
def accepts (p n : ℕ) (a b : Key i) (e : Bool × Bool) :=
  fired p n a e.1 ∧ fired p n b e.2
def uses (n : ℕ) (a b : Word x w i) (e : Hits x w) :=
  ∀ p : Index x w, accepts p.val n (a p) (b p) (e p)
def tested (p n : ℕ) (a : Key i) (s : Bool) :=
  weight p a s * (if fired p n a s then 1 else 0 : ℝ)
def both (p n : ℕ) (a b : Key i) (e : Bool × Bool) :=
  tested p n a e.1 * tested p n b e.2

theorem single_local (p n : ℕ) (a : Key i) :
    localValue p n a = ∑ s, tested p n a s := by
  cases a with
  | none =>
    simp [localValue,pos,Local.positions,tested,weight,fired,free]
  | some k =>
    by_cases hk : p ∣ n+shift k.val <;>
      simp [localValue,pos,Local.positions,tested,weight,fired,free,
        Harmonic.contrast,hk]
    ring

theorem both_local (p n : ℕ) (a b : Key i) :
    localValue p n a * localValue p n b = ∑ e, both p n a b e := by
  rw [single_local,single_local,sum_mul_sum,Fintype.sum_prod_type]
  rfl

theorem both_exact (n : ℕ) (a b : Word x w i) (e : Hits x w) :
    ∏ p : Index x w, both p.val n (a p) (b p) (e p) = if uses n a b e then amp a b e else 0 := by
  by_cases h : uses n a b e
  · rw [ite_eq_left h,amp]
    exact prod_congr rfl fun p _ => by
      rw [both,tested,tested,ite_eq_left (h p).1,ite_eq_left (h p).2,mul_one,mul_one]
  rw [ite_eq_right h]
  obtain ⟨p,hp⟩ := not_forall.mp h
  refine prod_eq_zero (mem_univ p) ?_
  rw [accepts] at hp
  rw [both,tested,tested]
  by_cases h₁ : fired p.val n (a p) (e p).1
  · rw [ite_eq_right (fun h₂ => hp ⟨h₁,h₂⟩),mul_zero,mul_zero]
  rw [ite_eq_right h₁,mul_zero,zero_mul]

theorem pair_exact (n : ℕ) (a b : Word x w i) :
    value n a * value n b = ∑ e, if uses n a b e then amp a b e else 0 := by
  rw [value,value,←prod_mul_distrib]
  simp_rw [both_local]
  rw [Fintype.prod_sum (fun p e => both p.val n (a p) (b p) e)]
  exact sum_congr rfl fun e _ => both_exact n a b e

theorem actual_masked (t : Trial) (i : Owner) (a b : Slot) (hx : 1 < x)
    (hw : 0 < w) (n : ℕ) :
    masked t i a x w n * masked t i b x w n = (BR x w)⁻¹^72 *
      ∑ u : Item i x w, ∑ v : Item i x w, coeff t a u * coeff t b v *
        (∑ e, if uses n (key u) (key v) e then amp (key u) (key v) e else 0) := by
  rw [masked_eq t i a hx hw,masked_eq t i b hx hw,mul_mul_mul_comm,←pow_add,sum_mul_sum]
  refine congrArg ((BR x w)⁻¹^72 * ·) (sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_)
  rw [mul_mul_mul_comm,pair_exact]

theorem translated (h : p ∣ n+shift i) :
    (n : ZMod p) = Local.residue p i := by
  rw [Local.residue,eq_neg_iff_add_eq_zero,←Nat.cast_add,ZMod.natCast_eq_zero_iff]
  exact h

theorem congruence {a : Key i} {s : Bool} (h : fired p n a s) (hs : s = true) :
    ∃ k : Others i, a = some k ∧
      ((n+shift i:ℕ):ZMod p) = (shift i:ZMod p)-shift k.val := by
  obtain ⟨k,e,hk⟩ := h hs
  refine ⟨k,e,?_⟩
  rw [Nat.cast_add,translated hk,Local.residue,sub_eq_add_neg,add_comm]

theorem forces_compatible (hp : ∀ p : Index x w, 168 < p.val)
    {a b : Word x w i} {e : Hits x w} (h : uses n a b e) : compatible a b e := by
  intro p he hf
  obtain ⟨k,hk,h1⟩ := (h p).1 he
  obtain ⟨l,hl,h2⟩ := (h p).2 hf
  have hkl : k = l := Subtype.ext (Local.residue_injective (hp p)
    ((translated h1).symm.trans (translated h2)))
  rw [hk,hl,hkl]

theorem avoids_detected (hp : ∀ p : Index x w, 168 < p.val)
    {a b : Word x w i} {e : Hits x w} (h : uses n a b e)
    (hw : Nat.Coprime (n+shift i) w) : Nat.Coprime (n+shift i) (modulus e) := by
  apply (coprime_iff e hw).mpr
  intro p hmem hd
  have hbad (k : Others i) (hk : p.val ∣ n+shift k.val) : False :=
    k.property (Local.residue_injective (hp p) ((translated hk).symm.trans (translated hd)))
  apply mem_support.mp hmem
  refine Prod.ext (Bool.eq_false_iff.mpr fun h1 => ?_) (Bool.eq_false_iff.mpr fun h2 => ?_)
  · obtain ⟨k,_,hk⟩ := (h p).1 h1
    exact hbad k hk
  obtain ⟨l,_,hl⟩ := (h p).2 h2
  exact hbad l hl

theorem true_center (t : Trial) (i : Owner) (a b : Slot) (m : ℕ)
    (hp : ∀ p : Index x w, 168 < p.val) (hm : Nat.Coprime m w) :
    (BR x w)⁻¹^36 / (w.totient:ℝ) * centered t i a b x w m =
      (BR x w)⁻¹^72 * ∑ u : Item i x w, ∑ v : Item i x w, coeff t a u * coeff t b v *
        (∑ e, amp (key u) (key v) e * share m (key u) (key v) e) := by
  simp_rw [←center_identity m hm hp]
  simp only [centered,←mul_div_assoc,←sum_div]
  ring

#print axioms single_local
#print axioms both_local
#print axioms both_exact
#print axioms pair_exact
#print axioms actual_masked
#print axioms translated
#print axioms congruence
#print axioms forces_compatible
#print axioms avoids_detected
#print axioms true_center
end
end PrimeGap37.GateAuditCenter

end
section


/-! target168_gateaudit_center.md §3. Subpower estimate of each true
signed row, via the absolute Euler mass over all retained owner words.
Only primes outside the slowly increasing original wheel occur. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

open PrimeGap186 (eventually_prime_dvd_presieving)
open Local (localScale)
open GateAuditWindow (short)
open GateAuditOrdinary (mother)

def tagged (p k : ℕ) : ℝ := if p ∣ k then 2 else 1

theorem tagged_pos (p k : ℕ) : 0 < tagged p k := by unfold tagged; split <;> norm_num
theorem scale_one (p : Index x w) : 1 ≤ localScale p.val := by
  have h : (1:ℝ) < p.val := by exact_mod_cast (Local.is_prime p).one_lt
  have hd : (0:ℝ) < (p.val:ℝ)-1 := by linarith
  exact le_add_of_nonneg_right (by positivity)

theorem large_nonwheel (H : Finset ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ p : Index x (W H x), 2 ≤ (p.val:ℝ)^(0.00025:ℝ) := by
  have ht := (tendsto_rpow_atTop (show (0:ℝ) < 0.00025 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_ge_atTop 2)
  have h : ∀ᶠ x : ℕ in atTop, ∀ p ∈ Nat.primesLE N, p ∣ W H x := by
    refine (eventually_all_finset _).mpr ?_
    exact fun _ hp => (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_prime_dvd_presieving H (Nat.prime_of_mem_primesLE hp))
  filter_upwards [h] with x hx
  intro p
  exact hN p.val (le_of_not_ge fun hp =>
    Local.not_dvd p (hx p.val (Nat.mem_primesLE.mpr ⟨hp,Local.is_prime p⟩)))

theorem tag_product (hp : ∀ p : Index x w, 2 ≤ (p.val:ℝ)^(0.00025:ℝ)) (hm : 0 < m) :
    (∏ p : Index x w, tagged p.val m) ≤ (m:ℝ)^(0.00025:ℝ) := by
  let s := (Local.primes x w).filter (· ∣ m)
  have hs : s ⊆ m.primeFactors := fun p h => Nat.mem_primeFactors.mpr
    ⟨Period.prime_of_mem (mem_filter.mp h).1,(mem_filter.mp h).2,hm.ne'⟩
  rw [Finset.prod_coe_sort (Local.primes x w) (fun p => tagged p m)]
  change (∏ p ∈ Local.primes x w, if p ∣ m then (2:ℝ) else 1) ≤ _
  rw [←prod_filter]
  calc
    _ ≤ ∏ p ∈ s, (p:ℝ)^(0.00025:ℝ) := prod_le_prod₀ (fun _ _ => by norm_num)
      (fun p h => hp ⟨p,(mem_filter.mp h).1⟩)
    _ ≤ _ := by
      rw [Real.finsetProd_rpow s (fun p => (p:ℝ)) (fun _ _ => by positivity),←Nat.cast_prod]
      exact Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (Nat.le_of_dvd hm (GateAuditSel.prodD_dvd hs))) (by norm_num)

theorem word_sum_bound (p : Index x w) (n : ℕ) (i : Owner) :
    ∑ a : Key i, |localValue p.val n a| ≤
      localScale p.val ^ 36 * ∏ k : Others i, tagged p.val (n+shift k.val) := by
  let f := fun k : Others i => |Harmonic.contrast p.val n k.val|
  have hsum (S : Finset (Others i)) : 1 + ∑ k ∈ S, f k ≤ ∏ k ∈ S, (1+f k) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k T hk ih =>
        have hn : 0 ≤ ∑ j ∈ T, f j := sum_nonneg fun _ _ => abs_nonneg _
        have hk' : 0 ≤ f k := abs_nonneg _
        rw [sum_insert hk,prod_insert hk]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
        nlinarith
  have he : (∑ a : Key i, |localValue p.val n a|) = 1 + ∑ k, f k := by
    simp [Key,Fintype.sum_option,localValue,pos,Local.positions,f]
  rw [he]
  have hm : localScale p.val^36 = ∏ _k : Others i, localScale p.val := by
    rw [prod_const,card_univ,Local.other_count]
  rw [hm,←prod_mul_distrib]
  refine (hsum univ).trans (prod_le_prod₀ (fun k _ =>
    add_nonneg zero_le_one (abs_nonneg _)) ?_)
  intro k _
  by_cases hk : p.val ∣ n+shift k.val
  · rw [tagged,ite_eq_left hk]
    exact (add_le_add_right (GateAuditWindow.contrast_bound _ _ k.val (Local.is_prime p)) 1).trans
      (by linarith [scale_one p])
  have h : (1:ℝ) < p.val := by exact_mod_cast (Local.is_prime p).one_lt
  have hd : 0 < (p.val:ℝ)-1 := by linarith
  simp only [f,Harmonic.contrast,tagged,ite_eq_right hk,mul_zero,sub_zero,mul_one,
    abs_of_pos (by positivity : 0 < 1/((p.val:ℝ)-1)),localScale]
  exact le_rfl

theorem word_total (i : Owner) (hp : ∀ p : Index x w, 2 ≤ (p.val:ℝ)^(0.00025:ℝ))
    (hx : 2 ≤ x) (hl : x ≤ n) (hu : n ≤ 2*x-168) :
    ∑ a : Word x w i, |value n a| ≤ (fullMass x w)^36 * (x:ℝ)^(0.018:ℝ) := by
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hn : (0:ℝ) < x := by linarith
  simp only [value,abs_prod]
  rw [←Fintype.prod_sum (fun p : Index x w => fun a : Key i => |localValue p.val n a|)]
  refine (prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => abs_nonneg _)
    (fun p _ => word_sum_bound p n i)).trans ?_
  rw [prod_mul_distrib,prod_pow,Local.scale_product,fullMass,Finset.prod_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs (k : Others i) :
      (∏ p : Index x w, tagged p.val (n+shift k.val)) ≤ (x:ℝ)^(0.0005:ℝ) := by
    have hb := Local.shift_bound k.val
    have hh : n+shift k.val ≤ 2*x := by omega
    refine (tag_product hp (by omega : 0 < n+shift k.val)).trans ?_
    have h1 : ((n+shift k.val:ℕ):ℝ) ≤ (x:ℝ)^2 :=
      (show ((n+shift k.val:ℕ):ℝ) ≤ 2*(x:ℝ) by exact_mod_cast hh).trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hx' hn.le)
    refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0:ℝ) ≤ 0.00025)).trans ?_
    rw [←Real.rpow_natCast_mul hn.le]
    norm_num
  refine (prod_le_prod₀ (fun k _ => prod_nonneg fun p _ => (tagged_pos _ _).le)
    (fun k _ => hs k)).trans ?_
  rw [prod_const,card_univ,Local.other_count,←Real.rpow_mul_natCast hn.le]
  norm_num

theorem masked_bound (t : Trial) (i : Owner) (a : Slot)
    (hp : ∀ p : Index x w, 2 ≤ (p.val:ℝ)^(0.00025:ℝ)) (hx : 1 < x)
    (hw : 0 < w) (hl : x ≤ n) (hu : n ≤ 2*x-168)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ r, |mother t w (x:=x) r| ≤ C) :
    |masked t i a x w n| ≤ C * (ratio x w)^37 * (x:ℝ)^(0.018:ℝ) := by
  have hr := ratio_pos hx hw
  have hb := Harmonic.BR_pos hx hw
  rw [masked_eq t i a hx hw,abs_mul,abs_of_pos (by positivity : 0 < (BR x w)⁻¹^36)]
  have he : C * ratio x w ^37 * (x:ℝ)^(0.018:ℝ) = (BR x w)⁻¹^36 *
      ((C*ratio x w) * ((fullMass x w)^36 * (x:ℝ)^(0.018:ℝ))) := by
    simp only [ratio,div_eq_mul_inv]
    ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (word_total i hp hx hl hu) (by positivity))
  rw [mul_sum]
  refine sum_le_sum_of_injOn key (key_injective i x w).injOn (subset_univ _) ?_ ?_
  · intro u _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (coeff_bound t a u hx hw hc hf) (abs_nonneg _)
  exact fun _ _ _ => by positivity

#print axioms PrimeGap186.eventually_prime_dvd_presieving

#print axioms tagged_pos
#print axioms scale_one
#print axioms large_nonwheel
#print axioms tag_product
#print axioms word_sum_bound
#print axioms word_total
#print axioms masked_bound
end
end PrimeGap37.GateAuditCenter

end
section


/-! target168_gateaudit_center.md §3. Rough square-divisor count and
its absolute cost in the original Pscale for two signed retained rows. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

open GateAuditSel (region)
open GateAuditOrdinary (mother)
open GateAuditWindow (short)

def multiples (N k : ℕ) := (range N.succ).filter (fun u => u ≠ 0 ∧ (k+1)^2 ∣ u)
def bad (N R : ℕ) := (Ico R N).biUnion (multiples N)
def repeatRegion (i : Owner) (x w b : ℕ) :=
  (region i x w b).filter fun n => ¬Squarefree (n+shift i)
def repeatCost (t : Trial) (i : Owner) (a c : Slot) (x w b : ℕ) :=
  (∑ n ∈ repeatRegion i x w b, |masked t i a x w n * masked t i c x w n|) / Pscale x w

theorem bad_mem {R N : ℕ} (hm : 0 < m) (hu : m ≤ N) (hr : RoughHilbert.rough R m)
    (hs : ¬ Squarefree m) : m ∈ bad N R := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hp'⟩ := hs
  have hd : p ∣ m := (dvd_mul_right p p).trans hp'
  have ht := hr p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩)
  have h₁ := (Nat.le_of_dvd hm hd).trans hu
  refine mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),hm.ne',?_⟩⟩
  rwa [show p-1+1=p by omega,pow_two]

theorem multiples_count (N k : ℕ) (hk : 1 ≤ k) :
    ((multiples N k).card:ℝ) ≤ (N:ℝ)/k - (N:ℝ)/(k+1:ℕ) := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₀ : 0 < (k:ℝ) := by linarith
  rw [multiples,Nat.card_multiples']
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith [Nat.cast_nonneg (α:=ℝ) N]

theorem bad_count (N R : ℕ) (hr : 1 ≤ R) (hr' : R ≤ N) :
    ((bad N R).card:ℝ) ≤ (N:ℝ)/R := by
  let f := fun k : ℕ => (N:ℝ)/k
  have h : (bad N R).card ≤ ∑ k ∈ Ico R N, (multiples N k).card := card_biUnion_le
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun k hk => multiples_count N k (hr.trans (mem_Ico.mp hk).1))).trans ?_
  change (∑ k ∈ Ico R N, (f k - f (k+1))) ≤ f R
  rw [sum_Ico_eq_sub _ hr',sum_range_sub' f N,sum_range_sub' f R]
  exact (show f 0 - f N - (f 0 - f R) = f R - f N by ring).le.trans
    (sub_le_self _ (by unfold f; positivity))

theorem short_bounds (i : Owner) (hx : 1 < x) {b : ℕ} (hn : n ∈ short x w b) :
    x ≤ n ∧ n ≤ 2*x-168 ∧ 0 < n+shift i ∧ n+shift i ≤ 2*x := by
  have hh := mem_Icc.mp (mem_filter.mp hn).1
  have ht := Local.shift_bound i
  omega

theorem repeat_count (i : Owner) (w b : ℕ) (hx : 1 < x) :
    ((repeatRegion i x w b).card:ℝ) ≤ 4*x/(x:ℝ)^(0.089:ℝ) := by
  let R := cut x .small
  have hr : 1 ≤ R := (GateAuditOrdinary.cut_bounds hx .small).1
  have hr' : R ≤ 2*x := ((GateAuditOrdinary.cut_bounds hx .small).2).le.trans (by omega)
  have h : (repeatRegion i x w b).card ≤ (bad (2*x) R).card := by
    refine card_le_card_of_injOn (fun n => n+shift i) ?_ (fun _ _ _ _ he => Nat.add_right_cancel he)
    intro n hn
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hn
    obtain ⟨h₂,h₃⟩ := mem_filter.mp h₀
    have ht := short_bounds i hx h₂
    exact bad_mem ht.2.2.1 ht.2.2.2 h₃ h₁
  refine (Nat.cast_le.mpr h).trans ((bad_count _ _ hr hr').trans ?_)
  have h₁ : (1:ℝ) ≤ R := by exact_mod_cast hr
  have h₂ : (x:ℝ)^(0.089:ℝ) < R + 1 := Nat.lt_floor_add_one _
  have h₃ : (x:ℝ)^(0.089:ℝ) ≤ 2*R := by linarith
  have h₄ : 0 < (R:ℝ) := by linarith
  have h₅ : 0 < (x:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hx
  rw [Nat.cast_mul,Nat.cast_ofNat,div_le_div_iff₀ h₄ (by positivity)]
  nlinarith

theorem inv_scale (hx : 1 < x) (hw : 0 < w) (hw' : (w:ℝ) ≤ Real.log x) :
    (Pscale x w)⁻¹ ≤ (Real.log x)^38/x := by
  have h₁ : (0:ℝ) < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have h₂ := Harmonic.BR_pos hx hw
  have h₃ := Harmonic.Bx_pos hx hw
  have h₄ : BR x w ≤ Real.log x :=
    (mul_le_of_le_one_left h₃.le (show Bridge.rho ≤ 1 by norm_num [Bridge.rho])).trans
      (Interval.B_log hx hw)
  have h₅ : (w.totient:ℝ) ≤ Real.log x :=
    (Nat.cast_le.mpr (Nat.totient_le _)).trans hw'
  rw [Pscale,mul_inv,inv_pow,inv_inv,inv_div,mul_comm,←mul_div_assoc]
  have he : (Real.log x)^38 = (Real.log x)^36 * (Real.log x * Real.log x) := by ring
  rw [he]
  exact div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ h₂.le h₄ _)
    (mul_le_mul_of_nonneg_right h₅ h₁.le) (by positivity) (by positivity)) (by positivity)

def repeatBudget (C : ℝ) (x w : ℕ) :=
  4*(C*ratio x w^37)^2 * ((Real.log x)^38/(x:ℝ)^(0.053:ℝ))

theorem repeatBudget_zero (C : ℝ) (H : Finset ℕ) :
    Tendsto (fun x : ℕ => repeatBudget C x (W H x)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((38:ℕ):ℝ)
    (show (0:ℝ) < 0.053 by norm_num)).tendsto_div_nhds_zero
  have h₁ := h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [repeatBudget,Real.rpow_natCast,Function.comp_def,mul_zero] using
    (((((ratio_limit H).pow 37).const_mul C).pow 2).const_mul 4).mul h₁

theorem repeat_bound (t : Trial) (i : Owner) (a c : Slot) (b : ℕ)
    (hp : ∀ p : Index x w, 2 ≤ (p.val:ℝ)^(0.00025:ℝ)) (hx : 1 < x) (hw : 0 < w)
    (hw' : (w:ℝ) ≤ Real.log x) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ r, |mother t w (x:=x) r| ≤ C) :
    repeatCost t i a c x w b ≤ repeatBudget C x w := by
  have hr := ratio_pos hx hw
  have hx' : (0:ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  have h₁ := Harmonic.Pscale_pos hx hw
  let Y := C*ratio x w^37 * (x:ℝ)^(0.018:ℝ)
  have hY : 0 ≤ Y := by unfold Y; positivity
  rw [repeatCost,div_eq_mul_inv]
  refine le_trans (b:= (4*x/(x:ℝ)^(0.089:ℝ)*Y^2) * ((Real.log x)^38/x))
    (mul_le_mul ?_ (inv_scale hx hw hw') (by positivity) (by positivity)) ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (repeat_count i w b hx) (sq_nonneg _))
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun n hn => ?_
    have ht := short_bounds i hx (mem_filter.mp (mem_filter.mp hn).1).1
    rw [abs_mul,pow_two]
    exact mul_le_mul (masked_bound t i a hp hx hw ht.1 ht.2.1 hc hf)
      (masked_bound t i c hp hx hw ht.1 ht.2.1 hc hf) (abs_nonneg _) hY
  have he : (x:ℝ)^(0.089:ℝ) = ((x:ℝ)^(0.018:ℝ))^2 * (x:ℝ)^(0.053:ℝ) := by
    rw [pow_two,←Real.rpow_add hx',←Real.rpow_add hx']
    norm_num
  unfold Y
  rw [repeatBudget,he]
  exact le_of_eq (by field_simp)

theorem repeat_zero (t : Trial) (i : Owner) (a c : Slot) (H : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => repeatCost t i a c x (W H x) (b x)) atTop (𝓝 0) := by
  obtain ⟨C,hc,hf⟩ := GateAuditCRT.mother_uniform t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (repeatBudget_zero C H) ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
      (Harmonic.Pscale_pos hx (Mass.W_positive H x)).le
  filter_upwards [eventually_gt_atTop 1,large_nonwheel H,Interval.W_log H] with x hx hp hw
  exact repeat_bound t i a c _ hp hx (Mass.W_positive H x) hw hc (hf x _)

#print axioms bad_mem
#print axioms multiples_count
#print axioms bad_count
#print axioms short_bounds
#print axioms repeat_count
#print axioms inv_scale
#print axioms repeatBudget_zero
#print axioms repeat_bound
#print axioms repeat_zero
end
end PrimeGap37.GateAuditCenter

end
section


/-! target168_gateaudit_center.md §5. A PNT-free mass bound for the
entire rough interval. The integer multiplier is taken only up to the
same floor used by RoughHilbert.rough, which is strict. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

open RoughHilbert (rough)
def shortCofactors (x : ℕ) := (Icc 1 (2*x)).filter (rough (cut x .small))
def roughWindow (x : ℕ) := (Icc x (2*x)).filter (rough (cut x .small))
def multiplierBox (x : ℕ) := shortCofactors x ×ˢ Icc 1 (cut x .small)
def productMap (z : ℕ × ℕ) := z.1*z.2

theorem factors_avoid {R j : ℕ} (hm : 0 < m) (hr : rough R m) (hj : j ∈ Icc 1 R) :
    Nat.Coprime m j := by
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  apply Nat.coprime_of_dvd
  intro p hp hpm hpj
  exact (not_lt_of_ge ((Nat.le_of_dvd hj hpj).trans hj'))
    (hr p (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩))

theorem mult_injective (x : ℕ) : Set.InjOn productMap (multiplierBox x) := by
  intro a ha b hb he
  obtain ⟨ha,ha'⟩ := mem_product.mp ha
  obtain ⟨hb,hb'⟩ := mem_product.mp hb
  obtain ⟨ha,ha₁⟩ := mem_filter.mp ha
  obtain ⟨hb,hb₁⟩ := mem_filter.mp hb
  have ha₂ : 0 < a.1 := (mem_Icc.mp ha).1
  have hb₂ : 0 < b.1 := (mem_Icc.mp hb).1
  change a.1*a.2 = b.1*b.2 at he
  have hd : a.1 = b.1 := Nat.dvd_antisymm
    ((factors_avoid ha₂ ha₁ hb').dvd_of_dvd_mul_right (he ▸ dvd_mul_right a.1 a.2))
    ((factors_avoid hb₂ hb₁ ha').dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right b.1 b.2))
  rw [hd] at he
  exact Prod.ext hd (Nat.eq_of_mul_eq_mul_left hb₂ he)

theorem harmonic_bound (x : ℕ) :
    (∑ d ∈ shortCofactors x, (d:ℝ)⁻¹) * (harmonic (cut x .small):ℝ) ≤
      (harmonic (2*x*cut x .small):ℝ) := by
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  rw [sum_mul_sum,←sum_product' (f:=fun d j : ℕ => (d:ℝ)⁻¹ * (j:ℝ)⁻¹)]
  refine sum_le_sum_of_injOn productMap (mult_injective x) ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha
    obtain ⟨a,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨ha,hj⟩ := mem_product.mp hs
    obtain ⟨hd,hD⟩ := mem_Icc.mp (mem_filter.mp ha).1
    obtain ⟨hj,hJ⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨Nat.mul_pos hd hj,Nat.mul_le_mul hD hJ⟩
  intro a _
  simp only [productMap,Nat.cast_mul,mul_inv,le_refl]

theorem harmonic_small (x : ℕ) (hx : 1 < x) :
    0.089 * Real.log x ≤ (harmonic (cut x .small):ℝ) := by
  have h : (0:ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  have he : (x:ℝ)^(0.089:ℝ) < ((cut x .small + 1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  rw [←Real.log_rpow h]
  exact (Real.log_le_log (by positivity) he.le).trans (log_add_one_le_harmonic _)

theorem harmonic_large (x : ℕ) (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    (harmonic (2*x*cut x .small):ℝ) ≤ 4*Real.log x := by
  have h : (0:ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hc := GateAuditOrdinary.cut_bounds hx .small
  have hp : 0 < 2*x*cut x .small := Nat.mul_pos (by omega) hc.1
  have h₁ : 2*x*cut x .small ≤ x^3 := by
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right x hx) hc.2.le
  have h₂ : Real.log ↑(2*x*cut x .small) ≤ Real.log ((x:ℝ)^3) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h₁)
  rw [Real.log_pow] at h₂
  refine (harmonic_le_one_add_log _).trans ?_
  norm_num at h₂
  norm_num
  linarith

theorem inverse_sum (x : ℕ) (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    (∑ d ∈ shortCofactors x, (d:ℝ)⁻¹) ≤ 50 := by
  have h : 0 < 0.089*Real.log x := by linarith
  refine le_of_mul_le_mul_right ?_ h
  exact (mul_le_mul_of_nonneg_left (harmonic_small x hx) (by positivity :
      0 ≤ ∑ d ∈ shortCofactors x, (d:ℝ)⁻¹)).trans
    ((harmonic_bound x).trans ((harmonic_large x hx hl).trans (by linarith)))

def primeBox (x d : ℕ) := (Ioc 0 ⌊(2:ℝ)*x/d⌋₊).filter Nat.Prime
def splitMap (m : ℕ) : (Σ _ : ℕ, ℕ) := ⟨m / m.minFac,m.minFac⟩

theorem split_injective : Function.Injective splitMap := by
  intro a b he
  have h := congrArg (fun z : (Σ _ : ℕ, ℕ) => z.1 * z.2) he
  simpa only [splitMap,Nat.div_mul_cancel (Nat.minFac_dvd _)] using h

theorem split_mem (hx : 1 < x) (hm : m ∈ roughWindow x) :
    splitMap m ∈ (shortCofactors x).sigma (primeBox x) ∧
    0.089 * Real.log x ≤ Real.log m.minFac := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp hu
  have hm : 0 < m := by omega
  have hpm := Nat.minFac_dvd m
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hp' : 0 < m.minFac := hp.pos
  have hd : 0 < m / m.minFac := Nat.div_pos (Nat.le_of_dvd hm hpm) hp'
  have hd' : m / m.minFac ∣ m := Nat.div_dvd_of_dvd hpm
  have hc : m / m.minFac ∈ shortCofactors x := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hd,(Nat.div_le_self _ _).trans hu⟩,
      fun p h => hr p (Nat.primeFactors_mono hd' hm.ne' h)⟩
  have hcut : ⌊(x:ℝ)^(0.089:ℝ)⌋₊ < m.minFac :=
    hr m.minFac (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩)
  constructor
  · refine mem_sigma.mpr ⟨hc,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp',?_⟩,hp⟩⟩
    refine Nat.le_floor ?_
    change (m.minFac:ℝ) ≤ (2:ℝ)*x/((m/m.minFac:ℕ):ℝ)
    rw [le_div_iff₀ (by positivity),←Nat.cast_mul,Nat.mul_div_cancel' hpm]
    exact_mod_cast hu
  rw [←Real.log_rpow (show (0:ℝ) < x by exact_mod_cast Nat.zero_lt_of_lt hx)]
  exact Real.log_le_log (by positivity) ((Nat.floor_lt (by positivity)).mp hcut).le

theorem theta_cover (hx : 1 < x) :
    (roughWindow x).card * (0.089 * Real.log x) ≤
      ∑ d ∈ shortCofactors x, Chebyshev.theta (2*x/d) := by
  have he (d : ℕ) : Chebyshev.theta (2*x/d) =
      ∑ p ∈ primeBox x d, Real.log p := rfl
  simp_rw [he]
  rw [sum_sigma' (shortCofactors x) (primeBox x) (fun _ p => Real.log p),←nsmul_eq_mul,←sum_const]
  refine sum_le_sum_of_injOn splitMap split_injective.injOn
    (fun _ h => by obtain ⟨m,hm,rfl⟩ := mem_image.mp h; exact (split_mem hx hm).1) (fun _ hm => (split_mem hx hm).2) ?_
  intro z hz _
  exact Real.log_nonneg (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp (mem_sigma.mp hz).2).1).1)

theorem rough_count (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    ((roughWindow x).card:ℝ) * (Real.log x / x) ≤ 100 * Real.log 4 / 0.089 := by
  have h : 0 < (x:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hx
  have he : (roughWindow x).card * (0.089 * Real.log x) ≤ 100*Real.log 4*x := by
    refine (theta_cover hx).trans ((sum_le_sum fun d _ =>
      Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ (2:ℝ)*x/(d:ℕ))).trans ?_)
    have hh := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    have hq : ∀ d : ℕ, Real.log 4 * (2*x/d) = (Real.log 4 * (2*x))*(d:ℝ)⁻¹ :=
      fun d => by ring
    simp_rw [hq]
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left (inverse_sum x hx hl) (by positivity)).trans (le_of_eq (by ring))
  rw [←mul_div_assoc,div_le_div_iff₀ h (by norm_num)]
  linarith only [he]

#print axioms Chebyshev.theta_le_log4_mul_x

#print axioms factors_avoid
#print axioms mult_injective
#print axioms harmonic_bound
#print axioms harmonic_small
#print axioms harmonic_large
#print axioms inverse_sum
#print axioms split_injective
#print axioms split_mem
#print axioms theta_cover
#print axioms rough_count
end
end PrimeGap37.GateAuditCenter

end
section



/-! target168_gateaudit_center.md §§4–5 and target168_rough_label.md.
Uniform bounds for the frozen low and high functions on true prime sets.
No smoothness, sign or support assumptions on a surrogate weight. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

open RoughInner (wt mass)
open RoughLabel (single inversion lowCharge mark colour three full A)
open GateAuditSel (model kernels)

theorem interval_bound (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Set.Icc (0:ℝ) 2, |f z| ≤ C := by
  have h : IsCompact (f '' Set.Icc 0 2) := isCompact_Icc.image hf
  obtain ⟨C,hc,hf'⟩ := h.isBounded.exists_pos_norm_le
  exact ⟨C,hc,fun z hz => by rw [←Real.norm_eq_abs]; exact hf' (f z) ⟨z,hz,rfl⟩⟩

theorem single_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Set.Icc (0:ℝ) 2, |single k z| ≤ C := by
  let f : ℝ → ℝ := fun z =>
    RoughLabel.coeff k 0 + 5*RoughLabel.coeff k 1*(z-0.3) +
      5*RoughLabel.coeff k 2*max (z-RoughLabel.edge k) 0
  obtain ⟨C,hc,hf⟩ := interval_bound f (by unfold f; fun_prop)
  refine ⟨C+|RoughLabel.coeff k 3|,by positivity,fun z hz => ?_⟩
  rw [single]
  split_ifs
  · rw [abs_zero]
    positivity
  · exact (abs_add_le _ _).trans (add_le_add (hf z hz) le_rfl)
  rw [add_zero]
  exact (hf z hz).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem mass_range (hx : 1 < x) (hm : m ∈ roughWindow x) (hs : Squarefree m)
    {D : Finset ℕ} (hd : D ⊆ m.primeFactors) :
    mass x D ∈ Set.Icc (0:ℝ) 2 := by
  have h1 : (1:ℝ) < x := by exact_mod_cast hx
  have h2 : (2:ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x from hx)
  have hu : m ≤ 2*x := (mem_Icc.mp (mem_filter.mp hm).1).2
  have hp (p : ℕ) (h : p ∈ m.primeFactors) := (RoughInner.wt_pos h1 h).le
  refine ⟨sum_nonneg fun p h => hp p (hd h),?_⟩
  refine (sum_le_sum_of_subset_of_nonneg hd (fun p h _ => hp p h)).trans ?_
  change mass x m.primeFactors ≤ 2
  rw [RoughInner.actual_mass hs,div_le_iff₀ (Real.log_pos h1)]
  have he : (m:ℝ) ≤ (x:ℝ)^2 :=
    (show (m:ℝ) ≤ 2*x by exact_mod_cast hu).trans (by nlinarith)
  have h := Real.log_le_log (show (0:ℝ) < m by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero) he
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

theorem mark_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ) (D : Finset ℕ), mass x D ∈ Set.Icc (0:ℝ) 2 →
      |mark k x D| ≤ C := by
  let f : ℝ → ℝ := fun z =>
    (RoughLabel.alphaBeta[k-1]!).1 / (100:ℝ) +
    (RoughLabel.alphaBeta[k-1]!).2 / (100:ℝ) / (5*RoughLabel.a k-2)*(z-3/5) - 6
  obtain ⟨C,hc,hf⟩ := interval_bound f (by unfold f; fun_prop)
  let S := (range 9).image (RoughLabel.coeff k)
  obtain ⟨B,hb,hg⟩ := S.finite_toSet.isBounded.exists_pos_norm_le
  refine ⟨C+B,by positivity,fun x D hd => ?_⟩
  rw [mark]
  split_ifs with _hl _hm he
  · exact (hf _ hd).trans (le_add_of_nonneg_right hb.le)
  · rw [abs_zero]
    positivity
  · refine le_trans ?_ (le_add_of_nonneg_left hc.le)
    rw [←Real.norm_eq_abs]
    exact hg _ (mem_image.mpr ⟨D.card+3,mem_range.mpr (by omega),rfl⟩)
  rw [abs_zero]
  positivity

theorem sum_fixed {α : Type*} (s : Finset α) (n : ℕ) {f : α → ℝ} (hs : s.card ≤ n)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ z ∈ s, |f z| ≤ C) : |∑ z ∈ s, f z| ≤ n*C := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hc

theorem powers_bound {F : Finset ℕ} (hf : F.card ≤ 11) : F.powerset.card ≤ 2048 := by
  rw [card_powerset]
  exact Nat.pow_le_pow_right (show 0 < 2 by decide) hf

theorem triple_bound (k x : ℕ) (F : Finset ℕ) (hf : F.card ≤ 11) :
    |three k x F| ≤ 2048*(2048*|(if k ≤ 5 then 2 else RoughLabel.coeff k 4)/6|) := by
  rw [three]
  refine (sum_fixed _ _ (powers_bound hf) (show 0 ≤
    2048*|(if k ≤ 5 then 2 else RoughLabel.coeff k 4)/6| by positivity) ?_).trans
    (le_of_eq (by norm_num))
  intro U _
  refine (sum_fixed _ _ (powers_bound ((card_le_card sdiff_subset).trans hf))
    (abs_nonneg ((if k ≤ 5 then 2 else RoughLabel.coeff k 4)/6)) ?_).trans
    (le_of_eq (by norm_num))
  intro V _
  rw [colour]
  split_ifs <;> simp

theorem label_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℕ in atTop, ∀ m ∈ roughWindow x, |A k x m| ≤ C := by
  obtain ⟨B,hb,hf⟩ := single_bound k
  obtain ⟨M,hm,hg⟩ := mark_bound k
  let L := 1+11*B+M
  let T := 2048*(2048*|(if k ≤ 5 then 2 else RoughLabel.coeff k 4)/6|)
  have ht : 0 ≤ T := by unfold T; positivity
  have hl : 0 < L := by unfold L; positivity
  refine ⟨1+(2048*L+T),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,GateAuditSel.card_eventually] with x hx hc
  intro m h
  have hm' := mem_Icc.mp (mem_filter.mp h).1
  have hh : many x m := ⟨by omega,by omega,(mem_filter.mp h).2⟩
  have hk := hc m hh
  by_cases h₁ : m.Prime
  · rw [RoughLabel.prime_value _ _ h₁,abs_one]
    exact le_add_of_nonneg_right (by positivity)
  by_cases h₂ : A k x m = 0
  · rw [h₂,abs_zero]
    positivity
  have hs := RoughLabel.squarefree h₂
  rw [A,ite_eq_right h₁,ite_eq_left (RoughLabel.composite h₁ h₂),full]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  refine (abs_add_le _ _).trans (add_le_add ?_ (triple_bound k x _ hk))
  refine (sum_fixed _ _ (powers_bound hk) hl.le ?_).trans (le_of_eq (by norm_num))
  intro D hD
  have hd := mem_powerset.mp hD
  split_ifs
  · rw [inversion,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    refine le_trans ?_ (le_add_of_nonneg_right hm.le)
    refine add_le_add le_rfl ((sum_fixed D 11 ((card_le_card hd).trans hk) hb.le ?_).trans
      (le_of_eq (by norm_num)))
    intro p hp
    have hp' := mass_range hx h hs (singleton_subset_iff.mpr (hd hp))
    exact hf _ (by simpa only [mass,sum_singleton] using hp')
  exact (hg _ _ (mass_range hx h hs hd)).trans (le_add_of_nonneg_left (by positivity))

#print axioms interval_bound
#print axioms single_bound
#print axioms mass_range
#print axioms mark_bound
#print axioms sum_fixed
#print axioms powers_bound
#print axioms triple_bound
#print axioms label_bound
end
end PrimeGap37.GateAuditCenter

end
section


/-! target168_gateaudit_center.md §§4–5. The exact three families used
by the frozen projection, including the prime row as k=0. Their arguments
are shared integer labels, never products of independent means. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

open RoughLabel (A)
open GateAuditSel (V U terminal kernels model raw)
open RoughHilbert (pair rough)
open GateAuditWindow (short)

inductive Test where
  | single (k : ℕ)
  | inner (j k : ℕ)
  | last (j : ℕ)

def exactTest (t : Test) (x w m : ℕ) : ℝ :=
  match t with
  | .single k => pair (U x w m (A k x m)) (V x w m)
  | .inner j k => pair (U x w m (A j x m)) (U x w m (A k x m))
  | .last j => pair (U x w m (A j x m)) (terminal x w m)

def label (t : Test) (x m : ℕ) : ℝ :=
  match t with
  | .single k => A k x m
  | .inner j k => A j x m * A k x m * (kernels (model x m)).1
  | .last j => A j x m * (kernels (model x m)).2

theorem zeroU (x w m : ℕ) : U x w m 0 = 0 := by simp [U,RoughHilbert.liftValue]

theorem vanish (t : Test) (w : ℕ) (hz : ∀ k, A k x m = 0) :
    exactTest t x w m = 0 ∧ label t x m = 0 := by
  cases t <;> simp [exactTest,label,hz,zeroU,pair]

theorem off_rough (t : Test) (w : ℕ) (hx : 1 < x) (hm : x ≤ m)
    (hr : ¬ rough (cut x .small) m) : exactTest t x w m = 0 ∧ label t x m = 0 :=
  vanish t w (fun _ => Classical.byContradiction fun h => hr (RoughLabel.small_rough hx hm h))

theorem off_sf (t : Test) (w : ℕ) (hs : ¬Squarefree m) :
    exactTest t x w m = 0 ∧ label t x m = 0 :=
  vanish t w (fun _ => Classical.byContradiction fun h => hs (RoughLabel.squarefree h))

theorem prime_atom (t : Test) (w : ℕ) (hx : 1 < x) (hm : x ≤ m) (hp : m.Prime) :
    exactTest t x w m = 1 := by
  obtain ⟨hv,hu,hf⟩ := GateAuditSel.atom hx w hp hm
  cases t <;> simp only [exactTest,RoughLabel.prime_value _ _ hp,hu,hv,hf]
    <;> exact GateAuditCRT.direction_one

theorem rough_many (hx : 1 < x) (hm : m ∈ roughWindow x) : many x m := by
  obtain ⟨hg,hr⟩ := mem_filter.mp hm
  have hh := mem_Icc.mp hg
  exact ⟨by omega,by omega,hr⟩

theorem kernel_bound : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℕ in atTop, ∀ m ∈ roughWindow x,
      |(kernels (model x m)).1| ≤ C ∧ |(kernels (model x m)).2| ≤ C := by
  have hc : IsCompact (kernels '' Metric.closedBall (0:ℝ × ℝ) 2048) :=
    (isCompact_closedBall _ _).image GateAuditSel.kernels_cont
  obtain ⟨C,hc,h⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_gt_atTop 1,GateAuditSel.card_eventually] with x hx hk
  intro m hm
  have hcard := hk m (rough_many hx hm)
  have hs : model x m ∈ Metric.closedBall (0:ℝ × ℝ) 2048 := by
    rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff]
    simpa only [Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero,model] using
      And.intro (GateAuditSel.profile_bound x m .wide hx hcard)
        (GateAuditSel.profile_bound x m .terminal hx hcard)
  have hb := h _ ⟨model x m,hs,rfl⟩
  rwa [←dist_zero_right,Prod.dist_eq,max_le_iff,Prod.fst_zero,Prod.snd_zero,
    Real.dist_eq,Real.dist_eq,sub_zero,sub_zero] at hb

theorem bounded (t : Test) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℕ in atTop, ∀ m ∈ roughWindow x, |label t x m| ≤ C := by
  obtain ⟨C,hc,h⟩ := kernel_bound
  cases t with
  | single k => exact label_bound k
  | inner j k =>
    obtain ⟨B,hb,hj⟩ := label_bound j
    obtain ⟨D,hd,hk⟩ := label_bound k
    refine ⟨B*D*C,by positivity,?_⟩
    filter_upwards [h,hj,hk] with x hf hg hh
    intro m hm
    rw [label,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (hg m hm) (hh m hm) (abs_nonneg _) hb.le)
      (hf m hm).1 (abs_nonneg _) (by positivity)
  | last j =>
    obtain ⟨B,hb,hj⟩ := label_bound j
    refine ⟨B*C,by positivity,?_⟩
    filter_upwards [h,hj] with x hf hg
    intro m hm
    rw [label,abs_mul]
    exact mul_le_mul (hg m hm) (hf m hm).2 (abs_nonneg _) hb.le

theorem compared (t : Test) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ m ∈ roughWindow x, ∀ w : ℕ,
      |exactTest t x w m - label t x m| ≤
        C * dist (kernels (raw x w m)) (kernels (model x m)) := by
  cases t with
  | single k =>
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    intro m hm w
    rw [exactTest,label,GateAuditSel.back hx _ (rough_many hx hm),sub_self,abs_zero]
    positivity
  | inner j k =>
    obtain ⟨B,hb,hj⟩ := label_bound j
    obtain ⟨D,hd,hk⟩ := label_bound k
    refine ⟨B*D,by positivity,?_⟩
    filter_upwards [eventually_gt_atTop 1,hj,hk] with x hx hg hh
    intro m hm w
    rw [exactTest,label,GateAuditSel.two hx _ (rough_many hx hm),←mul_sub,abs_mul,
      abs_mul,Prod.dist_eq,←Real.dist_eq]
    exact mul_le_mul (mul_le_mul (hg m hm) (hh m hm) (abs_nonneg _) hb.le)
      (le_max_left _ _) dist_nonneg (by positivity)
  | last j =>
    obtain ⟨B,hb,hj⟩ := label_bound j
    refine ⟨B,hb,?_⟩
    filter_upwards [eventually_gt_atTop 1,hj] with x hx hg
    intro m hm w
    rw [exactTest,label,GateAuditSel.mix hx _ (rough_many hx hm),←mul_sub,abs_mul,
      Prod.dist_eq,←Real.dist_eq]
    exact mul_le_mul (hg m hm) (le_max_right _ _) dist_nonneg hb.le

def gram (q : Test) (s : Trial) (i : Owner) (j k x w b : ℕ) :=
  (∑ n ∈ short x w b, GateAuditSel.row s i j x w n * GateAuditSel.row s i k x w n *
    exactTest q x w (n+shift i)) / Pscale x w

def profileGram (q : Test) (s : Trial) (i : Owner) (j k x w b : ℕ) :=
  (∑ n ∈ short x w b, GateAuditSel.row s i j x w n * GateAuditSel.row s i k x w n *
    label q x (n+shift i)) / Pscale x w

theorem gram_difference (q : Test) (s : Spec d) (i : Owner) (j k : ℕ)
    (H : Finset ℕ) (b : ℕ → ℕ) :
    Tendsto (fun x : ℕ => gram q s.t i j k x (W H x) (b x) -
      profileGram q s.t i j k x (W H x) (b x)) atTop (𝓝 0) := by
  obtain ⟨C,hc,hu⟩ := compared q
  have ht := (GateAuditSel.discrepancy_limit s i j k H b).const_mul C
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 1,hu] with x hx hm
  have hp := Harmonic.Pscale_pos hx (Mass.W_positive H x)
  rw [Function.comp_apply,gram,profileGram,←sub_div,abs_div,abs_of_pos hp,
    GateAuditSel.discrepancy,←mul_div_assoc,←sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [GateAuditSel.region,sum_filter,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  obtain ⟨hl,_,_,hh⟩ := short_bounds i hx hn
  have hl' : x ≤ n+shift i := by omega
  by_cases hr : rough (cut x .small) (n+shift i)
  · rw [ite_eq_left hr,←mul_sub,abs_mul,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hm _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl',hh⟩,hr⟩) _)
      (abs_nonneg _)
  obtain ⟨h₁,h₂⟩ := off_rough q (W H x) hx hl' hr
  rw [ite_eq_right hr,h₁,h₂,mul_zero,mul_zero,sub_zero,abs_zero]

#print axioms zeroU
#print axioms vanish
#print axioms off_rough
#print axioms off_sf
#print axioms prime_atom
#print axioms rough_many
#print axioms kernel_bound
#print axioms bounded
#print axioms compared
#print axioms gram_difference
end
end PrimeGap37.GateAuditCenter

end
section


/-! target168_gateaudit_center.md §§1–5. The shifted window in the
arithmetic centre carries the full untranslated label measure. The wheel
factor has already been taken out. Off-diagonal limits use only Chebyshev. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditCenter
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (BR Bx Pscale shift Others ownerRoot remove restore Ret phiRet retained)
open Local (Index positions D)
open Mass (W fullMass)
open GateAuditCRT (Slot base masked)
open GateAuditLaw (Spec)
open GateAuditOrdinary (Trial cut unitKernel)
open GateAuditSel (many)
noncomputable section
variable {x w n m p d : ℕ} {i : Owner}

open GateAuditSel (smallSlot)
open GateAuditWindow (short)
open RoughHilbert (rough)

def window (i : Owner) (x : ℕ) :=
  (Icc (x+shift i) (2*x-168+shift i)).filter (rough (cut x .small))
def scalar (q : Test) (i : Owner) (x : ℕ) :=
  (∑ m ∈ window i x, label q x m) * (Real.log x/x)
def neutral (q : Test) (t : Trial) (i : Owner) (j k x w : ℕ) :=
  (∑ m ∈ window i x, label q x m * centered t i (smallSlot j) (smallSlot k) x w m) *
    (Real.log x/x)

theorem window_subset (i : Owner) (hx : 1 < x) : window i x ⊆ roughWindow x := by
  intro m hm
  obtain ⟨h,hr⟩ := mem_filter.mp hm
  have ht := Local.shift_bound i
  have hh := mem_Icc.mp h
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hr⟩

theorem window_normalized (i : Owner) (hx : 1 < x) (hl : 1 ≤ Real.log x) :
    ((window i x).card:ℝ) * (Real.log x/x) ≤ 100 * Real.log 4 / 0.089 := by
  have hp : 0 < Real.log x := by linarith
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (window_subset i hx))) (by positivity)).trans
      (rough_count hx hl)

theorem neutral_difference (q : Test) (s : Spec d) (i : Owner) (j k : ℕ) (H : Finset ℕ) :
    Tendsto (fun x : ℕ => neutral q s.t i j k x (W H x) -
      scalar q i x * diagonal s i (smallSlot j) (smallSlot k)) atTop (𝓝 0) := by
  obtain ⟨C,hc,hb⟩ := bounded q
  let D := 100 * Real.log 4 / 0.089
  have hD : 0 < D := by
    have h := Real.log_pos (by norm_num : (1:ℝ) < 4)
    unfold D
    positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := (ε/2)/(D*C)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop 1,ht.eventually_ge_atTop 1,hb,
    uniform_center s i (smallSlot j) (smallSlot k) H hd] with x hx hl hB hu
  have hL : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have hx' : 0 < (x:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hx
  rw [Real.dist_eq,sub_zero,neutral,scalar,mul_right_comm _ (Real.log x/x),←sub_mul,
    abs_mul,abs_of_pos (by positivity : 0 < Real.log x/x),sum_mul,←sum_sub_distrib]
  have he' : δ * (D*C) < ε := by
    rw [show δ = (ε/2)/(D*C) from rfl,div_mul_cancel₀ _ (by positivity)]
    linarith
  refine lt_of_le_of_lt ?_ he'
  refine le_trans (b:= (((window i x).card:ℝ) * (C*δ)) * (Real.log x/x)) ?_ ?_
  · refine mul_le_mul_of_nonneg_right (sum_fixed _ _ le_rfl (by positivity) ?_) (by positivity)
    intro m hm
    have h := window_subset i hx hm
    rw [←mul_sub,abs_mul]
    exact mul_le_mul (hB _ h) (hu _ (rough_many hx h)).le (abs_nonneg _) hc.le
  rw [mul_right_comm,show δ * (D*C) = D * (C*δ) by ring]
  exact mul_le_mul_of_nonneg_right (window_normalized i hx hl) (by positivity)

theorem off_center (q : Test) (s : Spec d) (i : Owner) {j k : ℕ} (hjk : j ≠ k)
    (H : Finset ℕ) :
    Tendsto (fun x : ℕ => neutral q s.t i j k x (W H x)) atTop (𝓝 0) := by
  simpa only [diagonal,smallSlot,hjk,ite_false,mul_zero,sub_zero] using
    neutral_difference q s i j k H

theorem same_center (q : Test) (s : Spec d) (i : Owner) (j : ℕ)
    (H : Finset ℕ) {L : ℝ} (h : Tendsto (scalar q i) atTop (𝓝 L)) :
    Tendsto (fun x : ℕ => neutral q s.t i j j x (W H x)) atTop
      (𝓝 (L * GateAuditCRT.retainedJ s i j true)) := by
  simpa only [sub_add_cancel,zero_add,diagonal,smallSlot,ite_true,Bool.or_self,
    GateAuditCRT.retainedJ] using (neutral_difference q s i j j H).add
      (h.mul_const (diagonal s i (smallSlot j) (smallSlot j)))

theorem normalization (hx : 1 < x) (hw : 0 < w) :
    (BR x w)⁻¹^36 / (w.totient:ℝ) / Pscale x w = Real.log x/x := by
  have h := Harmonic.BR_pos hx hw
  have h₀ : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hw
  have h₁ : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
  have h₂ : 0 < (x:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hx
  rw [Pscale]
  field_simp

def discrepancy (q : Test) (i : Owner) (r : ℕ) (a b : Word x w i) (e : Hits x w) :=
  (∑ n ∈ short x w r, if uses n a b e then label q x (n+shift i) else 0) -
    ∑ m ∈ window i x, share m a b e * label q x m

def analytic (q : Test) (t : Trial) (i : Owner) (j k x w r : ℕ) :=
  ((BR x w)⁻¹^72 * ∑ u : Item i x w, ∑ v : Item i x w,
    coeff t (smallSlot j) u * coeff t (smallSlot k) v *
      ∑ e, amp (key u) (key v) e * discrepancy q i r (key u) (key v) e) / Pscale x w

theorem analytic_eq (q : Test) (t : Trial) (i : Owner) (j k r : ℕ)
    (hx : 1 < x) (hw : 0 < w) (hp : ∀ p : Index x w, 168 < p.val)
    (hm : ∀ m, many x m → Nat.Coprime m w) :
    analytic q t i j k x w r =
      profileGram q t i j k x w r - neutral q t i j k x w := by
  let a := smallSlot j
  let b := smallSlot k
  let T := Item i x w
  let c := fun u v : T => coeff t a u * coeff t b v
  let f := fun (n : ℕ) (u v : T) (e : Hits x w) =>
    if uses n (key u) (key v) e then label q x (n+shift i) else 0
  let g := fun (m : ℕ) (u v : T) (e : Hits x w) =>
    share m (key u) (key v) e * label q x m
  let scale := (BR x w)⁻¹^72
  have h1 : profileGram q t i j k x w r =
      (scale * ∑ u : T, ∑ v : T, c u v *
        ∑ e, amp (key u) (key v) e * ∑ n ∈ short x w r, f n u v e) / Pscale x w := by
    have hpoint (n : ℕ) :
        GateAuditSel.row t i j x w n * GateAuditSel.row t i k x w n * label q x (n+shift i) =
        scale * ∑ u : T, ∑ v : T, c u v * ∑ e, amp (key u) (key v) e * f n u v e := by
      rw [GateAuditSel.row,GateAuditSel.row,actual_masked t i a b hx hw,mul_assoc]
      simp only [sum_mul,mul_assoc,ite_mul,zero_mul,mul_ite,mul_zero,c,scale,f]
      rfl
    rw [profileGram]
    simp_rw [hpoint]
    simp only [mul_sum]
    refine congrArg (· / Pscale x w) ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
  have h2 : neutral q t i j k x w =
      (scale * ∑ u : T, ∑ v : T, c u v *
        ∑ e, amp (key u) (key v) e * ∑ m ∈ window i x, g m u v e) / Pscale x w := by
    have hpoint (m : ℕ) (hmem : m ∈ window i x) :
        label q x m * centered t i a b x w m * (Real.log x / x) =
        (scale * ∑ u : T, ∑ v : T, c u v * ∑ e, amp (key u) (key v) e * g m u v e) /
        Pscale x w := by
      have he := true_center t i a b m hp (hm m (rough_many hx (window_subset i hx hmem)))
      rw [←normalization hx hw]
      calc
        _ = ((BR x w)⁻¹^36 / (w.totient:ℝ) * centered t i a b x w m) *
              label q x m / Pscale x w := by ring
        _ = _ := by
          rw [he,mul_assoc]
          simp only [sum_mul,mul_assoc,c,g,scale]
          rfl
    change (∑ m ∈ window i x, label q x m * centered t i a b x w m) * (Real.log x/x) = _
    rw [sum_mul,sum_congr rfl hpoint,←sum_div]
    simp only [mul_sum]
    refine congrArg (· / Pscale x w) ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
  rw [h1,h2,←sub_div,←mul_sub]
  simp only [←sum_sub_distrib,←mul_sub,analytic,discrepancy,a,b,c,f,g,scale,T]

theorem gram_split (q : Test) (s : Spec d) (i : Owner) (j k : ℕ)
    (H : Finset ℕ) (r : ℕ → ℕ) :
    Tendsto (fun x : ℕ => gram q s.t i j k x (W H x) (r x) -
      analytic q s.t i j k x (W H x) (r x) - neutral q s.t i j k x (W H x)) atTop (𝓝 0) := by
  apply (gram_difference q s i j k H r).congr'
  filter_upwards [eventually_gt_atTop 1,Period.eventually_large H,GateAuditSel.coprime_eventually H]
    with x hx hp hc
  rw [analytic_eq q s.t i j k _ hx (Mass.W_positive H x) hp hc]
  ring

theorem off_gram (q : Test) (s : Spec d) (i : Owner) {j k : ℕ} (hjk : j ≠ k)
    (H : Finset ℕ) (r : ℕ → ℕ)
    (ha : Tendsto (fun x : ℕ => analytic q s.t i j k x (W H x) (r x)) atTop (𝓝 0)) :
    Tendsto (fun x : ℕ => gram q s.t i j k x (W H x) (r x)) atTop (𝓝 0) := by
  simpa only [sub_add_cancel,zero_add,add_zero] using
    ((gram_split q s i j k H r).add (off_center q s i hjk H)).add ha

theorem same_gram (q : Test) (s : Spec d) (i : Owner) (j : ℕ)
    (H : Finset ℕ) (r : ℕ → ℕ) {L : ℝ}
    (ha : Tendsto (fun x : ℕ => analytic q s.t i j j x (W H x) (r x)) atTop (𝓝 0))
    (hs : Tendsto (scalar q i) atTop (𝓝 L)) :
    Tendsto (fun x : ℕ => gram q s.t i j j x (W H x) (r x)) atTop
      (𝓝 (L * GateAuditCRT.retainedJ s i j true)) := by
  simpa only [sub_add_cancel,zero_add,add_zero] using
    ((gram_split q s i j j H r).add (same_center q s i j H hs)).add ha

#print axioms window_subset
#print axioms window_normalized
#print axioms neutral_difference
#print axioms off_center
#print axioms same_center
#print axioms normalization
#print axioms analytic_eq
#print axioms gram_split
#print axioms off_gram
#print axioms same_gram
end
end PrimeGap37.GateAuditCenter

end
