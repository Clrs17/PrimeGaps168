import Target168PreRowsLegalRaw
import Target168PreRowsScaleRef
/-! Compare every observed sample to the same physical Q (before b
is divided out) and the true Poisson weight at |c| and uvw/H_b. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT PreRegular PreShared ExtV ExtVRows
variable {H u s l m : ℝ} {X N g e : ℕ} {t : PreDiv.Triple} {L B P Q : ℝ}
  {S : Finset ℕ} {R : ℕ → Finset ℕ}
  {j : Coherent} {α : ℕ → ℂ} {f : Fin N → ℕ}
set_option maxHeartbeats 3500000

def originalWeight (Hb : ℝ) (a : Sample g e) :=
  poissonWeight ((e:ℝ)*a.c₀.natAbs)
    ((a.u.val:ℝ)*a.v.val*((a.s.val:ℝ)*g) / Hb)

def originalTerm (d : Raw) (Hb : ℝ) (b : ℕ) (j : Coherent) (α : ℕ → ℂ)
    (f : Fin N → ℕ) : ℝ :=
  if h : ∃ a : Sample (pair d).1 (pair d).2, Reads d a then
    outer h.choose * originalWeight Hb h.choose * ‖both h.choose b j α f‖
  else 0

theorem original_eq {d : Raw} {a : Sample g e} (h : Reads d a) (hk : pair d = (g,e))
    (hg : 0 < g) (he : 0 < e) (Hb : ℝ) (b : ℕ) (j : Coherent) (α : ℕ → ℂ) (f : Fin N → ℕ) :
    originalTerm d Hb b j α f = outer a * originalWeight Hb a * ‖both a b j α f‖ := by
  have hk₁ : (pair d).1 = g := congrArg Prod.fst hk
  have hk₂ : (pair d).2 = e := congrArg Prod.snd hk
  subst g e
  have ha : ∃ x : Sample (pair d).1 (pair d).2, Reads d x := ⟨a,h⟩
  have h' := ha.choose_spec
  have hz : ha.choose = a := PreHit.sample_ext (Subtype.ext (h'.s.trans h.s.symm))
    (Subtype.ext (Nat.eq_of_mul_eq_mul_left hg (h'.u.trans h.u.symm)))
    (Subtype.ext (Nat.eq_of_mul_eq_mul_left hg (h'.v.trans h.v.symm)))
    (mul_left_cancel₀ (show ((pair d).2:ℤ) ≠ 0 by exact_mod_cast he.ne') (h'.c.trans h.c.symm))
  rw [originalTerm,dite_eq_left ha,hz]

structure Minimum (Z : Physical) (t : PreDiv.Triple) (S : Finset ℕ) (R : ℕ → Finset ℕ) : Prop where
  occurs : ∃ v ∈ S, ∃ r ∈ R v, Z.Q = PreDiv.b t*v*r
  lower : ∀ v ∈ S, ∀ r ∈ R v, Z.Q ≤ PreDiv.b t*v*r

variable {Z : Physical} {k : ShellKey} {z : Entry Raw H u s l m}

theorem minimum_range (F : PreDiv.Linked Z.x H u s l m t S R)
    (h : Minimum Z t S R) {v r : ℕ} (hv : v ∈ S) (hr : r ∈ R v) :
    (Z.x:ℝ)^Z.q ≤ ((PreDiv.b t*v*r:ℕ):ℝ) ∧
    ((PreDiv.b t*v*r:ℕ):ℝ) ≤ 2*(Z.x:ℝ)^Z.q := by
  obtain ⟨w,hw,p,hp,hz⟩ := h.occurs
  rw [show (Z.x:ℝ)^Z.q = Z.Q from index_rpow Z (Nat.pos_of_ne_zero Z.squarefree.ne_zero)]
  refine ⟨Nat.cast_le.mpr (h.lower _ hv _ hr),?_⟩
  rw [hz]
  exact (F.same _ hv _ hr _ hw _ hp).2.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (by positivity))

def commonPref (Z : Physical) (m : ℝ) (t : PreDiv.Triple) :=
  prefactor Z.x Z.q m (Z.index (PreDiv.A t)) (Z.index (PreDiv.b t)) (Z.index (PreDiv.P t)) truncEps

def commonHb (Z : Physical) (m : ℝ) (t : PreDiv.Triple) :=
  Hb Z.x Z.q m (Z.index (PreDiv.P t)) truncEps

def referencePref (z : Entry Raw H u s l m) :=
  prefactor z.Y.x z.Y.q m (datum z.S z.a).A (datum z.S z.a).B (datum z.S z.a).P truncEps

theorem actual_weight (F : PreDiv.Linked Z.x H u s l m t S R) (h : Minimum Z t S R)
    (a : Legal Z.x t j α f L B P Q k z)
    (hY : ∃ v ∈ S, ∃ r ∈ R v, z.Y.Q = PreDiv.b t*v*r)
    {d : Raw} (hd : d ∈ z.I) (hs : within S R d) (hr : Reads d (z.σ d)) :
    commonPref Z m t ^ 2 * originalWeight (commonHb Z m t) (z.σ d) ≤
    1024 * (referencePref z ^ 2 * poissonWeight z.a.C (Kprime z.S z.a)) := by
  have hu := minimum_range F h hs.1 hs.2.1
  have hv := minimum_range F h hs.1 hs.2.2.1
  obtain ⟨v,hv',r,hr',hy⟩ := hY
  have hy' := minimum_range F h hv' hr'
  rw [← hy] at hy'
  have hb : z.a.h.b z.Y = PreDiv.b t := congrArg PreDiv.b a.triple
  have hg := Leg.g_pos z.S z.a.h z.a.partner
  have hh := a.window.win d hd
  have hw := a.window.wc d hd
  have hw' := hh.s
  have hc := a.window.lc d hd
  obtain ⟨h₁,_,h₃,h₄,_⟩ := tv_scales z.S z.a
  rw [h₁] at hw'
  rw [h₃] at hw
  rw [Czero,h₄,div_le_iff₀ (by exact_mod_cast Leg.e_pos z.S z.a.h z.a.partner z.a.c),
      mul_comm] at hc
  have hw₂ : ((z.σ d).s.val:ℝ)*Leg.g z.S z.a.h z.a.partner ≤
      2*(Leg.w z.S z.a.h z.a.partner:ℝ) := by
    rw [Leg.w,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw' (by positivity)
  have h₅ := aligned z.S z.a (q:=Z.q)
    (Nat.cast_pos.mpr (z.σ d).u.property) (Nat.cast_pos.mpr (z.σ d).v.property)
    (mul_pos (Nat.cast_pos.mpr (z.σ d).s.property) (Nat.cast_pos.mpr hg))
    (by rw [hb,a.base]
        rw [← hr.s,← hr.u] at hu
        push_cast at hu
        simpa only [mul_assoc] using! hu)
    (by rw [hb,a.base]
        rw [← hr.s,← hr.v] at hv
        push_cast at hv
        simpa only [mul_assoc] using! hv)
    (by rw [a.base];exact hy') ⟨hw,hw₂⟩ hc
  have hp : z.a.h.P z.Y = PreDiv.P t := congrArg PreDiv.P a.triple
  have ha : z.a.h.A z.Y = PreDiv.A t := congrArg PreDiv.A a.triple
  dsimp only [referencePref,commonPref,commonHb,originalWeight,datum,Leg.peeled,Physical.index] at h₅ ⊢
  simpa only [a.base,ha,hb,hp] using! h₅

end PrimeGap37.PreMoving
end

/-! The original Poisson majorant of the nonzero frequencies in one
sign shell, paid on the left of the final square root. -/
noncomputable section
open Finset
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT PreRegular PreShared ExtV ExtVRows
variable {H u s l m : ℝ} {N : ℕ} {t : PreDiv.Triple} {L B P Q : ℝ}
  {S : Finset ℕ} {R : ℕ → Finset ℕ}
  {j : Coherent} {α : ℕ → ℂ} {f : Fin N → ℕ}
  {Z : Physical} {k : ShellKey} {z : Entry Raw H u s l m}
set_option maxHeartbeats 3500000

theorem one_group (F : PreDiv.Linked Z.x H u s l m t S R) (h : Minimum Z t S R)
    (a : Legal Z.x t j α f L B P Q k z)
    (hY : ∃ v ∈ S, ∃ r ∈ R v, z.Y.Q = PreDiv.b t*v*r)
    {I : Finset Raw} (hI : Faithful I z)
    (hJ : ∀ d ∈ I, within S R d) (hk : ∀ d ∈ I, pair d = k.1) :
    (∑ d ∈ I, commonPref Z m t ^ 2 *
      originalTerm d (commonHb Z m t) (PreDiv.b t) j α f) ≤
      1024 * (value z j α f)^2 := by
  obtain ⟨rfl,hr⟩ := hI
  let G := gNat z.S z.a
  let e := Leg.e z.S z.a.h z.a.partner z.a.c
  have he := Leg.e_pos z.S z.a.h z.a.partner z.a.c
  let X := first (z.a.h.b z.Y) G.val α f z.σ z.ρ
  let Y := second (z.a.h.b z.Y) α f z.σ z.τ
  let M := sharedL G e j f
  have hw : 0 ≤ poissonWeight z.a.C (Kprime z.S z.a) := by
    have ha : 0 < Kprime z.S z.a := Real.rpow_pos_of_pos (base_pos z.Y) _
    rw [poisson_eq z.a.Cpos.le ha]
    exact div_nonneg (sq_nonneg _) (pow_nonneg (add_nonneg ha.le z.a.Cpos.le) _)
  have henv : 0 ≤ envelope z.I z.σ X Y M z.a.C (Kprime z.S z.a) := by
    unfold envelope
    exact sum_nonneg fun _ _ => mul_nonneg (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hw) (norm_nonneg _)
  change _ ≤ 1024 * (referencePref z *
    Real.sqrt (envelope z.I z.σ X Y M z.a.C (Kprime z.S z.a)))^2
  rw [mul_pow,Real.sq_sqrt henv,envelope,mul_sum,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hz := hr d hd
  have hp : pair d = (G.val,e) := (hk d hd).trans a.key.symm
  have h₁ := actual_weight F h a hY hd (hJ _ hd) hz
  have h₂ : ‖rowInner (M (group (z.σ d))) (X d) (Y d)‖ =
      ‖both (z.σ d) (PreDiv.b t) j α f‖ := by
    rw [← show z.a.h.b z.Y = PreDiv.b t from congrArg PreDiv.b a.triple]
    exact transformed_abs G _ z.σ z.ρ z.τ j α f he d (a.window.row d hd) (a.window.other d hd)
  rw [original_eq hz hp G.property he,h₂]
  have ho : 0 ≤ outer (z.σ d) := by unfold outer; positivity
  simpa only [mul_assoc,mul_comm,mul_left_comm] using!
    (mul_le_mul_of_nonneg_right h₁ (mul_nonneg ho
      (norm_nonneg (both (z.σ d) (PreDiv.b t) j α f))))

end PrimeGap37.PreMoving
end

/-! Uniform bound on every finite subset of the original nonzero
frequencies. Squared contributions are summed before taking one root. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT PreRegular PreShared ExtV ExtVRows
variable {H u s l m η : ℝ} {N : ℕ} {t : PreDiv.Triple} {L B P Q : ℝ}
  {S : Finset ℕ} {R : ℕ → Finset ℕ}
  {α : ℕ → ℂ} {f : Fin N → ℕ}
  {Z : Physical} {J : Finset Raw}
set_option maxHeartbeats 4200000

theorem partition (F : PreDiv.Linked Z.x H u s l m t S R)
    (hJ : ∀ d ∈ J, within S R d) (j : Coherent)
    (a : Literature Z.x m α f L B P Q)
    (hm : 0 ≤ m) (hp : PreDiv.P t ≤ Z.x^4) (hl : l+0.000004 ≤ 1) :
    ∃ tag : Raw → ShellKey, ∀ k ∈ J.image tag,
      ∃ z : Entry Raw H u s l m, Legal Z.x t j α f L B P Q k z ∧
      (∃ w ∈ S, ∃ r ∈ R w, z.Y.Q = PreDiv.b t*w*r) ∧
      Faithful (J.filter (fun d => tag d = k)) z ∧
      ∀ d ∈ J.filter (fun d => tag d = k), pair d = k.1 := by
  let A := fun k (hk : k ∈ J.image pair) => Classical.choice (anchor_exists F hJ hk)
  let tag := fun d : Raw =>
    if h : d ∈ J then
      (pair d,(slot_exists (A _ (mem_image_of_mem pair h)).K_pos (hJ d h).2.2.2).choose)
    else ((0,0),0,false,false)
  have h₁ (d : Raw) (hd : d ∈ J) : (tag d).1 = pair d := by
    simp only [tag,dite_eq_left hd]
  refine ⟨tag,fun k hk => ?_⟩
  have h₂ : k.1 ∈ J.image pair := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
    rw [h₁ d hd]
    exact mem_image_of_mem _ hd
  let I := J.filter (fun d => tag d = k)
  have h₃ (d : Raw) (hd : d ∈ I) : pair d = k.1 := by
    obtain ⟨hd,h'⟩ := mem_filter.mp hd
    exact (h₁ d hd).symm.trans (congrArg Prod.fst h')
  have h₄ (d : Raw) (hd : d ∈ I) : InSlot (A _ h₂).K d.c k.2 := by
    have hj : d ∈ J := (mem_filter.mp hd).1
    have h' : tag d = k := (mem_filter.mp hd).2
    have he : (pair d,(slot_exists (A _ (mem_image_of_mem pair hj)).K_pos
        (hJ d hj).2.2.2).choose) = k := by simpa only [tag,dite_eq_left hj] using h'
    exact (show ∀ (r : ShellKey) (hr : r.1 ∈ J.image pair),
      (pair d,(slot_exists (A _ (mem_image_of_mem pair hj)).K_pos (hJ d hj).2.2.2).choose) = r →
        InSlot (A _ hr).K d.c r.2 from by
          rintro r hr rfl
          exact (slot_exists (A _ (mem_image_of_mem pair hj)).K_pos (hJ d hj).2.2.2).choose_spec)
      k h₂ he
  obtain ⟨z,ha,hy,hf⟩ := legal_entry (A _ h₂) k.2 F hJ I (filter_subset _ _) h₃ h₄ j a hm hp hl
  exact ⟨z,ha,hy,hf,h₃⟩

theorem raw_total (F : PreDiv.Linked Z.x H u s l m t S R) (h : Minimum Z t S R)
    (hJ : ∀ d ∈ J, within S R d) (j : Coherent)
    (a : Literature Z.x m α f L B P Q)
    (hc : Common Z.x H u s l m L B P Q η)
    (hp : PreDiv.P t ≤ Z.x^4) (hl : l+0.000004 ≤ 1) :
    commonPref Z m t ^ 2 * (∑ d ∈ J,
      originalTerm d (commonHb Z m t) (PreDiv.b t) j α f) ≤
      1024 * ((Z.x:ℝ)^(-saving+η)*PreDiv.fee t)^2 * geoFee Z.x := by
  obtain ⟨tag,ht⟩ := partition F hJ j a hc.mlo hp hl
  let D := J.image tag
  have hD (k : ShellKey) (hk : k ∈ D) : 0 < k.1.1 ∧ 0 < k.1.2 ∧ k.1.1 ≤ Z.x ∧ k.1.2 ≤ Z.x := by
    obtain ⟨z,hz,_⟩ := ht k hk
    exact hz.range
  have hr := charge_total D Z.x hD
  rw [mul_sum,← sum_fiberwise_of_maps_to (show ∀ d ∈ J, tag d ∈ D from
    fun _ hd => mem_image_of_mem tag hd)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (by positivity :
    0 ≤ 1024 * ((Z.x:ℝ)^(-saving+η)*PreDiv.fee t)^2))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨z,hz,hy,hf,hk'⟩ := ht k hk
  have h' := one_group F h hz hy hf (fun d hd => hJ d (mem_filter.mp hd).1) hk'
  exact h'.trans ((mul_le_mul_of_nonneg_left (hz.squared hc) (by norm_num : (0:ℝ) ≤ 1024)).trans_eq
    (mul_assoc _ _ _).symm)

end PrimeGap37.PreMoving
end
