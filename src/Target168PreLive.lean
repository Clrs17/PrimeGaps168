import Target168PreFRO
import Target168ExtO

/-!
Real supports, levels and fixed coherent class in
target168_rough_inverse.md §§1,6,9 and target168_periodfront_sw.md §1.

The gate conclusion of O is applied to the actual preimage of a Y level.
The selected support is fixed before the colouring. In particular, no
existential hit certificate for an unrelated modulus is substituted.
-/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFRO
open PrimeGap37.Helmert
open Box (Owner)
open Local (Index)
open Mass (W)
open GateAuditFrozen (H)
open GateAuditCenter (Test Item Hits modulus support product)
open GateAuditOrdinary (physical)
open MissingMacro (mass)
open MissingMacro.GateAudit.Reserved (Gate)
open RoughChoice (root)

variable {x w j k : ℕ} {i : Owner} {T : Test}

/-- The grid section actually used by O for each of the three tests. -/
def rowHeight : Test → ℝ
  | .inner _ _ => 0.524960
  | .last _ => 0.524960
  | .single b => ((RoughSchedule.grid[b]!).1 : ℝ) / 1000000

/-- Statement of O's section, mass and microgrid bounds on one support.
The same S determines both the bare product and the full level. -/
structure SupportFacts (T : Test) (S : Finset (Index x w)) : Prop where
  squarefree : Squarefree (ExtY.level S)
  gate : ∀ A : ℝ, Gate (RoughInteger.marks x (ExtY.level S)) (rowHeight T) A 0.000003
  bare_mass : mass (RoughInteger.marks x (ExtY.bare S)) ≤ rowHeight T
  lower : ExtO.microFloor (physical x (ExtY.bare S)) ≤ physical x (ExtY.level S)
  upper : physical x (ExtY.level S) ≤ ExtO.microFloor (physical x (ExtY.bare S)) + 0.000004
  exponent : physical x (ExtY.level S) < 0.539

/-- Use O's pointwise lemmas on these u,v,e, not just the existence of
some hit at this test. The last test shares the inner rectangle. -/
theorem hit_support_facts (hl : ExtY.Legal T j k) (hx : 1 < x) (hs : Squarefree w)
    (hp : ∀ z ∈ RoughInteger.marks x w, z ≤ 0.000003)
    (hm : mass (RoughInteger.marks x w) ≤ 0.000001)
    {u v : Item i x w} {e : Hits x w} (h : ExtO.RealHit j k u v e) :
    SupportFacts T (support e) := by
  obtain ⟨hu,hv,ha,hc⟩ := h
  cases T with
  | inner b d =>
    obtain ⟨sq,g,m,l,r,t⟩ := ExtO.inner_modulus_certificate hx hs hu hv ha hc hl.1 hl.2.1 hp hm
    exact ⟨sq,g,m,l,r,t⟩
  | last b =>
    obtain ⟨sq,g,m,l,r,t⟩ := ExtO.inner_modulus_certificate hx hs hu hv ha hc hl.1 hl.2.1 hp hm
    exact ⟨sq,g,m,l,r,t⟩
  | single b =>
    obtain ⟨hj,hk,hk',hb,hjk⟩ := hl
    obtain ⟨sq,g,m,l,r,t⟩ := ExtO.single_modulus_certificate hx hs hu hv ha hc
      hj hk hk' hb hjk hp hm
    exact ⟨sq,g,m,l,r,t⟩

/-- A common threshold works for every legal test and every hit above
every live support, before a choice of colour. -/
theorem support_facts_eventually :
    ∀ᶠ x : ℕ in atTop, ∀ (T : Test) (i : Owner) (j k : ℕ), ExtY.Legal T j k →
      ∀ S ∈ ExtY.live i j k x (W H x), SupportFacts T S := by
  filter_upwards [ExtO.actual_wheel_eventually H] with x h
  intro T i j k hl S hS
  obtain ⟨u,v,e,hu,hv,ha,hc,rfl⟩ := (mem_filter.mp hS).2
  exact hit_support_facts hl h.1 h.2.1 h.2.2.1 h.2.2.2
    (u := u) (v := v) (e := e) ⟨hu,hv,ha,hc⟩

/-- Full product, with the wheel included once. -/
def fullLevel (x w : ℕ) : ℕ := ExtY.level (univ : Finset (Index x w))

theorem level_dvd_full (S : Finset (Index x w)) : ExtY.level S ∣ fullLevel x w :=
  Nat.mul_dvd_mul_left w (prod_dvd_prod_of_subset S univ (fun p => p.val) (subset_univ S))

theorem full_squarefree (x : ℕ) (hw : Squarefree w) : Squarefree (fullLevel x w) := by
  let e : Hits x w := fun _ => (true,false)
  have hs : support e = univ := by ext p; simp [support,e]
  rw [fullLevel, ← hs, ExtY.level_hit]
  exact ExtO.modulus_squarefree e hw

theorem full_prime_product (x : ℕ) (hw : Squarefree w) :
    (∏ p ∈ (fullLevel x w).primeFactors, p) = fullLevel x w :=
  Nat.prod_primeFactors_of_squarefree (full_squarefree x hw)

/-- Original real level bound and the integer range used by the coarse
progression counts. -/
theorem size_of_exponent {q : ℕ} (hx : 1 < x) (hq : 0 < q)
    (ht : physical x q < 0.539) :
    (q : ℝ) < (x : ℝ)^(0.539 : ℝ) ∧ q ≤ x^2 := by
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hreal : (q : ℝ) < (x : ℝ)^(0.539 : ℝ) :=
    (Real.logb_lt_iff_lt_rpow hx' hq').mp ht
  refine ⟨hreal, ?_⟩
  have hsq : (q : ℝ) ≤ (x : ℝ)^2 := by
    calc
      _ ≤ (x : ℝ)^(0.539 : ℝ) := hreal.le
      _ ≤ (x : ℝ)^((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx'.le (by norm_num)
      _ = _ := Real.rpow_natCast _ _
  exact_mod_cast hsq

/-- Exact preimage of a real Y modulus. The hit is required to have
modulus Q and the very support used in all fields of SupportFacts. -/
theorem live_preimage {q : ℕ} (hq : q ∈ (ExtY.live i j k x w).image ExtY.level) :
    ∃ S ∈ ExtY.live i j k x w, ExtY.level S = q ∧
      ∃ (u v : Item i x w) (e : Hits x w),
        ExtO.RealHit j k u v e ∧ support e = S ∧ modulus e = q := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hq
  obtain ⟨u,v,e,hu,hv,ha,hc,he⟩ := (mem_filter.mp hS).2
  exact ⟨S,hS,rfl,u,v,e,⟨hu,hv,ha,hc⟩,he,by rw [← he, ExtY.level_hit]⟩

/-- All arithmetic conditions on the same actual level of the Y sum. -/
structure LiveFacts (T : Test) (i : Owner) (j k x w a q : ℕ) : Prop where
  attained : ∃ S ∈ ExtY.live i j k x w, ExtY.level S = q ∧ SupportFacts T S ∧
    ∃ (u v : Item i x w) (e : Hits x w),
      ExtO.RealHit j k u v e ∧ support e = S ∧ modulus e = q
  squarefree : Squarefree q
  positive : 0 < q
  level_lt : (q : ℝ) < (x : ℝ)^(0.539 : ℝ)
  le_sq : q ≤ x^2
  divides : q ∣ fullLevel x w
  unit : a.Coprime q

/-- The threshold is chosen before all tests, colours and representatives.
The representative is fixed on the full product before summing over q. -/
theorem live_facts_eventually :
    ∀ᶠ x : ℕ in atTop, ∀ (T : Test) (i : Owner) (j k : ℕ), ExtY.Legal T j k →
      ∀ ω : ExtY.Colour x (W H x) i, ∀ a : ℕ, ExtY.Projects (root x) ω a →
      a.Coprime (fullLevel x (W H x)) ∧
      ∀ q ∈ (ExtY.live i j k x (W H x)).image ExtY.level, LiveFacts T i j k x (W H x) a q := by
  filter_upwards [support_facts_eventually, eventually_gt_atTop 1,
    Period.eventually_large H] with x hs hx hp
  intro T i j k hl ω a ha
  have hu := ExtY.projects_coprime ha ((RoughChoice.root_spec x).2 i) hp
  refine ⟨hu univ, ?_⟩
  intro q hq
  obtain ⟨S,hS,rfl,hatt⟩ := live_preimage hq
  have hc := hs T i j k hl S hS
  have hpos := ExtY.level_pos S (Mass.W_positive H x)
  obtain ⟨hlow,hhigh⟩ := size_of_exponent hx hpos hc.exponent
  exact ⟨⟨S,hS,rfl,hc,hatt⟩,hc.squarefree,hpos,hlow,hhigh,level_dvd_full S,hu S⟩

/-- The single F representative also works for Y, simultaneously on the
prime product used by the distribution theorems and on each live level. -/
theorem coherent_live_eventually :
    ∀ᶠ x : ℕ in atTop, ∀ (T : Test) (i : Owner) (j k : ℕ), ExtY.Legal T j k →
      ∀ ω : ExtY.Colour x (W H x) i,
      let a := ExtF.coherent x (W H x) i (root x) ω (Mass.W_positive H x)
      ExtY.Projects (root x) ω a ∧
      a.Coprime (∏ p ∈ (fullLevel x (W H x)).primeFactors, p) ∧
      ∀ q ∈ (ExtY.live i j k x (W H x)).image ExtY.level,
        q ∣ (∏ p ∈ (fullLevel x (W H x)).primeFactors, p) ∧ LiveFacts T i j k x (W H x) a q := by
  filter_upwards [live_facts_eventually] with x h
  intro T i j k hl ω
  have ha := projects_coherent (root x) ω (Mass.W_positive H x)
  obtain ⟨hu,hq⟩ := h T i j k hl ω _ ha
  have hfull := full_prime_product x (ExtO.presieving_squarefree H x)
  dsimp only
  rw [hfull]
  exact ⟨ha,hu,fun q h => ⟨(hq q h).divides,hq q h⟩⟩

#print axioms hit_support_facts
#print axioms support_facts_eventually
#print axioms level_dvd_full
#print axioms full_squarefree
#print axioms full_prime_product
#print axioms size_of_exponent
#print axioms live_preimage
#print axioms live_facts_eventually
#print axioms coherent_live_eventually
end PrimeGap37.PreFRO
end
