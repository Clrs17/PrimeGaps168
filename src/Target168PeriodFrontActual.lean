import Target168PeriodFrontWitness

/-! target168_periodfront_bilinear.md §§1, 9.
Realize the selected mass by divisors of the actual squarefree integer.
'logAt' is definitionally GateAuditOrdinary.physical on the same x and m. -/
noncomputable section
open Finset
namespace PrimeGap37.PeriodFront.Bilinear
open SAudit PrimeGap37.MissingMacro PrimeGap37.MissingMacro.GateAudit

def logAt (x m : ℕ) : ℝ := Real.log m / Real.log x
def marks (x m : ℕ) := m.primeFactors.image (logAt x)

variable {x m : ℕ} {V : Root}

theorem logAt_lt (hx : 1<x) {p q : ℕ} (hp : 0<p) (hq : 0<q) :
    logAt x p < logAt x q ↔ p<q := by
  unfold logAt
  rw [div_lt_div_iff_of_pos_right (Real.log_pos (by exact_mod_cast hx)),
    Real.log_lt_log_iff (by exact_mod_cast hp) (by exact_mod_cast hq)]
  exact Nat.cast_lt

theorem logAt_inj (hx : 1<x) (m : ℕ) : Set.InjOn (logAt x) m.primeFactors := by
  intro p hp q hq he
  have hp' := (Nat.prime_of_mem_primeFactors hp).pos
  have hq' := (Nat.prime_of_mem_primeFactors hq).pos
  rcases lt_trichotomy p q with h|h|h
  · exact ((logAt_lt hx hp' hq').mpr h).ne he |>.elim
  · exact h
  · exact ((logAt_lt hx hq' hp').mpr h).ne he.symm |>.elim

theorem marks_mass (hx : 1<x) (hm : Squarefree m) :
    mass (marks x m) = logAt x m := by
  unfold mass marks
  rw [sum_image (logAt_inj hx m)]
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  unfold logAt
  rw [Nat.cast_prod,Real.log_prod (fun p h =>
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero),sum_div]

theorem marks_lower (hx : 1<x) {p : ℕ} (hp : 0<p) :
    below (marks x m) (logAt x p) =
      ∑ q ∈ m.primeFactors.filter (·<p), logAt x q := by
  have he : (marks x m).filter (· < logAt x p) =
      (m.primeFactors.filter (·<p)).image (logAt x) := by
    ext r
    constructor
    · intro h
      obtain ⟨hm,hr⟩ := mem_filter.mp h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,
        (logAt_lt hx (Nat.prime_of_mem_primeFactors hq).pos hp).mp hr⟩,rfl⟩
    · intro h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      obtain ⟨hq',hl⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_image_of_mem _ hq',
        (logAt_lt hx (Nat.prime_of_mem_primeFactors hq').pos hp).mpr hl⟩
  rw [below,he,mass,sum_image]
  exact (logAt_inj hx m).mono (Finset.coe_subset.mpr (filter_subset _ _))

theorem choose_integer (hx : 1<x) (hm : Squarefree m) (hv : V ⊆ marks x m) :
    ∃ r q : ℕ, m=r*q ∧ marks x r=marks x m \ V ∧ marks x q=V := by
  let U := m.primeFactors.filter (fun p => logAt x p ∈ V)
  have hu : U ⊆ m.primeFactors := filter_subset _ _
  have hv' : U.image (logAt x)=V := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp hp).2
    · intro ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (hv ht)
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,ht⟩,rfl⟩
  have h1 : ∀ p ∈ U, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hu hp)
  have h2 : ∀ p ∈ m.primeFactors \ U, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  refine ⟨∏ p ∈ m.primeFactors \ U, p,∏ p ∈ U, p,?_,?_,?_⟩
  · rw [prod_sdiff hu,Nat.prod_primeFactors_of_squarefree hm]
  · rw [marks,Nat.primeFactors_prod h2, image_sdiff_of_injOn (logAt_inj hx m) hu,hv']
    rfl
  · rw [marks,Nat.primeFactors_prod h1,hv']

variable {H A a u I γ d e l : ℝ} {dual : Bool}

theorem first_order_integer (hx : 1<x)
    (w : Reserved.Window (marks x m) H A d e) {p : ℕ} (hp : p∈m.primeFactors) :
    logAt x p ≤ d+0.000001 + ∑ q ∈ m.primeFactors.filter (·<p), logAt x q := by
  rw [← marks_lower hx (Nat.prime_of_mem_primeFactors hp).pos]
  exact first_order w _ (mem_image_of_mem _ hp)

theorem schedule_integer (hx : 1<x) (hm : Squarefree m)
    (ho : RoughSchedule.ok H a u I) (w : Reserved.Window (marks x m) H A d e)
    (hl : 0.515 ≤ l) (hl' : l ≤ H)
    (hlq : l ≤ logAt x m) (huq : logAt x m ≤ l+0.000004)
    (hg : a-0.000007 ≤ γ) (hg' : γ ≤ 0.5)
    (hw : if dual then 0.46 ≤ γ else γ ≤ 0.46)
    (hd : d ≤ (H-l)/3+0.000004) (he : e ≤ (H-l)/2+0.000004)
    (hf : e ≤ H-l+0.000003) (ha : A ≤ a-0.00005) :
    ∃ r q v₀ D : ℕ, m=r*q ∧ r.Coprime q ∧ v₀∣q ∧ D∣r ∧
      Input (logAt x m) γ (γ-logAt x r) (Joint dual (logAt x v₀)) (logAt x D) := by
  rw [← marks_mass hx hm] at hlq huq ⊢
  obtain ⟨V,B,C,hv,hb,hc,hi⟩ := schedule_input ho w hl hl' hlq huq hg hg' hw hd he hf ha
  obtain ⟨y,s,hy,hy',_⟩ := choose_integer hx hm hv.1
  have hys : Squarefree (y*s) := hy ▸ hm
  have hbs : B ⊆ marks x y := by rw [hy']; exact hb.1
  obtain ⟨r,v₀,hr,hr',hv'⟩ := choose_integer hx hys.of_mul_left hbs
  have hrs : Squarefree (r*v₀) := hr ▸ hys.of_mul_left
  rw [hy'] at hr'
  have hcs : C ⊆ marks x r := by rw [hr']; exact hc
  obtain ⟨z,D,hz,_,hd'⟩ := choose_integer hx hrs.of_mul_left hcs
  have hdz : Squarefree (z*D) := hz ▸ hrs.of_mul_left
  have hmq : m=r*(v₀*s) := by rw [hy,hr,mul_assoc]
  have hmq' : Squarefree (r*(v₀*s)) := hmq ▸ hm
  refine ⟨r,v₀*s,v₀,D,hmq,Nat.coprime_of_squarefree_mul hmq',
    dvd_mul_right _ _,by rw [hz]; exact dvd_mul_left _ _,?_⟩
  rw [← marks_mass hx hrs.of_mul_left,hr',← marks_mass hx hrs.of_mul_right,hv',
    ← marks_mass hx hdz.of_mul_right,hd']
  exact hi

#print axioms logAt_lt
#print axioms logAt_inj
#print axioms marks_mass
#print axioms marks_lower
#print axioms choose_integer
#print axioms first_order_integer
#print axioms schedule_integer
end PrimeGap37.PeriodFront.Bilinear
