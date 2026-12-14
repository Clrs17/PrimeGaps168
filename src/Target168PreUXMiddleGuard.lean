import Target168PreUXWordMap
import Target168PreUXColumnDelta
import Target168PreUXFaceGuard

/-! Actual middle coefficient and denominator under a matched
pair of ordered labels, applied on the original integer. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open GateAuditCenter (Test)
open ExtQ (factorProduct)
variable {x R m n d g j k : ℕ} {T : Test} {l r : List ℕ} {e : ℕ ↪ ℕ} {δ : ℝ}

theorem height_face (hl : ExtY.Legal T j k) : height T ∈ faces := by
  cases T with
  | inner | last => simp [height,faces]
  | single s =>
    cases s with
    | zero => simp [height,faces]
    | succ s => exact (face_row hl.2.2.2.1).1

theorem mass_door (hs : Squarefree d) (ht : Squarefree g)
    (he : d.primeFactors.map e = g.primeFactors)
    (h : SameFaces x δ e d.primeFactors) (hl : ExtY.Legal T j k) :
    height T ≤ wt x d ↔ height T ≤ wt x g := by
  have hh := h.low d.primeFactors Subset.rfl _ (height_face hl)
  rw [he,RoughInner.actual_mass hs,RoughInner.actual_mass ht] at hh
  exact not_lt.symm.trans ((not_congr hh).trans not_lt)

theorem SameFaces.entry (hl : ExtY.Legal T j k)
    (hs : Squarefree m) (ht : Squarefree n) (hd : d ∈ m.divisors) (hg : g ∈ n.divisors)
    (hD : d.primeFactors.map e = g.primeFactors)
    (hQ : (m/d).primeFactors.map e = (n/g).primeFactors)
    (hM : m.primeFactors.map e = n.primeFactors)
    (h : SameFaces x δ e m.primeFactors) :
    Near δ (2*middleCap T) (middleEntry T x d (m/d)) (middleEntry T x g (n/g)) := by
  have hd' := (Nat.mem_divisors.mp hd).1
  have hg' := (Nat.mem_divisors.mp hg).1
  have h1 := mass_door (sq_div hs hd') (sq_div ht hg') hD
    (h.restrict (by rw [←complement_set hd]; exact subset_union_left)) hl
  have h2 := mass_door (sq_div hs (Nat.div_dvd_of_dvd hd'))
    (sq_div ht (Nat.div_dvd_of_dvd hg')) hQ
    (h.restrict (by rw [←complement_set hd]; exact subset_union_right)) hl
  have h3 := h.middle_near hl
  have h4 := h.group_count (height_face hl)
  rw [hM] at h3 h4
  let u := ((groupList x (height T) n.primeFactors).card:ℝ)⁻¹
  have hu : |u| ≤ 1 := by
    unfold u
    rw [abs_of_nonneg (by positivity)]
    by_cases hz : (groupList x (height T) n.primeFactors).card = 0
    · simp [hz]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hz)
  have h5 := ((Near.const u h.pos).weaken h.pos hu).mul h3
  rw [mul_one] at h5
  simp only [middleEntry,middleSlot,complement_set hd,complement_set hg,h4]
  exact Near.branch h.pos h5.nonneg (and_congr h1 h2) (fun _ => h5)

theorem prime_range {p : ℕ} (hu : m ≤ 2*x) (hp : p ∈ m.primeFactors) :
    p ∈ Icc 1 (2*x) := by
  obtain ⟨hp,hd,hm⟩ := Nat.mem_primeFactors.mp hp
  exact mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd).trans hu⟩

theorem compare_middle (hl : ExtY.Legal T j k) :
    ∀ᶠ x : ℕ in atTop, ∀ R : ℕ, 44 ≤ R →
    ∀ (l r : List ℕ) (m n d g : ℕ), Squarefree m → Squarefree n →
    m ≤ 2*x → n ≤ 2*x → d ∈ m.divisors → g ∈ n.divisors →
    normRun x R l d ≠ 0 → normRun x R l g ≠ 0 →
    normRun x R r (m/d) ≠ 0 → normRun x R r (n/g) ≠ 0 →
    ¬ onGate x R m →
    Near (2/(R:ℝ)) (2*middleCap T) (middleEntry T x d (m/d)) (middleEntry T x g (n/g)) := by
  filter_upwards [GateAuditSel.card_eventually,eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with x hc hx hL
  intro R hR l r m n d g hs ht hu hv hd hg ha hb he hf hn
  obtain ⟨e,hD,hQ,hM,hb'⟩ := joint_words hs ht hd hg ha hb he hf
  have hr : allRough x m := by
    intro p hp
    rw [←complement_set hd,mem_union] at hp
    rcases hp with hp|hp
    · exact (run_live (x:=x) (R:=R) (l:=l) (m:=d)
        (fun hh => ha (by rw [normRun,hh,zero_div]))).2.1 p hp
    exact (run_live (x:=x) (R:=R) (l:=r) (m:=m/d)
      (fun hh => he (by rw [normRun,hh,zero_div]))).2.1 p hp
  have hcard := hc m ⟨Nat.pos_of_ne_zero hs.ne_zero,by omega,(ExtP.strict_rough_iff hx).mpr hr⟩
  apply SameFaces.entry hl hs ht hd hg hD hQ hM
  apply gate_match hx hL hR hn hcard (ExtQ.factorProduct_dvd hs Subset.rfl)
  intro p hp
  exact ⟨prime_range hu hp,prime_range hv (hM ▸ mem_map.mpr ⟨p,hp,rfl⟩),hb' p hp⟩

theorem entry_cap (hl : ExtY.Legal T j k) :
    ∀ᶠ x : ℕ in atTop, ∀ m, Squarefree m → m ≤ 2*x →
    ∀ d ∈ m.divisors, |middleEntry T x d (m/d)| ≤ 2*middleCap T := by
  filter_upwards [GateAuditSel.card_eventually,eventually_gt_atTop 1] with x hc hx
  intro m hs hu d hd
  by_cases hm : middleEntry T x d (m/d) = 0
  · have he : SameFaces x 0 (Function.Embedding.refl ℕ) ∅ := by
      refine ⟨le_rfl,by simp,by simp,?_,?_⟩ <;> intro D hD y hy <;> simp
    rw [hm,abs_zero]
    exact mul_nonneg (by norm_num) (he.middle_near hl).nonneg
  obtain ⟨h1,_⟩ := middle_live hl hx hd (by omega) hm
  have h2 : SameFaces x 0 (Function.Embedding.refl ℕ) m.primeFactors := by
    refine ⟨le_rfl,hc m h1,?_,?_,?_⟩
    · intro p hp
      exact (Near.const _ le_rfl).weaken le_rfl (wt_range hx (prime_range hu hp))
    · intro D hD y hy; simp
    intro D hD y hy; simp
  exact (h2.entry hl hs hs hd hd (by simp) (by simp) (by simp)).left

#print axioms height_face
#print axioms SameFaces.entry
#print axioms compare_middle
#print axioms entry_cap
end PrimeGap37.PreUX
