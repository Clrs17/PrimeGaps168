import Target168RoughInner

/-! target168_gateaudit_labels.md §§1–3. Actual prime factors, one
logarithmic scale, unordered masks and count-once U labels. -/
noncomputable section
open Finset PrimeGap37.RoughInner
namespace PrimeGap37.GateAuditLabels

variable {x a ζ I : ℝ} {m p : ℕ} {D K : Finset ℕ}

def avoid (x a : ℝ) (m : ℕ) : Prop :=
  ∀ U ⊆ m.primeFactors, mass x U < a ∨ 1-a < mass x U

def rough (x η : ℝ) (m : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, η ≤ wt x p

theorem true_window (hx : 32768 ≤ x) (hs : Squarefree m)
    (h₁ : x ≤ m) (h₂ : (m:ℝ) ≤ 2*x) (ha : a ≤ 0.45482) :
    1 ≤ mass x m.primeFactors ∧ mass x m.primeFactors ≤ 16/15 ∧
      mass x m.primeFactors < 2*(1-a) := by
  rw [actual_mass hs]
  have hp : 0 < x := by linarith
  have hd := Real.log_pos (show 1 < x by linarith)
  have hlo := Real.log_le_log hp h₁
  have hr := Real.log_le_log (hp.trans_le h₁) h₂
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne'] at hr
  have hh : 15 * Real.log 2 ≤ Real.log x := by
    have hv : (2:ℝ)^15 ≤ x := by norm_num; exact hx
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity : (0:ℝ) < 2^15) hv
  have hu : Real.log m / Real.log x ≤ 16/15 := (div_le_iff₀ hd).mpr (by linarith)
  exact ⟨(le_div_iff₀ hd).mpr (by linarith),hu,by linarith⟩

lemma cardinal_low {η : ℝ} (hr : rough x η m) (hD : D ⊆ m.primeFactors) :
    (D.card : ℝ)*η ≤ mass x D := by
  have h : ∑ _p ∈ D, η ≤ ∑ p ∈ D, wt x p :=
    sum_le_sum (fun p hp => hr p (hD hp))
  simpa only [sum_const,nsmul_eq_mul,mass] using h

theorem eleven_labels (hr : rough x 0.089 m) (ht : mass x m.primeFactors ≤ 16/15) :
    m.primeFactors.card ≤ 11 := by
  by_contra! he
  have hc : (12:ℝ) ≤ (m.primeFactors.card:ℝ) := by exact_mod_cast he
  linarith [cardinal_low hr (Subset.refl m.primeFactors)]

theorem middle_iff (hl : 1 ≤ mass x m.primeFactors)
    (hu : mass x m.primeFactors < 2*(1-a)) :
    (∃ U ⊆ m.primeFactors, a ≤ mass x U ∧ mass x U ≤ 1-a) ↔
    (∃ U ⊆ m.primeFactors, a ≤ mass x U ∧ a ≤ mass x (m.primeFactors \ U)) := by
  constructor
  · rintro ⟨U,hU,h1,h2⟩
    have hsum : mass x (m.primeFactors \ U) + mass x U = mass x m.primeFactors := sum_sdiff hU
    exact ⟨U,hU,h1,by linarith⟩
  · rintro ⟨U,hU,h1,h2⟩
    have hsum : mass x (m.primeFactors \ U) + mass x U = mass x m.primeFactors := sum_sdiff hU
    rcases le_or_gt (mass x U) (1-a) with h | h
    · exact ⟨U,hU,h1,h⟩
    · exact ⟨m.primeFactors \ U,sdiff_subset,h2,by linarith⟩

theorem no_middle_cut (hl : 1 ≤ mass x m.primeFactors)
    (hu : mass x m.primeFactors < 2*(1-a)) (hg : avoid x a m)
    (hD : D ⊆ m.primeFactors) :
    (a ≤ mass x D ↔ 1-a < mass x D) ∧
    (1-a < mass x D ↔ mass x (m.primeFactors \ D) < a) := by
  have hsum : mass x (m.primeFactors \ D) + mass x D = mass x m.primeFactors := sum_sdiff hD
  have h := hg D hD
  have hb := hg (m.primeFactors \ D) sdiff_subset
  constructor
  · exact ⟨fun hh => h.resolve_left (not_lt.mpr hh),fun _h => by linarith⟩
  · exact ⟨fun _h => hb.resolve_right (by linarith),fun _h => by linarith⟩

/-- These are the possible choices of p in the T p column. -/
def innerMarks (x : ℝ) (m : ℕ) : Finset ℕ :=
  (coarse x m).filter (fun p => wt x p + mass x (fine x m) < 0.4)

theorem triple_marks (h : ∀ p ∈ coarse x m, wt x p + mass x (fine x m) < 0.4) :
    innerMarks x m = coarse x m :=
  filter_true_of_mem h

theorem large_marks (hx : 1 < x) (hg : gap x m)
    (hp : p ∈ m.primeFactors) (hbig : 0.6 < wt x p)
    (hu : mass x m.primeFactors < 1.2) :
    innerMarks x m = (coarse x m).erase p ∧ (innerMarks x m).card ≤ 1 := by
  obtain ⟨hsmall,hcard⟩ := one_large hx hg hu hp hbig
  have hnn : 0 ≤ mass x (fine x m) :=
    sum_nonneg (fun _ h => (wt_pos hx (mem_filter.mp h).1).le)
  have he : innerMarks x m = (coarse x m).erase p := by
    ext q
    rw [innerMarks,mem_filter,mem_erase]
    constructor
    · rintro ⟨hq,hqf⟩
      refine ⟨?_,hq⟩
      rintro rfl
      linarith
    · rintro ⟨hne,hq⟩
      refine ⟨hq,?_⟩
      have hsub : insert q (fine x m) ⊆ m.primeFactors.erase p := by
        apply insert_subset (mem_erase.mpr ⟨hne,(mem_sdiff.mp hq).1⟩)
        intro z hz
        obtain ⟨hzm,hzf⟩ := mem_filter.mp hz
        exact mem_erase.mpr ⟨by rintro rfl; linarith,hzm⟩
      have hle : mass x (insert q (fine x m)) ≤ mass x (m.primeFactors.erase p) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ hz _ => (wt_pos hx (mem_erase.mp hz).2).le)
      have hsum : mass x (insert q (fine x m)) = wt x q + mass x (fine x m) :=
        sum_insert (mem_sdiff.mp hq).2
      linarith
  exact ⟨he,by rwa [he]⟩

/-- The original admissibility search over all nonempty marked subproducts. -/
def splitU (x a ζ : ℝ) (D : Finset ℕ) : Prop :=
  ∃ K ⊆ D, K.Nonempty ∧ mass x K < ζ ∧ mass x (D \ K) < a

/-- The singleton labels in V(D), computed on the same marked primes. -/
def eligible (x a ζ : ℝ) (D : Finset ℕ) : Finset ℕ :=
  D.filter (fun p => wt x p < ζ ∧ mass x (D.erase p) < a)

theorem singleton_outside (ha : a ≤ 0.45482) (hζ : ζ ≤ 2*(1-2*a))
    (hr : rough x (1-2*a) m) (hD : D ⊆ m.primeFactors)
    (hK : K ⊆ D) (hn : K.Nonempty) (hb : mass x K < ζ) :
    ∃ p ∈ D, K = {p} := by
  have hcard : K.card = 1 := by
    have hpos := card_pos.mpr hn
    by_contra hne
    have hl : (2:ℝ) ≤ (K.card:ℝ) := by exact_mod_cast (show 2 ≤ K.card by omega)
    have ht := mul_le_mul_of_nonneg_right hl (show 0 ≤ 1-2*a by linarith)
    linarith [cardinal_low hr (hK.trans hD)]
  obtain ⟨p,hp⟩ := card_eq_one.mp hcard
  exact ⟨p,hK (hp.symm ▸ mem_singleton_self p),hp⟩

theorem split_iff (ha : a ≤ 0.45482) (hζ : ζ ≤ 2*(1-2*a))
    (hr : rough x (1-2*a) m) (hD : D ⊆ m.primeFactors) :
    splitU x a ζ D ↔ (eligible x a ζ D).Nonempty := by
  constructor
  · rintro ⟨K,hK,hn,hb,hrest⟩
    obtain ⟨p,hp,rfl⟩ := singleton_outside ha hζ hr hD hK hn hb
    refine ⟨p,mem_filter.mpr ⟨hp,?_,?_⟩⟩
    · simpa [mass] using hb
    · simpa [sdiff_singleton_eq_erase] using hrest
  · rintro ⟨p,hp⟩
    obtain ⟨hd,hp1,hp2⟩ := mem_filter.mp hp
    exact ⟨{p},singleton_subset_iff.mpr hd,singleton_nonempty p,
      by simpa [mass] using hp1,by simpa [sdiff_singleton_eq_erase] using hp2⟩

theorem count_once (ha : a ≤ 0.45482) (hζ : ζ ≤ 2*(1-2*a))
    (hr : rough x (1-2*a) m) (hD : D ⊆ m.primeFactors) :
    let V := eligible x a ζ D
    (∑ _p ∈ V, (V.card : ℝ)⁻¹) =
      @ite ℝ (splitU x a ζ D) (Classical.propDecidable _) 1 0 := by
  classical
  dsimp only
  by_cases hs : splitU x a ζ D
  · have hp := card_pos.mpr ((split_iff ha hζ hr hD).mp hs)
    have hne : ((eligible x a ζ D).card:ℝ) ≠ 0 := by positivity
    rw [ite_eq_left hs,sum_const,nsmul_eq_mul,mul_inv_cancel₀ hne]
  · have he := not_nonempty_iff_eq_empty.mp (mt (split_iff ha hζ hr hD).mpr hs)
    rw [ite_eq_right hs,he,sum_empty]

theorem short_start (ha : a ≤ 0.45482) (hr : rough x (1-2*a) m)
    (hD : D ⊆ m.primeFactors) (hp : p ∈ eligible x a ζ D) :
    (D.erase p).card ≤ 5 ∧ D.card ≤ 6 := by
  obtain ⟨hpd,_,hs⟩ := mem_filter.mp hp
  have hc : (D.erase p).card ≤ 5 := by
    by_contra! he
    have h₁ : (6:ℝ) ≤ ((D.erase p).card:ℝ) := by exact_mod_cast he
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1-2*a by linarith)
    linarith [cardinal_low hr ((erase_subset p D).trans hD)]
  exact ⟨hc,by have h := card_erase_add_one hpd; omega⟩

theorem free_axis {z δ : ℝ} (hn : 1 ≤ z) (hζ : ζ ≤ 1-a-I)
    (hp : p ∈ eligible x a ζ D) (hd : mass x (D.erase p)+δ < a) :
    I < z-mass x D-δ := by
  obtain ⟨hpd,hw,_⟩ := mem_filter.mp hp
  have he : wt x p + mass x (D.erase p) = mass x D := add_sum_erase _ _ hpd
  linarith

/-- The fixed-scheme t columns read the multiset of individual prime bins.
The blank mask is exactly the prime value, and all masks past size two vanish. -/
def tColumn (x : ℝ) (res : ℕ) (w : Multiset ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  if B = ∅ then 1 else if B.card ≤ 2 then
    w (B.val.map (fun p => ⌊(res:ℝ)*wt x p⌋₊)) else 0

private def alt (T : Finset ℕ → ℝ) (D : Finset ℕ) : ℝ :=
  ∑ B ∈ D.powerset, (-1:ℝ)^(D.card-B.card) * T B

private theorem mobius (T : Finset ℕ → ℝ) (S : Finset ℕ) :
    ∑ D ∈ S.powerset, alt T D = T S := by
  induction S using Finset.induction_on generalizing T with
  | empty => simp [alt]
  | @insert p S hp ih =>
    rw [sum_powerset_insert hp,← sum_add_distrib]
    have h : ∀ D ∈ S.powerset, alt T D + alt T (insert p D) =
        alt (fun B => T (insert p B)) D := by
      intro D hD
      have hpd : p ∉ D := fun h => hp ((mem_powerset.mp hD) h)
      unfold alt
      rw [sum_powerset_insert hpd,← add_assoc,← sum_add_distrib]
      have hz : (∑ B ∈ D.powerset,
          ((-1:ℝ)^(D.card-B.card)*T B + (-1:ℝ)^((insert p D).card-B.card)*T B)) = 0 := by
        apply sum_eq_zero
        intro B hB
        have hc := card_le_card (mem_powerset.mp hB)
        rw [card_insert_of_notMem hpd,show D.card+1-B.card=D.card-B.card+1 by omega,pow_succ]
        ring
      rw [hz,zero_add]
      apply sum_congr rfl
      intro B hB
      have hpb : p ∉ B := fun h => hpd ((mem_powerset.mp hB) h)
      rw [card_insert_of_notMem hpd,card_insert_of_notMem hpb,Nat.add_sub_add_right]
    rw [sum_congr rfl h]
    exact ih (fun B => T (insert p B))

theorem recover_t (res : ℕ) (w : Multiset ℕ → ℝ) (S : Finset ℕ) :
    ∑ D ∈ S.powerset, ∑ B ∈ D.powerset,
      (-1:ℝ)^(D.card-B.card)*tColumn x res w B = tColumn x res w S :=
  mobius (tColumn x res w) S

#print axioms true_window
#print axioms eleven_labels
#print axioms middle_iff
#print axioms no_middle_cut
#print axioms triple_marks
#print axioms large_marks
#print axioms singleton_outside
#print axioms split_iff
#print axioms count_once
#print axioms short_start
#print axioms free_axis
#print axioms recover_t
end PrimeGap37.GateAuditLabels
