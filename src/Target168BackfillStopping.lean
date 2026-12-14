import Target168FrozenStopping

/-!
# Frozen backfill: the signed first-crossing factorization

This is the finite identity used in `research/dhl37/target168_last_solution.md`
§3.  The two lists of prime factors are read in the order `i`, then `j`, and
in increasing order within each colour.  A split records the prefix, its last
prime, and the unread suffix.  The main theorem gives existence and uniqueness
of the first crossing and preserves the original Möbius coefficient.
-/
noncomputable section
open Finset

namespace PrimeGap37.SwitchStopping.Backfill

/-- The increasing list of the prime factors selected in one colour. -/
def orderedFactors (S : Finset ℕ) : List ℕ := S.sort (· ≤ ·)

/-- The reading order in the backfill: all of colour `i`, then all of colour `j`. -/
def twoColourFactors (Sᵢ Sⱼ : Finset ℕ) : List ℕ :=
  orderedFactors Sᵢ ++ orderedFactors Sⱼ

lemma mem_orderedFactors {S : Finset ℕ} {q : ℕ} :
    q ∈ orderedFactors S ↔ q ∈ S := by
  change q ∈ S.sort (· ≤ ·) ↔ q ∈ S
  exact Finset.mem_sort (· ≤ ·)

lemma nodup_orderedFactors (S : Finset ℕ) : (orderedFactors S).Nodup := by
  exact Finset.sort_nodup S (· ≤ ·)

lemma prod_orderedFactors (S : Finset ℕ) :
    (orderedFactors S).prod = ∏ q ∈ S, q := by
  have h := List.prod_toFinset (fun q : ℕ => q) (nodup_orderedFactors S)
  have hsort : (orderedFactors S).toFinset = S := by
    change (S.sort (· ≤ ·)).toFinset = S
    exact Finset.sort_toFinset S (· ≤ ·)
  rw [hsort] at h
  simpa using h.symm

lemma prod_twoColourFactors (Sᵢ Sⱼ : Finset ℕ) :
    (twoColourFactors Sᵢ Sⱼ).prod = (∏ q ∈ Sᵢ, q) * ∏ q ∈ Sⱼ, q := by
  simp [twoColourFactors, prod_orderedFactors]

lemma nodup_twoColourFactors {Sᵢ Sⱼ : Finset ℕ} (hdisj : Disjoint Sᵢ Sⱼ) :
    (twoColourFactors Sᵢ Sⱼ).Nodup := by
  rw [twoColourFactors, List.nodup_append]
  refine ⟨nodup_orderedFactors Sᵢ, nodup_orderedFactors Sⱼ, ?_⟩
  intro a ha b hb hab
  subst b
  exact Finset.disjoint_left.mp hdisj (mem_orderedFactors.mp ha)
    (mem_orderedFactors.mp hb)

/-- Möbius of a product of distinct primes, in list form. -/
lemma moebius_list_prod {l : List ℕ} (hl : l.Nodup)
    (hp : ∀ q ∈ l, q.Prime) :
    ArithmeticFunction.moebius l.prod = (-1 : ℤ) ^ l.length := by
  have hprod : l.toFinset.prod (fun q => q) = l.prod := by
    simpa using List.prod_toFinset (fun q : ℕ => q) hl
  calc
    ArithmeticFunction.moebius l.prod =
        ArithmeticFunction.moebius (∏ q ∈ l.toFinset, q) := by rw [hprod]
    _ = (-1 : ℤ) ^ l.toFinset.card := by
      apply PrimeGap37.SwitchStopping.moebius_prod_primes
      intro q hq
      exact hp q (List.mem_toFinset.mp hq)
    _ = (-1 : ℤ) ^ l.length := by rw [List.toFinset_card_of_nodup hl]

/-- A prefix, the prime at which reading stops, and the unread suffix. -/
@[ext] structure FactorSplit where
  pre : List ℕ
  last : ℕ
  post : List ℕ

/-- No member of the prefix was already a crossing. -/
def NoEarlierCrossing (B : ℝ) (c : ℕ) (e : List ℕ) : Prop :=
  ∀ a r b, e = a ++ r :: b → ((c * a.prod * r : ℕ) : ℝ) < B

/-- Exact specification of a first crossing.  In particular, the full prefix is
still below `B`; appending `last` reaches `B`; and every earlier candidate is
strictly below `B`. -/
def IsFirstCrossing (B : ℝ) (c : ℕ) (l : List ℕ) (s : FactorSplit) : Prop :=
  l = s.pre ++ s.last :: s.post ∧
    ((c * s.pre.prod : ℕ) : ℝ) < B ∧
    B ≤ ((c * s.pre.prod * s.last : ℕ) : ℝ) ∧
    NoEarlierCrossing B c s.pre

/-- Deterministic first-crossing search with accumulated product `c`. -/
def splitAux (B : ℝ) (c : ℕ) : List ℕ → Option FactorSplit
  | [] => none
  | a :: l =>
      if B ≤ ((c * a : ℕ) : ℝ) then
        some ⟨[], a, l⟩
      else
        match splitAux B (c * a) l with
        | none => none
        | some s => some ⟨a :: s.pre, s.last, s.post⟩

/-- The deterministic search produces a split satisfying the exact
first-crossing specification. -/
lemma splitAux_spec {B : ℝ} {c : ℕ} {l : List ℕ} {s : FactorSplit}
    (hlt : (c : ℝ) < B) (h : splitAux B c l = some s) :
    IsFirstCrossing B c l s := by
  induction l generalizing c s with
  | nil => simp [splitAux] at h
  | cons a l ih =>
      by_cases hcross : B ≤ (c : ℝ) * (a : ℝ)
      · simp [splitAux, hcross] at h
        subst s
        refine ⟨by simp, by simpa using hlt, by simpa using hcross, ?_⟩
        intro b r d hb
        simp at hb
      · simp [splitAux, hcross] at h
        cases hrec : splitAux B (c * a) l with
        | none => rw [hrec] at h; contradiction
        | some t =>
            rw [hrec] at h
            simp only [Option.some.injEq] at h
            subst s
            have hlt' : ((c * a : ℕ) : ℝ) < B := by
              rw [Nat.cast_mul]
              exact lt_of_not_ge hcross
            have ht := ih hlt' hrec
            rcases ht with ⟨hdecomp, hbelow, hlast, hearly⟩
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [List.cons_append, List.cons.injEq]
              exact ⟨True.intro, hdecomp⟩
            · simpa [List.prod_cons, Nat.mul_assoc] using hbelow
            · simpa [List.prod_cons, Nat.mul_assoc] using hlast
            · intro b r d hb
              cases b with
              | nil =>
                  simp only [List.nil_append, List.cons.injEq] at hb
                  rcases hb with ⟨hab, _⟩
                  subst r
                  simpa using hlt'
              | cons u b =>
                  simp only [List.cons_append, List.cons.injEq] at hb
                  rcases hb with ⟨hau, hb⟩
                  subst u
                  have h' := hearly b r d hb
                  simpa [List.prod_cons, Nat.mul_assoc] using h'

/-- Conversely, every split satisfying the specification is the output of the
same deterministic search. -/
lemma splitAux_eq_some_of_spec {B : ℝ} {c : ℕ} {l : List ℕ} {s : FactorSplit}
    (hlt : (c : ℝ) < B) (hs : IsFirstCrossing B c l s) :
    splitAux B c l = some s := by
  induction l generalizing c s with
  | nil =>
      rcases hs with ⟨hdecomp, _⟩
      simp at hdecomp
  | cons a l ih =>
      rcases s with ⟨e, r, f⟩
      rcases hs with ⟨hdecomp, hbelow, hlast, hearly⟩
      dsimp at hbelow hlast hearly
      by_cases hcross : B ≤ (c : ℝ) * (a : ℝ)
      · cases e with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hdecomp
            rcases hdecomp with ⟨har, hlf⟩
            subst r
            subst f
            simp [splitAux, hcross]
        | cons u e =>
            have h' := hearly [] u e rfl
            simp only [List.cons_append, List.cons.injEq] at hdecomp
            have hau : a = u := hdecomp.1
            subst u
            simp only [List.prod_nil, Nat.mul_one, Nat.cast_mul] at h'
            exact absurd h' (not_lt_of_ge hcross)
      · have hlt' : ((c * a : ℕ) : ℝ) < B := by
              rw [Nat.cast_mul]
              exact lt_of_not_ge hcross
        cases e with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hdecomp
            have har : a = r := hdecomp.1
            subst r
            simp only [List.prod_nil, Nat.mul_one, Nat.cast_mul] at hlast
            exact absurd hlast hcross
        | cons u e =>
            simp only [List.cons_append, List.cons.injEq] at hdecomp
            rcases hdecomp with ⟨hau, hdecomp⟩
            subst u
            have ht : IsFirstCrossing B (c * a) l ⟨e, r, f⟩ := by
              refine ⟨hdecomp, ?_, ?_, ?_⟩
              · simpa [List.prod_cons, Nat.mul_assoc] using hbelow
              · simpa [List.prod_cons, Nat.mul_assoc] using hlast
              · intro b q d hb
                dsimp at hb
                have h' := hearly (a :: b) q d (by simp [hb])
                simpa [List.prod_cons, Nat.mul_assoc] using h'
            have hrec := ih hlt' ht
            simp [splitAux, hcross, hrec]

lemma firstCrossing_unique {B : ℝ} {c : ℕ} {l : List ℕ} {s t : FactorSplit}
    (hlt : (c : ℝ) < B) (hs : IsFirstCrossing B c l s)
    (ht : IsFirstCrossing B c l t) : s = t := by
  have h₁ := splitAux_eq_some_of_spec hlt hs
  have h₂ := splitAux_eq_some_of_spec hlt ht
  exact Option.some.inj (h₁.symm.trans h₂)

/-- If the complete product reaches `B`, the deterministic search finds a
prefix/last/suffix split. -/
lemma splitAux_exists {B : ℝ} {c : ℕ} {l : List ℕ}
    (hp : ∀ q ∈ l, 0 < q) (hc : 0 < c) (hlt : (c : ℝ) < B)
    (hfinal : B ≤ ((c * l.prod : ℕ) : ℝ)) :
    ∃ s, splitAux B c l = some s := by
  induction l generalizing c with
  | nil =>
      simp only [List.prod_nil, Nat.mul_one] at hfinal
      exact absurd hlt (not_lt_of_ge hfinal)
  | cons a l ih =>
      have ha : 0 < a := hp a (by simp)
      by_cases hcross : B ≤ (c : ℝ) * (a : ℝ)
      · exact ⟨⟨[], a, l⟩, by simp [splitAux, hcross]⟩
      · have hlt' : ((c * a : ℕ) : ℝ) < B := by
              rw [Nat.cast_mul]
              exact lt_of_not_ge hcross
        have hca : 0 < c * a := Nat.mul_pos hc ha
        have hfinal' : B ≤ (((c * a) * l.prod : ℕ) : ℝ) := by
          simpa [List.prod_cons, Nat.mul_assoc] using hfinal
        obtain ⟨s, hs⟩ := ih (fun q hq => hp q (by simp [hq])) hca hlt' hfinal'
        exact ⟨⟨a :: s.pre, s.last, s.post⟩, by simp [splitAux, hcross, hs]⟩

/-- Unique first-crossing split for a finite list of positive factors. -/
theorem existsUnique_firstCrossing {B : ℝ} {l : List ℕ}
    (hp : ∀ q ∈ l, 0 < q) (hB : (1 : ℝ) < B)
    (hfinal : B ≤ (l.prod : ℝ)) :
    ∃! s, IsFirstCrossing B 1 l s := by
  have hlt : ((1 : ℕ) : ℝ) < B := by simpa using hB
  have hfinal' : B ≤ (((1 : ℕ) * l.prod : ℕ) : ℝ) := by simpa using hfinal
  obtain ⟨s, hs⟩ := splitAux_exists hp Nat.zero_lt_one hlt hfinal'
  have hspec := splitAux_spec hlt hs
  exact ⟨s, hspec, fun _ ht => firstCrossing_unique hlt ht hspec⟩

/-- The three pieces have the original product. -/
lemma prod_split {l : List ℕ} {s : FactorSplit}
    (hdecomp : l = s.pre ++ s.last :: s.post) :
    l.prod = s.pre.prod * s.last * s.post.prod := by
  rw [hdecomp]
  simp [List.prod_append, Nat.mul_assoc]

/-- The Möbius coefficient factors exactly over the prefix, last prime, and
suffix.  No sign is lost at the cut. -/
lemma moebius_split {l : List ℕ} {s : FactorSplit}
    (hl : l.Nodup) (hp : ∀ q ∈ l, q.Prime)
    (hdecomp : l = s.pre ++ s.last :: s.post) :
    ArithmeticFunction.moebius l.prod =
      ArithmeticFunction.moebius s.pre.prod *
        ArithmeticFunction.moebius s.last *
        ArithmeticFunction.moebius s.post.prod := by
  have hnodup : (s.pre ++ s.last :: s.post).Nodup := hdecomp ▸ hl
  have hprimes : ∀ q ∈ s.pre ++ s.last :: s.post, q.Prime := hdecomp ▸ hp
  have htail : (s.last :: s.post).Nodup := (List.nodup_append.mp hnodup).2.1
  have he : s.pre.Nodup := (List.nodup_append.mp hnodup).1
  have hf : s.post.Nodup := (List.nodup_cons.mp htail).2
  have hpe : ∀ q ∈ s.pre, q.Prime := by
    intro q hq
    exact hprimes q (List.mem_append_left _ hq)
  have hpr : s.last.Prime := hprimes s.last (by simp)
  have hpf : ∀ q ∈ s.post, q.Prime := by
    intro q hq
    exact hprimes q (by simp [hq])
  rw [moebius_list_prod hl hp, moebius_list_prod he hpe,
    moebius_list_prod hf hpf, ArithmeticFunction.moebius_apply_prime hpr]
  have hlen := congrArg List.length hdecomp
  simp only [List.length_append, List.length_cons] at hlen
  rw [hlen]
  simp only [pow_add, pow_succ]
  ring

/-- The sign carried by a list of independently signed prime entries.  This
also makes sense when the same prime occurs in two different colours. -/
def signedCoefficient (l : List ℕ) : ℤ := (-1 : ℤ) ^ l.length

lemma signedCoefficient_split {l : List ℕ} {s : FactorSplit}
    (hdecomp : l = s.pre ++ s.last :: s.post) :
    signedCoefficient l = signedCoefficient s.pre *
      signedCoefficient [s.last] * signedCoefficient s.post := by
  rw [hdecomp]
  simp [signedCoefficient, List.length_append, List.length_cons, pow_add, pow_succ]

lemma moebius_orderedFactors {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    ArithmeticFunction.moebius (∏ q ∈ S, q) = signedCoefficient (orderedFactors S) := by
  rw [← prod_orderedFactors]
  apply moebius_list_prod (nodup_orderedFactors S)
  intro q hq
  exact hS q (mem_orderedFactors.mp hq)

lemma twoColour_coefficient {Sᵢ Sⱼ : Finset ℕ}
    (hᵢ : ∀ q ∈ Sᵢ, q.Prime) (hⱼ : ∀ q ∈ Sⱼ, q.Prime) :
    ArithmeticFunction.moebius (∏ q ∈ Sᵢ, q) *
        ArithmeticFunction.moebius (∏ q ∈ Sⱼ, q) =
      signedCoefficient (twoColourFactors Sᵢ Sⱼ) := by
  rw [moebius_orderedFactors hᵢ, moebius_orderedFactors hⱼ]
  simp [signedCoefficient, twoColourFactors, List.length_append, pow_add]

/-- A two-colour signed term has a unique first-crossing split. -/
theorem twoColour_backfill_existsUnique {B : ℝ} {Sᵢ Sⱼ : Finset ℕ}
    (hᵢ : ∀ q ∈ Sᵢ, q.Prime) (hⱼ : ∀ q ∈ Sⱼ, q.Prime)
    (hB : (1 : ℝ) < B)
    (hfinal : B ≤ (((∏ q ∈ Sᵢ, q) * ∏ q ∈ Sⱼ, q : ℕ) : ℝ)) :
    ∃! s, IsFirstCrossing B 1 (twoColourFactors Sᵢ Sⱼ) s := by
  apply existsUnique_firstCrossing
  · intro q hq
    rw [twoColourFactors, List.mem_append] at hq
    rcases hq with hq | hq
    · exact (hᵢ q (mem_orderedFactors.mp hq)).pos
    · exact (hⱼ q (mem_orderedFactors.mp hq)).pos
  · exact hB
  · simpa [prod_twoColourFactors] using hfinal

/-- On the two-colour split, the integer assigned to the free-axis group is
`pre.prod * last`, the short group retains `post.prod`, and their product is
exactly `dᵢ*dⱼ`. -/
theorem twoColour_backfill_product {B : ℝ} {Sᵢ Sⱼ : Finset ℕ} {s : FactorSplit}
    (hs : IsFirstCrossing B 1 (twoColourFactors Sᵢ Sⱼ) s) :
    (∏ q ∈ Sᵢ, q) * (∏ q ∈ Sⱼ, q) =
      (s.pre.prod * s.last) * s.post.prod := by
  rw [← prod_twoColourFactors]
  exact prod_split hs.1

/-- The original coefficient `μ(dᵢ)μ(dⱼ)` is the product of the signed
coefficients of the prefix, the last prime, and the suffix.  This does not
assume coprimality between the two colours. -/
theorem twoColour_backfill_sign {B : ℝ} {Sᵢ Sⱼ : Finset ℕ} {s : FactorSplit}
    (hᵢ : ∀ q ∈ Sᵢ, q.Prime) (hⱼ : ∀ q ∈ Sⱼ, q.Prime)
    (hs : IsFirstCrossing B 1 (twoColourFactors Sᵢ Sⱼ) s) :
    ArithmeticFunction.moebius (∏ q ∈ Sᵢ, q) *
        ArithmeticFunction.moebius (∏ q ∈ Sⱼ, q) =
      signedCoefficient s.pre * signedCoefficient [s.last] *
        signedCoefficient s.post := by
  rw [twoColour_coefficient hᵢ hⱼ]
  exact signedCoefficient_split hs.1

/-- If the whole list consists of distinct primes, its signed coefficient is
also the product of the three Möbius coefficients. -/
theorem twoColour_backfill_sign_moebius {B : ℝ} {Sᵢ Sⱼ : Finset ℕ} {s : FactorSplit}
    (hᵢ : ∀ q ∈ Sᵢ, q.Prime) (hⱼ : ∀ q ∈ Sⱼ, q.Prime)
    (hdisj : Disjoint Sᵢ Sⱼ)
    (hs : IsFirstCrossing B 1 (twoColourFactors Sᵢ Sⱼ) s) :
    ArithmeticFunction.moebius (∏ q ∈ Sᵢ, q) *
        ArithmeticFunction.moebius (∏ q ∈ Sⱼ, q) =
      ArithmeticFunction.moebius s.pre.prod *
        ArithmeticFunction.moebius s.last *
        ArithmeticFunction.moebius s.post.prod := by
  have hp : ∀ q ∈ twoColourFactors Sᵢ Sⱼ, q.Prime := by
    intro q hq
    rw [twoColourFactors, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hᵢ q (mem_orderedFactors.mp hq)
    · exact hⱼ q (mem_orderedFactors.mp hq)
  have hsplit := moebius_split (nodup_twoColourFactors hdisj) hp hs.1
  rw [prod_twoColourFactors,
    ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius] at hsplit
  · exact hsplit
  · exact Nat.coprime_prod_left_iff.mpr (fun q hq =>
      Nat.coprime_prod_right_iff.mpr (fun r hr => by
        have hqr : q ≠ r := fun h => Finset.disjoint_left.mp hdisj hq (h ▸ hr)
        exact (Nat.Prime.coprime_iff_not_dvd (hᵢ q hq)).mpr (fun hdvd => by
          rcases (Nat.dvd_prime (hⱼ r hr)).mp hdvd with hq1 | hqr'
          · exact (hᵢ q hq).ne_one hq1
          · exact hqr hqr')))

/-- Combined form of the backfill identity: existence and uniqueness of the
first crossing, reconstruction of `dᵢ*dⱼ`, and exact preservation of its signed
coefficient. -/
theorem twoColour_signed_backfill {B : ℝ} {Sᵢ Sⱼ : Finset ℕ}
    (hᵢ : ∀ q ∈ Sᵢ, q.Prime) (hⱼ : ∀ q ∈ Sⱼ, q.Prime)
    (hB : (1 : ℝ) < B)
    (hfinal : B ≤ (((∏ q ∈ Sᵢ, q) * ∏ q ∈ Sⱼ, q : ℕ) : ℝ)) :
    ∃! s, IsFirstCrossing B 1 (twoColourFactors Sᵢ Sⱼ) s ∧
      (∏ q ∈ Sᵢ, q) * (∏ q ∈ Sⱼ, q) =
        (s.pre.prod * s.last) * s.post.prod ∧
      ArithmeticFunction.moebius (∏ q ∈ Sᵢ, q) *
          ArithmeticFunction.moebius (∏ q ∈ Sⱼ, q) =
        signedCoefficient s.pre * signedCoefficient [s.last] *
          signedCoefficient s.post := by
  obtain ⟨s, hs, hunique⟩ := twoColour_backfill_existsUnique hᵢ hⱼ hB hfinal
  refine ⟨s, ⟨hs, twoColour_backfill_product hs,
    twoColour_backfill_sign hᵢ hⱼ hs⟩, ?_⟩
  intro t ht
  exact hunique t ht.1

/-- The one-colour form is literally `d = e*r*f` and
`μ(d) = μ(e)*μ(r)*μ(f)`, with a unique first-crossing choice of `e,r,f`. -/
theorem oneColour_signed_backfill {B : ℝ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hB : (1 : ℝ) < B)
    (hfinal : B ≤ ((∏ q ∈ S, q : ℕ) : ℝ)) :
    ∃! s, IsFirstCrossing B 1 (orderedFactors S) s ∧
      (∏ q ∈ S, q) = (s.pre.prod * s.last) * s.post.prod ∧
      ArithmeticFunction.moebius (∏ q ∈ S, q) =
        ArithmeticFunction.moebius s.pre.prod *
          ArithmeticFunction.moebius s.last *
          ArithmeticFunction.moebius s.post.prod := by
  have hp : ∀ q ∈ orderedFactors S, q.Prime :=
    fun q hq => hS q (mem_orderedFactors.mp hq)
  obtain ⟨s, hs, hunique⟩ := existsUnique_firstCrossing
    (l := orderedFactors S) (fun q hq => (hp q hq).pos) hB (by
      simpa [prod_orderedFactors] using hfinal)
  have hprod : (∏ q ∈ S, q) = (s.pre.prod * s.last) * s.post.prod := by
    rw [← prod_orderedFactors]
    exact prod_split hs.1
  have hsign : ArithmeticFunction.moebius (∏ q ∈ S, q) =
      ArithmeticFunction.moebius s.pre.prod * ArithmeticFunction.moebius s.last *
        ArithmeticFunction.moebius s.post.prod := by
    rw [← prod_orderedFactors]
    exact moebius_split (nodup_orderedFactors S) hp hs.1
  refine ⟨s, ⟨hs, hprod, hsign⟩, ?_⟩
  intro t ht
  exact hunique t ht.1

/-- The case in which the crossing occurs inside colour `i`.  The whole of
colour `j` is still unread in the suffix. -/
def FirstColourBackfill (Sᵢ Sⱼ : Finset ℕ) (s : FactorSplit) : Prop :=
  ∃ f, orderedFactors Sᵢ = s.pre ++ s.last :: f ∧
    s.post = f ++ orderedFactors Sⱼ ∧
    (∏ q ∈ Sᵢ, q) * (∏ q ∈ Sⱼ, q) =
      (s.pre.prod * s.last) * (f.prod * ∏ q ∈ Sⱼ, q) ∧
    ArithmeticFunction.moebius (∏ q ∈ Sᵢ, q) *
        ArithmeticFunction.moebius (∏ q ∈ Sⱼ, q) =
      (ArithmeticFunction.moebius s.pre.prod * ArithmeticFunction.moebius s.last *
        ArithmeticFunction.moebius f.prod) *
        ArithmeticFunction.moebius (∏ q ∈ Sⱼ, q)

/-- The case in which reading has entered colour `j`.  The prefix contains all
of colour `i`, followed by the prefix `e` selected in colour `j`. -/
def SecondColourBackfill (Sᵢ Sⱼ : Finset ℕ) (s : FactorSplit) : Prop :=
  ∃ e f, orderedFactors Sⱼ = e ++ s.last :: f ∧
    s.pre = orderedFactors Sᵢ ++ e ∧ s.post = f ∧
    (∏ q ∈ Sᵢ, q) * (∏ q ∈ Sⱼ, q) =
      ((∏ q ∈ Sᵢ, q) * e.prod * s.last) * f.prod ∧
    ArithmeticFunction.moebius (∏ q ∈ Sᵢ, q) *
        ArithmeticFunction.moebius (∏ q ∈ Sⱼ, q) =
      ArithmeticFunction.moebius (∏ q ∈ Sᵢ, q) *
        (ArithmeticFunction.moebius e.prod * ArithmeticFunction.moebius s.last *
          ArithmeticFunction.moebius f.prod)

lemma firstColour_split_of_prefix_lt {B : ℝ} {Sᵢ Sⱼ : Finset ℕ} {s : FactorSplit}
    (hs : IsFirstCrossing B 1 (twoColourFactors Sᵢ Sⱼ) s)
    (hlen : s.pre.length < (orderedFactors Sᵢ).length) :
    ∃ f, orderedFactors Sᵢ = s.pre ++ s.last :: f ∧
      s.post = f ++ orderedFactors Sⱼ := by
  have hdecomp := hs.1
  unfold twoColourFactors at hdecomp
  rcases List.append_eq_append_iff.mp hdecomp with h | h
  · obtain ⟨a, hpre, hj⟩ := h
    have hlen' := congrArg List.length hpre
    simp only [List.length_append] at hlen'
    omega
  · obtain ⟨b, hi, htail⟩ := h
    cases b with
    | nil =>
        simp only [List.append_nil] at hi
        rw [hi] at hlen
        exact absurd hlen (lt_irrefl _)
    | cons u f =>
        simp only [List.cons_append, List.cons.injEq] at htail
        rcases htail with ⟨hlast, hpost⟩
        subst u
        refine ⟨f, ?_, hpost⟩
        simpa only [List.cons_append] using hi

lemma secondColour_split_of_length_le {B : ℝ} {Sᵢ Sⱼ : Finset ℕ} {s : FactorSplit}
    (hs : IsFirstCrossing B 1 (twoColourFactors Sᵢ Sⱼ) s)
    (hlen : (orderedFactors Sᵢ).length ≤ s.pre.length) :
    ∃ e f, orderedFactors Sⱼ = e ++ s.last :: f ∧
      s.pre = orderedFactors Sᵢ ++ e ∧ s.post = f := by
  have hdecomp := hs.1
  unfold twoColourFactors at hdecomp
  rcases List.append_eq_append_iff.mp hdecomp with h | h
  · obtain ⟨e, hpre, hj⟩ := h
    exact ⟨e, s.post, hj, hpre, rfl⟩
  · obtain ⟨b, hi, htail⟩ := h
    have hlen' := congrArg List.length hi
    simp only [List.length_append] at hlen'
    have hb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst b
    simp only [List.append_nil] at hi
    simp only [List.nil_append] at htail
    exact ⟨[], s.post, by simpa using htail.symm, by simpa using hi.symm, rfl⟩

/-- Exact integer and Möbius identities when stopping inside colour `i`. -/
theorem firstColour_backfill_identity {B : ℝ} {Sᵢ Sⱼ : Finset ℕ} {s : FactorSplit}
    (hᵢ : ∀ q ∈ Sᵢ, q.Prime)
    (hs : IsFirstCrossing B 1 (twoColourFactors Sᵢ Sⱼ) s)
    (hlen : s.pre.length < (orderedFactors Sᵢ).length) :
    FirstColourBackfill Sᵢ Sⱼ s := by
  obtain ⟨f, hi, hpost⟩ := firstColour_split_of_prefix_lt hs hlen
  refine ⟨f, hi, hpost, ?_, ?_⟩
  · have hp : (∏ q ∈ Sᵢ, q) = s.pre.prod * s.last * f.prod := by
      rw [← prod_orderedFactors]
      exact prod_split (s := ⟨s.pre, s.last, f⟩) hi
    rw [hp]
    ring
  · have hp : ∀ q ∈ orderedFactors Sᵢ, q.Prime :=
      fun q hq => hᵢ q (mem_orderedFactors.mp hq)
    have hsign : ArithmeticFunction.moebius (∏ q ∈ Sᵢ, q) =
        ArithmeticFunction.moebius s.pre.prod * ArithmeticFunction.moebius s.last *
          ArithmeticFunction.moebius f.prod := by
      rw [← prod_orderedFactors]
      exact moebius_split (s := ⟨s.pre, s.last, f⟩) (nodup_orderedFactors Sᵢ) hp hi
    rw [hsign]

/-- Exact integer and Möbius identities after reading all of colour `i` and
stopping inside colour `j`. -/
theorem secondColour_backfill_identity {B : ℝ} {Sᵢ Sⱼ : Finset ℕ} {s : FactorSplit}
    (hⱼ : ∀ q ∈ Sⱼ, q.Prime)
    (hs : IsFirstCrossing B 1 (twoColourFactors Sᵢ Sⱼ) s)
    (hlen : (orderedFactors Sᵢ).length ≤ s.pre.length) :
    SecondColourBackfill Sᵢ Sⱼ s := by
  obtain ⟨e, f, hj, hpre, hpost⟩ := secondColour_split_of_length_le hs hlen
  refine ⟨e, f, hj, hpre, hpost, ?_, ?_⟩
  · have hp : (∏ q ∈ Sⱼ, q) = e.prod * s.last * f.prod := by
      rw [← prod_orderedFactors]
      exact prod_split (s := ⟨e, s.last, f⟩) hj
    rw [hp]
    ring
  · have hp : ∀ q ∈ orderedFactors Sⱼ, q.Prime :=
      fun q hq => hⱼ q (mem_orderedFactors.mp hq)
    have hsign : ArithmeticFunction.moebius (∏ q ∈ Sⱼ, q) =
        ArithmeticFunction.moebius e.prod * ArithmeticFunction.moebius s.last *
          ArithmeticFunction.moebius f.prod := by
      rw [← prod_orderedFactors]
      exact moebius_split (s := ⟨e, s.last, f⟩) (nodup_orderedFactors Sⱼ) hp hj
    rw [hsign]

/-- Every two-colour first-crossing term has exactly one of the two reading
positions, with the corresponding product and signed identities. -/
theorem twoColour_backfill_partition {B : ℝ} {Sᵢ Sⱼ : Finset ℕ} {s : FactorSplit}
    (hᵢ : ∀ q ∈ Sᵢ, q.Prime) (hⱼ : ∀ q ∈ Sⱼ, q.Prime)
    (hs : IsFirstCrossing B 1 (twoColourFactors Sᵢ Sⱼ) s) :
    FirstColourBackfill Sᵢ Sⱼ s ∨ SecondColourBackfill Sᵢ Sⱼ s := by
  rcases lt_or_ge s.pre.length (orderedFactors Sᵢ).length with hlen | hlen
  · exact Or.inl (firstColour_backfill_identity hᵢ hs hlen)
  · exact Or.inr (secondColour_backfill_identity hⱼ hs hlen)

#print axioms existsUnique_firstCrossing
#print axioms signedCoefficient_split
#print axioms moebius_split
#print axioms twoColour_backfill_existsUnique
#print axioms twoColour_backfill_product
#print axioms twoColour_backfill_sign
#print axioms twoColour_backfill_sign_moebius
#print axioms twoColour_signed_backfill
#print axioms oneColour_signed_backfill
#print axioms firstColour_backfill_identity
#print axioms secondColour_backfill_identity
#print axioms twoColour_backfill_partition

end PrimeGap37.SwitchStopping.Backfill
