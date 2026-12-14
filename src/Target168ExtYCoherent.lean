import Target168ExtYObjects

/-!
# The coherent class of one global owner assignment

`target168_rough_colouring.md` §1 and `target168_rough_inverse.md` §1.
For the fixed wheel class `r + h_i` and the local classes `h_i - h_{ω(p)}` on the
primes of `Local.Index`, one integer `a` projects on every support `S` at once.
The construction is a genuine Chinese remainder step over the actual moduli
`W·∏_{p∈S} p`; no choice is made per modulus.
-/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace PrimeGap37.ExtY
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Others)
open Local (Index)
open GateAuditCenter (Test label)

variable {x w : ℕ} {i : Owner}

/-- The 37 actual shifts are pairwise distinct. -/
theorem shift_injective : Function.Injective shift := by decide

/-- The local residue prescribed by the global owner assignment. -/
def target (i : Owner) (ω : Colour x w i) (p : Index x w) : ℕ :=
  shift i + p.val - shift (ω p).val

theorem fibreClass_eq (r : ℕ) (ω : Colour x w i) (S : Finset (Index x w)) (m : ℕ) :
    fibreClass r ω S m ↔
      Nat.ModEq w m (r + shift i) ∧ ∀ p ∈ S, Nat.ModEq p.val m (target i ω p) := Iff.rfl

theorem bare_primeFactors (S : Finset (Index x w)) :
    (bare S).primeFactors = S.image Subtype.val := by
  have h : ∀ p ∈ S.image Subtype.val, Nat.Prime p := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact Local.is_prime q
  have h' := Nat.primeFactors_prod h
  rw [prod_image Subtype.val_injective.injOn] at h'
  exact h'

theorem bare_injective (x w : ℕ) : Function.Injective (@bare x w) := by
  intro S T h
  apply Finset.image_injective (Subtype.val_injective : Function.Injective
    (fun p : Index x w => p.val))
  rw [← bare_primeFactors, ← bare_primeFactors, h]

theorem level_injective (x : ℕ) (hw : 0 < w) : Function.Injective (@level x w) := by
  intro S T h
  exact bare_injective x w (Nat.mul_left_cancel hw h)

theorem level_pos (S : Finset (Index x w)) (hw : 0 < w) : 0 < level S :=
  Nat.mul_pos hw (Finset.prod_pos fun p _ => (Local.is_prime p).pos)

/-- A prime outside `S` is coprime to the wheel and to the primes of `S`. -/
theorem level_coprime_prime {S : Finset (Index x w)} {p : Index x w} (hp : p ∉ S) :
    (level S).Coprime p.val := by
  rw [level, Nat.coprime_mul_iff_left]
  refine ⟨((Local.is_prime p).coprime_iff_not_dvd.mpr (Local.not_dvd p)).symm, ?_⟩
  rw [bare]
  refine Nat.Coprime.prod_left fun q hq => ?_
  have hqp : q.val ≠ p.val := fun h => hp (by
    have hq' : q = p := Subtype.ext h
    exact hq' ▸ hq)
  exact (Nat.coprime_primes (Local.is_prime q) (Local.is_prime p)).mpr hqp

/-- The real modulus is the product of the wheel and of the primes of `S`, so a
single congruence modulo `level S` is exactly the family of the local ones. -/
theorem modEq_level_iff (S : Finset (Index x w)) (m a : ℕ) :
    Nat.ModEq (level S) m a ↔ Nat.ModEq w m a ∧ ∀ p ∈ S, Nat.ModEq p.val m a := by
  induction S using Finset.induction_on with
  | empty =>
      simp [level, bare]
  | @insert p T hp ih =>
      have hlevel : level (insert p T) = level T * p.val := by
        simp only [level, bare, Finset.prod_insert hp]
        ring
      rw [hlevel, ← Nat.modEq_and_modEq_iff_modEq_mul (level_coprime_prime hp), ih]
      constructor
      · rintro ⟨⟨hw, hT⟩, hp'⟩
        refine ⟨hw, fun q hq => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hqT
        · exact hp'
        · exact hT q hqT
      · rintro ⟨hw, hI⟩
        exact ⟨⟨hw, fun q hq => hI q (Finset.mem_insert_of_mem hq)⟩,
          hI p (Finset.mem_insert_self p T)⟩

/-- Chinese remainder step on the actual moduli, for any finite set of primes. -/
theorem exists_modEq_family (r : ℕ) (f : Index x w → ℕ) (S : Finset (Index x w)) :
    ∃ a : ℕ, Nat.ModEq w a (r + shift i) ∧ ∀ p ∈ S, Nat.ModEq p.val a (f p) := by
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨r + shift i, Nat.ModEq.refl _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert p T hp ih =>
      obtain ⟨a, ha, hT⟩ := ih
      obtain ⟨k, hkT, hkp⟩ := Nat.chineseRemainder (level_coprime_prime hp) a (f p)
      refine ⟨k, ?_, ?_⟩
      · exact (hkT.of_dvd (Nat.dvd_mul_right w (bare T))).trans ha
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqT
        · exact hkp
        · have hqM : q.val ∣ level T :=
            (Finset.dvd_prod_of_mem _ hqT).trans (Nat.dvd_mul_left (bare T) w)
          exact (hkT.of_dvd hqM).trans (hT q hqT)

/-- One integer projects on every support at once. -/
theorem exists_coherent (r : ℕ) (ω : Colour x w i) :
    ∃ a : ℕ, Nat.ModEq w a (r + shift i) ∧ ∀ p : Index x w, Nat.ModEq p.val a (target i ω p) := by
  obtain ⟨a, ha, hp⟩ := exists_modEq_family r (target i ω) univ
  exact ⟨a, ha, fun p => hp p (Finset.mem_univ p)⟩

theorem projects_of_coherent {r a : ℕ} {ω : Colour x w i}
    (hw : Nat.ModEq w a (r + shift i))
    (hp : ∀ p : Index x w, Nat.ModEq p.val a (target i ω p)) : Projects r ω a := by
  intro S m
  rw [modEq_level_iff, fibreClass_eq]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1.trans hw, fun p hpS => (h2 p hpS).trans (hp p)⟩,
    fun ⟨h1, h2⟩ => ⟨h1.trans hw.symm, fun p hpS => (h2 p hpS).trans (hp p).symm⟩⟩

/-- The coherent class of the handoff exists for every assignment, with no
condition on `x` and no choice made per modulus. -/
theorem exists_projects (r : ℕ) (ω : Colour x w i) : ∃ a : ℕ, Projects r ω a := by
  obtain ⟨a, ha, hp⟩ := exists_coherent r ω
  exact ⟨a, projects_of_coherent ha hp⟩

/-- The local residue is never zero: the two shifts differ and are below the
prime. -/
theorem target_not_dvd (i : Owner) (ω : Colour x w i) (p : Index x w)
    (hp : 168 < p.val) : ¬ p.val ∣ target i ω p := by
  intro hd
  have hs : shift i ≤ 168 := Local.shift_bound i
  have ht : shift (ω p).val ≤ 168 := Local.shift_bound (ω p).val
  have hne : shift i ≠ shift (ω p).val := fun h =>
    (ω p).property (shift_injective h).symm
  have hvt : target i ω p + shift (ω p).val = shift i + p.val := by
    unfold target
    omega
  have h0 : Nat.ModEq p.val (target i ω p) 0 := Nat.modEq_zero_iff_dvd.mpr hd
  have h1 : Nat.ModEq p.val (shift i + p.val) (shift (ω p).val) := by
    rw [← hvt]
    simpa using h0.add_right (shift (ω p).val)
  have h2 : Nat.ModEq p.val (shift i + p.val) (shift i) := Nat.add_modEq_right
  have h3 : Nat.ModEq p.val (shift i) (shift (ω p).val) := h2.symm.trans h1
  exact hne (h3.eq_of_lt_of_lt (by omega) (by omega))

/-- The coherent class is a unit class for every real modulus of the family. -/
theorem projects_coprime {r a : ℕ} {ω : Colour x w i} (ha : Projects r ω a)
    (hw : (r + shift i).Coprime w) (hp : ∀ p : Index x w, 168 < p.val)
    (S : Finset (Index x w)) : Nat.Coprime a (level S) := by
  obtain ⟨h0, hS⟩ := (ha S a).mp (Nat.ModEq.refl a)
  rw [level, Nat.coprime_mul_iff_right]
  refine ⟨?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one, h0.gcd_eq]
    exact Nat.coprime_iff_gcd_eq_one.mp hw
  · rw [bare]
    refine Nat.Coprime.prod_right fun p hpS => ?_
    rw [Nat.coprime_comm, (Local.is_prime p).coprime_iff_not_dvd]
    intro hd
    have hd' : p.val ∣ target i ω p := ((hS p hpS).dvd_iff (dvd_refl p.val)).mp hd
    exact target_not_dvd i ω p (hp p) hd'

theorem delta_eq_progression {r a : ℕ} {ω : Colour x w i} (hp : Projects r ω a)
    (T : Test) (S : Finset (Index x w)) :
    delta T r ω S = progression T i x (level S) a := by
  rw [delta, progression, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← hp S m]
  split_ifs <;> ring

theorem delta_eq_window (hx : 1 < x) (T : Test) (r : ℕ)
    (ω : Colour x w i) (S : Finset (Index x w)) :
    delta T r ω S =
      (∑ m ∈ GateAuditCenter.window i x,
        if fibreClass r ω S m then label T x m else 0) -
      (∑ m ∈ GateAuditCenter.window i x,
        if m.Coprime (level S) then label T x m else 0) /
        ((level S).totient : ℝ) := by
  have hs : GateAuditCenter.window i x ⊆ interval i x := filter_subset _ _
  have hzero : ∀ m ∈ interval i x, m ∉ GateAuditCenter.window i x → label T x m = 0 := by
    intro m hm hnot
    have hxm := (mem_Icc.mp hm).1
    exact (GateAuditCenter.off_rough T w hx
      (le_trans (Nat.le_add_right x (shift i)) hxm)
      (fun h => hnot (mem_filter.mpr ⟨hm, h⟩))).2
  rw [delta]
  congr 1
  · symm
    apply Finset.sum_subset hs
    intro m hm hnot
    rw [hzero m hm hnot, ite_self]
  · congr 1
    symm
    apply Finset.sum_subset hs
    intro m hm hnot
    rw [hzero m hm hnot, ite_self]

/-- The support sum of the handoff equals the sum over the image in the actual
moduli: passing from the supports to the moduli costs no multiplicity. -/
theorem weighted_eq_image {r a : ℕ} {ω : Colour x w i} (hw : 0 < w)
    (hp : Projects r ω a) (T : Test) (j k : ℕ) :
    weighted T j k r ω =
      ∑ Q ∈ (live i j k x w).image level,
        (Q.divisors.card : ℝ)^7 * |progression T i x Q a| := by
  rw [weighted, Finset.sum_image (level_injective x hw).injOn]
  exact sum_congr rfl fun S _ => by rw [delta_eq_progression hp]

end PrimeGap37.ExtY
end
