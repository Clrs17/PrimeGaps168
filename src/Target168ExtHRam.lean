import Target168RoughCRT

/-! `research/dhl37/target168_rough_initial.md` §§1–2 (first half).

Package H, part 1.  The unit average on the nonzero triples after the initial
three-smooth Poisson step: the exact finite identity for the unit sum `ram`,
its absolute value, the divisor bound `|ram(h)| ≤ gcd(q,|h|)`, and the
frequency-box sum `∑_{0<|h|≤L} |ram(h)| ≤ 2 L τ(q)`.

Everything is stated for the actual objects of `PrimeGap37.RoughInitial`
(`ram`, `ram_zero`, `ram_scale`, `ram_crt`, `prime_ram`) and
`PrimeGap37.PeriodFront.Gram` (`fstPart`, `sndPart`, `fst_injective`,
`snd_injective`).  No replacement weight, measure or error function is
introduced.  The character `χ` is only ever assumed injective, which is
exactly the hypothesis `prime_ram` needs at each prime; the actual primitive
standard additive character `(ZMod.stdAddChar).mulShift a` satisfies it by
`PeriodFront.Gram.scalar_injective` (see `std_char_injective` below), and
a degenerate character is never given the same bound. -/

open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtH
open PrimeGap37.RoughInitial

/-! ### §2. The actual frequency support `0 < |h| ≤ L` -/

/-- The actual frequency support `0 < |h| ≤ L` of
`target168_rough_initial.md` §2.  This is definitionally the object
`PrimeGap37.ExtV.freqBox` of package V. -/
def freqBox (L : ℝ) : Finset ℤ :=
  Finset.Icc 1 (Int.floor L) ∪ Finset.Icc (-Int.floor L) (-1)

theorem mem_freqBox {L : ℝ} {h : ℤ} : h ∈ freqBox L ↔ h ≠ 0 ∧ |h| ≤ L := by
  simp only [freqBox, Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨by omega, ?_⟩
      have hh : (0 : ℤ) ≤ h := by omega
      rw [abs_of_nonneg hh]
      exact le_trans (by exact_mod_cast h2) (Int.floor_le L)
    · refine ⟨by omega, ?_⟩
      have hh : h < 0 := by omega
      rw [abs_of_neg hh]
      have h3 : -h ≤ Int.floor L := by omega
      exact le_trans (by exact_mod_cast h3) (Int.floor_le L)
  · rintro ⟨h0, hL⟩
    by_cases hh : (0 : ℤ) ≤ h
    · left
      refine ⟨by omega, ?_⟩
      rw [abs_of_nonneg hh] at hL
      exact Int.le_floor.mpr hL
    · right
      have hneg : h < 0 := by omega
      refine ⟨?_, by omega⟩
      rw [abs_of_neg hneg] at hL
      have h3 : -h ≤ Int.floor L := Int.le_floor.mpr hL
      omega

/-- For `L < 1` the frequency box is empty: this is the `L < 1` case of the
second task. -/
theorem freqBox_eq_empty {L : ℝ} (hL : L < 1) : freqBox L = ∅ := by
  have hfl : Int.floor L ≤ 0 := by
    have h1 : (Int.floor L : ℝ) ≤ L := Int.floor_le L
    have h2 : Int.floor L < 1 := by exact_mod_cast lt_of_le_of_lt h1 hL
    omega
  refine Finset.eq_empty_of_forall_notMem (fun h hh => ?_)
  simp only [freqBox, Finset.mem_union, Finset.mem_Icc] at hh
  rcases hh with ⟨_, h2⟩ | ⟨h1, _⟩
  · omega
  · omega

/-! ### §2. The exact value of the unit sum at a squarefree modulus -/

/-- `target168_rough_initial.md` §2: for squarefree `q` and an injective
additive character, the unit sum is the product over the prime divisors of `q`
of `(p-1)` at the primes dividing `h` and `-1` at the others.  The CRT
step uses `RoughInitial.ram_crt` with the actual `fstPart`/`sndPart`
characters, whose injectivity is `PeriodFront.Gram.fst_injective` /
`snd_injective`; no degenerate character is used. -/
theorem ram_eq_prod {q : ℕ} [nz : NeZero q] (hq : Squarefree q) (χ : AddChar (ZMod q) ℂ)
    (hc : Function.Injective χ) (h : ℤ) :
    ram χ (h : ZMod q) =
      ∏ p ∈ q.primeFactors, (if (p : ℤ) ∣ h then ((p : ℂ) - 1) else -1) := by
  induction q using induction_on_primes generalizing nz with
  | zero => exact (hq.ne_zero rfl).elim
  | one =>
    have hz : (h : ZMod 1) = 0 := Subsingleton.elim _ _
    rw [hz, ram_zero, Nat.totient_one, Nat.primeFactors_one, Finset.prod_empty]
    simp
  | prime_mul p n hp ih =>
    have hn : Squarefree n := hq.of_mul_right
    have hcop : Nat.Coprime p n := Nat.coprime_of_squarefree_mul hq
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero n := ⟨hn.ne_zero⟩
    have hfst : (ZMod.chineseRemainder hcop (h : ZMod (p * n))).1 = (h : ZMod p) :=
      congrArg Prod.fst (map_intCast (ZMod.chineseRemainder hcop).toRingHom h)
    have hsnd : (ZMod.chineseRemainder hcop (h : ZMod (p * n))).2 = (h : ZMod n) :=
      congrArg Prod.snd (map_intCast (ZMod.chineseRemainder hcop).toRingHom h)
    rw [ram_crt hcop χ (h : ZMod (p * n)), hfst, hsnd]
    have hP : ram (PeriodFront.Gram.fstPart hcop χ) (h : ZMod p) =
        (if (p : ℤ) ∣ h then ((p : ℂ) - 1) else -1) := by
      have hi := PeriodFront.Gram.fst_injective hcop hc
      by_cases hz : (h : ZMod p) = 0
      · have hdvd : (p : ℤ) ∣ h := (CharP.intCast_eq_zero_iff (ZMod p) p h).mp hz
        simp only [hdvd, ↓reduceIte]
        rw [hz, ram_zero, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
        simp
      · have hnd : ¬ (p : ℤ) ∣ h :=
          fun hd => hz ((CharP.intCast_eq_zero_iff (ZMod p) p h).mpr hd)
        simp only [hnd, ↓reduceIte]
        rw [prime_ram _ hi hz]
    have hN : ram (PeriodFront.Gram.sndPart hcop χ) (h : ZMod n) =
        ∏ p ∈ n.primeFactors, (if (p : ℤ) ∣ h then ((p : ℂ) - 1) else -1) :=
      ih hn (PeriodFront.Gram.sndPart hcop χ) (PeriodFront.Gram.snd_injective hcop hc)
    rw [hP, hN]
    have hpf : (p * n).primeFactors = insert p n.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hn.ne_zero, hp.primeFactors, Finset.singleton_union]
    have hpnot : p ∉ n.primeFactors := fun hm =>
      (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hm)
    rw [hpf, Finset.prod_insert hpnot]

/-- `target168_rough_initial.md` §2, the displayed finite identity
`|r(h)| = ∏_{p∣(q,h)} (p-1)` for squarefree `q`. -/
theorem norm_ram_eq_prod {q : ℕ} [NeZero q] (hq : Squarefree q) (χ : AddChar (ZMod q) ℂ)
    (hc : Function.Injective χ) (h : ℤ) :
    ‖ram χ (h : ZMod q)‖ =
      ∏ p ∈ Finset.filter (fun p : ℕ => (p : ℤ) ∣ h) q.primeFactors, ((p : ℝ) - 1) := by
  rw [ram_eq_prod hq χ hc h]
  have hn : ‖∏ p ∈ q.primeFactors, (if (p : ℤ) ∣ h then ((p : ℂ) - 1) else -1)‖ =
      ∏ p ∈ q.primeFactors, ‖(if (p : ℤ) ∣ h then ((p : ℂ) - 1) else -1)‖ := by simp
  rw [hn]
  have hterm : ∀ p ∈ q.primeFactors,
      ‖(if (p : ℤ) ∣ h then ((p : ℂ) - 1) else -1)‖ =
        if (p : ℤ) ∣ h then ((p : ℝ) - 1) else 1 := by
    intro p hp
    by_cases hd : (p : ℤ) ∣ h
    · simp only [hd, ↓reduceIte]
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by
        have h2' : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
        exact_mod_cast h2'
      have hc1 : ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    · simp only [hd, ↓reduceIte, norm_neg, norm_one]
  rw [Finset.prod_congr rfl hterm]
  rw [Finset.prod_filter]

/-- `target168_rough_initial.md` §2: `|r(h)| ≤ (q,h)` for squarefree `q`
and an injective character.  The `h = 0` case is `φ(q) ≤ q`, so the statement
holds for every integer frequency, including the ones that vanish modulo `q`
but are not the integer zero. -/
theorem norm_ram_le_gcd {q : ℕ} [NeZero q] (hq : Squarefree q) (χ : AddChar (ZMod q) ℂ)
    (hc : Function.Injective χ) (h : ℤ) :
    ‖ram χ (h : ZMod q)‖ ≤ (Nat.gcd q h.natAbs : ℝ) := by
  rw [norm_ram_eq_prod hq χ hc h]
  let F : Finset ℕ := Finset.filter (fun p : ℕ => (p : ℤ) ∣ h) q.primeFactors
  let G : Finset ℕ := (Nat.gcd q h.natAbs).primeFactors
  have hg0 : Nat.gcd q h.natAbs ≠ 0 := by
    intro h0
    exact (NeZero.ne q) (Nat.gcd_eq_zero_iff.mp h0).1
  have hsub : F ⊆ G := by
    intro p hp
    simp only [F, G, Finset.mem_filter, Nat.mem_primeFactors] at hp ⊢
    obtain ⟨⟨hpr, hdq, _⟩, hdh⟩ := hp
    refine ⟨hpr, ?_, hg0⟩
    exact Nat.dvd_gcd hdq (Int.natAbs_dvd_natAbs.mpr hdh)
  have hpr : ∀ p ∈ F, (2 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    have h2' : 2 ≤ p := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
    exact_mod_cast h2'
  have hstep1 : (∏ p ∈ F, ((p : ℝ) - 1)) ≤ ∏ p ∈ F, (p : ℝ) :=
    Finset.prod_le_prod₀ (fun p hp => by linarith [hpr p hp])
      (fun p hp => by linarith [hpr p hp])
  have h1 : (1 : ℝ) ≤ ∏ p ∈ (G \ F), (p : ℝ) := by
    have hconst : (∏ _p ∈ (G \ F), (1 : ℝ)) = 1 := by simp
    rw [← hconst]
    refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => ?_)
    have hpos : 1 ≤ p := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1.pos
    exact_mod_cast hpos
  have hnn : (0 : ℝ) ≤ ∏ p ∈ F, (p : ℝ) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hstep2 : (∏ p ∈ F, (p : ℝ)) ≤ ∏ p ∈ G, (p : ℝ) := by
    calc (∏ p ∈ F, (p : ℝ))
        = (∏ p ∈ F, (p : ℝ)) * 1 := by ring
      _ ≤ (∏ p ∈ F, (p : ℝ)) * (∏ p ∈ (G \ F), (p : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ = ∏ p ∈ G, (p : ℝ) := by
          rw [mul_comm]
          exact Finset.prod_sdiff (f := fun p : ℕ => (p : ℝ)) hsub
  have hdvd : ∏ p ∈ G, p ∣ Nat.gcd q h.natAbs :=
    Nat.prod_primeFactors_dvd (Nat.gcd q h.natAbs)
  have hpos : 0 < Nat.gcd q h.natAbs := Nat.pos_of_ne_zero hg0
  have hle : (∏ p ∈ G, p) ≤ Nat.gcd q h.natAbs := Nat.le_of_dvd hpos hdvd
  have hstep3 : (∏ p ∈ G, (p : ℝ)) ≤ (Nat.gcd q h.natAbs : ℝ) := by
    calc (∏ p ∈ G, (p : ℝ))
        = ((∏ p ∈ G, p : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (Nat.gcd q h.natAbs : ℝ) := by exact_mod_cast hle
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- The actual primitive standard additive character `e_q(a·)` of the
coherent unit class `a` is injective: this is what supplies the hypothesis of
`ram_eq_prod` for the real character, and it is the reason the bound cannot be
asserted for an arbitrary degenerate character. -/
theorem std_char_injective {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    Function.Injective ((ZMod.stdAddChar : AddChar (ZMod q) ℂ).mulShift (a : ZMod q)) :=
  PeriodFront.Gram.scalar_injective (a : ZMod q) a.isUnit

/-- `target168_rough_initial.md` §2 for `q = 1`: the unit sum is `1`. -/
theorem norm_ram_mod_one (χ : AddChar (ZMod 1) ℂ) (h : ℤ) :
    ‖ram χ (h : ZMod 1)‖ = 1 := by
  have hz : (h : ZMod 1) = 0 := Subsingleton.elim _ _
  rw [hz, ram_zero, Nat.totient_one]
  simp

/-- `target168_rough_initial.md` §2: a nonzero integer frequency that
vanishes modulo `q` still pays the full totient, `φ(q) ≤ q`. -/
theorem norm_ram_of_dvd {q : ℕ} [NeZero q] (χ : AddChar (ZMod q) ℂ) {h : ℤ}
    (hd : (q : ℤ) ∣ h) : ‖ram χ (h : ZMod q)‖ = (Nat.totient q : ℝ) := by
  have hz : (h : ZMod q) = 0 := (CharP.intCast_eq_zero_iff (ZMod q) q h).mpr hd
  rw [hz, ram_zero]
  simp

/-! ### §2. The divisor sum over the frequency box -/

private lemma pos_of_mem_divisors {q d : ℕ} (hq : q ≠ 0) (hd : d ∈ q.divisors) : 0 < d :=
  Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hq)

private lemma card_Icc_one (m : ℕ) : (Finset.Icc (1 : ℤ) m).card = m := by
  rw [Int.card_Icc]
  have h : ((m : ℤ) + 1 - 1).toNat = (m : ℤ).toNat := by
    rw [show (m : ℤ) + 1 - 1 = m by omega]
  rw [h, Int.toNat_natCast]

private lemma card_filter_dvd_pos (d m : ℕ) (hd : 0 < d) :
    ((Finset.Icc (1 : ℤ) m).filter (fun h : ℤ => (d : ℤ) ∣ h)).card = m / d := by
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hd1 : (1 : ℤ) ≤ (d : ℤ) := by omega
  rw [← card_Icc_one (m / d)]
  symm
  refine Finset.card_bij (fun k _ => (d : ℤ) * k) ?_ ?_ ?_
  · intro k hk
    have hkm : 1 ≤ k ∧ k ≤ ((m / d : ℕ) : ℤ) := Finset.mem_Icc.mp hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hmul : (1 : ℤ) * 1 ≤ (d : ℤ) * k :=
          mul_le_mul hd1 hkm.1 (by positivity) (by positivity)
        linarith
      · calc (d : ℤ) * k ≤ (d : ℤ) * ((m / d : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left hkm.2 (by positivity)
        _ = ((d * (m / d) : ℕ) : ℤ) := by push_cast; ring
        _ ≤ (m : ℤ) := by exact_mod_cast Nat.mul_div_le m d
    · exact dvd_mul_right (d : ℤ) k
  · intro k₁ _ k₂ _ hk
    exact mul_left_cancel₀ hd' hk
  · intro b hb
    have hbm : 1 ≤ b ∧ b ≤ (m : ℤ) := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
    have hdb : (d : ℤ) ∣ b := (Finset.mem_filter.mp hb).2
    refine ⟨b / (d : ℤ), ?_, Int.mul_ediv_cancel' hdb⟩
    simp only [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hle0 : b / (d : ℤ) ≤ 0 := by omega
      have hmul : (d : ℤ) * (b / (d : ℤ)) ≤ (d : ℤ) * 0 :=
        mul_le_mul_of_nonneg_left hle0 (le_of_lt hdpos)
      rw [Int.mul_ediv_cancel' hdb] at hmul
      omega
    · rw [Int.natCast_ediv]
      exact Int.ediv_le_ediv hdpos hbm.2

private lemma card_filter_dvd_neg (d m : ℕ) :
    ((Finset.Icc (-(m : ℤ)) (-1)).filter (fun h : ℤ => (d : ℤ) ∣ h)).card =
      ((Finset.Icc (1 : ℤ) m).filter (fun h : ℤ => (d : ℤ) ∣ h)).card := by
  refine Finset.card_bij (fun h _ => -h) ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢
    obtain ⟨⟨h1, h2⟩, hd⟩ := hh
    exact ⟨⟨by omega, by omega⟩, dvd_neg.mpr hd⟩
  · intro h₁ _ h₂ _ hh
    omega
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨b1, b2⟩, hd⟩ := hb
    refine ⟨-b, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, dvd_neg.mpr hd⟩

/-- The exact count `#{0 < |h| ≤ L : d ∣ h} = 2 ⌊L/d⌋` used in the divisor
sum of `target168_rough_initial.md` §2. -/
theorem card_filter_dvd_freqBox (L : ℝ) (hL : 0 ≤ L) (d : ℕ) (hd : 0 < d) :
    ((freqBox L).filter (fun h : ℤ => (d : ℤ) ∣ h)).card =
      2 * ((Int.floor L).toNat / d) := by
  set n := (Int.floor L).toNat
  have hn : Int.floor L = (n : ℤ) :=
    (Int.toNat_of_nonneg (Int.le_floor.mpr (by exact_mod_cast hL))).symm
  have hfb : freqBox L = Finset.Icc (1 : ℤ) (n : ℤ) ∪ Finset.Icc (-(n : ℤ)) (-1) := by
    simp only [freqBox, hn]
  rw [hfb, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Icc (1 : ℤ) (n : ℤ)).filter (fun h : ℤ => (d : ℤ) ∣ h))
      ((Finset.Icc (-(n : ℤ)) (-1)).filter (fun h : ℤ => (d : ℤ) ∣ h)) := by
    rw [Finset.disjoint_left]
    intro h hh1 hh2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hh1 hh2
    omega
  rw [Finset.card_union_of_disjoint hdisj, card_filter_dvd_neg d n,
    card_filter_dvd_pos d n hd]
  omega

private lemma gcd_le_sum_divisors {q : ℕ} (hq : q ≠ 0) (h : ℤ) :
    (Nat.gcd q h.natAbs : ℝ) ≤
      ∑ d ∈ q.divisors, (if (d : ℤ) ∣ h then (d : ℝ) else 0) := by
  have hsub : (Nat.gcd q h.natAbs).divisors ⊆
      Finset.filter (fun d : ℕ => (d : ℤ) ∣ h) q.divisors := by
    intro d hd
    simp only [Nat.mem_divisors, Finset.mem_filter] at hd ⊢
    obtain ⟨hdg, _⟩ := hd
    refine ⟨⟨dvd_trans hdg (Nat.gcd_dvd_left q h.natAbs), hq⟩, ?_⟩
    exact Int.natAbs_dvd_natAbs.mp (dvd_trans hdg (Nat.gcd_dvd_right q h.natAbs))
  calc (Nat.gcd q h.natAbs : ℝ)
      = ∑ d ∈ (Nat.gcd q h.natAbs).divisors, (Nat.totient d : ℝ) := by
          have hcast : (((Nat.gcd q h.natAbs).divisors.sum Nat.totient : ℕ) : ℝ) =
              ∑ d ∈ (Nat.gcd q h.natAbs).divisors, (Nat.totient d : ℝ) := by
            rw [Nat.cast_sum]
          calc (Nat.gcd q h.natAbs : ℝ)
              = (((Nat.gcd q h.natAbs).divisors.sum Nat.totient : ℕ) : ℝ) := by
                rw [Nat.sum_totient (Nat.gcd q h.natAbs)]
            _ = ∑ d ∈ (Nat.gcd q h.natAbs).divisors, (Nat.totient d : ℝ) := hcast
    _ ≤ ∑ d ∈ (Nat.gcd q h.natAbs).divisors, (d : ℝ) :=
          Finset.sum_le_sum fun d _ => by exact_mod_cast Nat.totient_le d
    _ ≤ ∑ d ∈ Finset.filter (fun d : ℕ => (d : ℤ) ∣ h) q.divisors, (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ d ∈ q.divisors, (if (d : ℤ) ∣ h then (d : ℝ) else 0) :=
          Finset.sum_filter _ _

/-- `target168_rough_initial.md` §2: for real `L ≥ 0`, positive and negative
integer frequencies together,
`∑_{0<|h|≤L} |r(h)| ≤ 2 L τ(q)`.
This covers `L < 1` (empty box), nonzero frequencies that vanish modulo `q`
(`norm_ram_of_dvd`) and `q = 1` (`norm_ram_mod_one`). -/
theorem sum_norm_ram_le {q : ℕ} [NeZero q] (hq : Squarefree q) (χ : AddChar (ZMod q) ℂ)
    (hc : Function.Injective χ) {L : ℝ} (hL : 0 ≤ L) :
    ∑ h ∈ freqBox L, ‖ram χ (h : ZMod q)‖ ≤ 2 * L * (q.divisors.card : ℝ) := by
  set n := (Int.floor L).toNat
  have hnL : (n : ℝ) ≤ L := by
    have h1 : (n : ℤ) = Int.floor L :=
      Int.toNat_of_nonneg (Int.le_floor.mpr (by exact_mod_cast hL))
    have h2 : (Int.floor L : ℝ) ≤ L := Int.floor_le L
    have h3 : (n : ℝ) = (Int.floor L : ℝ) := by exact_mod_cast h1
    linarith
  calc ∑ h ∈ freqBox L, ‖ram χ (h : ZMod q)‖
      ≤ ∑ h ∈ freqBox L, (Nat.gcd q h.natAbs : ℝ) :=
        Finset.sum_le_sum fun h _ => norm_ram_le_gcd hq χ hc h
    _ ≤ ∑ h ∈ freqBox L, ∑ d ∈ q.divisors, (if (d : ℤ) ∣ h then (d : ℝ) else 0) :=
        Finset.sum_le_sum fun h _ => gcd_le_sum_divisors (NeZero.ne q) h
    _ = ∑ d ∈ q.divisors, ∑ h ∈ freqBox L, (if (d : ℤ) ∣ h then (d : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ d ∈ q.divisors, (d : ℝ) *
          (((freqBox L).filter (fun h : ℤ => (d : ℤ) ∣ h)).card : ℝ) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ _d ∈ q.divisors, 2 * (n : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : 0 < d := pos_of_mem_divisors (NeZero.ne q) hd
        have hcard : ((freqBox L).filter (fun h : ℤ => (d : ℤ) ∣ h)).card = 2 * (n / d) :=
          card_filter_dvd_freqBox L hL d hd0
        rw [hcard]
        push_cast
        have hle : (d : ℝ) * ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.mul_div_le n d
        linarith
    _ = 2 * (n : ℝ) * (q.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 2 * L * (q.divisors.card : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith

#print axioms freqBox_eq_empty
#print axioms ram_eq_prod
#print axioms norm_ram_eq_prod
#print axioms norm_ram_le_gcd
#print axioms std_char_injective
#print axioms norm_ram_mod_one
#print axioms norm_ram_of_dvd
#print axioms card_filter_dvd_freqBox
#print axioms sum_norm_ram_le
end PrimeGap37.ExtH
end
