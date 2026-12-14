import Target168PeriodFrontPositive

/-! target168_periodfront_window.md §§8–9. Exact normalization of the external
rank-four premise. CRT lift of arbitrary physical local units. The second leg
uses Parseval with its unit mask, for every squarefree d including d = 1. -/
noncomputable section
open Finset PrimeGap182Audit
namespace PrimeGap37.PeriodFront.Window

theorem std_nontrivial (p : ℕ) [Fact p.Prime] :
    (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
  intro h
  have hm : ZMod.stdAddChar (0:ZMod p) = ZMod.stdAddChar (1:ZMod p) := by
    rw [h]; rfl
  exact zero_ne_one (ZMod.injective_stdAddChar hm)

theorem rank_four_two : IncidenceRankFourBound 2 := by
  intro c _
  have hc : Fintype.card (ZMod 2)ˣ = 1 := by rw [Fintype.card_units,ZMod.card]
  have hu (f : (ZMod 2)ˣ → ℂ) (hf : ∀ u, ‖f u‖≤1) : ‖∑ u, f u‖≤1 := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const,card_univ,hc,one_smul] using
      sum_le_sum (s:=univ) (g:=fun _ => (1:ℝ)) (fun u _ => hf u)
  have hs : 1≤Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  refine le_trans (b:=1) ?_ (by norm_num;linarith)
  unfold incidenceKloosterman4Raw
  refine hu _ fun _ => hu _ fun _ => hu _ fun _ => ?_
  rw [ZMod.stdAddChar_apply,Circle.norm_coe]

/-- The odd-prime normalized sum of Polymath8a (6.10), m = 4. -/
def normalized_four {p : ℕ} [Fact p.Prime] (c : ZMod p) : ℂ :=
  (∑ u : ZMod p, ∑ v : ZMod p, ∑ w : ZMod p, ∑ t : ZMod p,
    if u*v*w*t=c then ZMod.stdAddChar (u+v+w+t) else 0) /
    ((p:ℂ) * (Real.sqrt p:ℂ))

theorem rank_four_normalization {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) :
    ‖normalized_four c‖ ≤ 4 ↔
    ‖incidenceKloosterman4Raw c‖ ≤ 4 * (p:ℝ) * Real.sqrt p := by
  have hp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  rw [normalized_four,← incidenceKloosterman4Raw_eq_hypersurface c hc,
    norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (by positivity),mul_assoc]

theorem all_rank_four_iff : AllIncidenceRankFourBounds ↔
    ∀ p : ℕ, ∀ [Fact p.Prime], 3≤p → ∀ c : ZMod p, c≠0 → ‖normalized_four c‖ ≤ 4 := by
  constructor
  · exact fun h p _ _ c hc => (rank_four_normalization c hc).mpr (h p c hc)
  intro h p hp
  by_cases h3 : 3≤p
  · exact fun c hc => (rank_four_normalization c hc).mp (h p h3 c hc)
  have h2 := hp.out.two_le
  have he : p=2 := by omega
  subst p
  exact rank_four_two

theorem red_nat {M p : ℕ} [NeZero M] (hp : p∣M) (n : ℕ) :
    reduced p (n:ZMod M) = (n:ZMod p) := by
  have hc := map_natCast (ZMod.castHom hp (ZMod p)) n
  rw [ZMod.castHom_apply,ZMod.cast_eq_val] at hc
  exact hc

theorem red_int {M p : ℕ} [NeZero M] (hp : p∣M) (n : ℤ) :
    reduced p (n:ZMod M) = (n:ZMod p) := by
  have hc := map_intCast (ZMod.castHom hp (ZMod p)) n
  rw [ZMod.castHom_apply,ZMod.cast_eq_val] at hc
  exact hc

theorem complement_unit {M p : ℕ} (hM : Squarefree M) (hp : p∣M) :
    IsUnit ((M/p:ℕ):ZMod p) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  exact Nat.coprime_of_squarefree_mul (by rw [Nat.div_mul_cancel hp];exact hM)

/-- Actual local parameters are simultaneous. The lift depends on neither d nor n. -/
theorem lift_units {M : ℕ} [NeZero M] (hM : Squarefree M) (η : ∀ p, ZMod p)
    (hu : ∀ p ∈ M.primeFactors, IsUnit (η p)) :
    ∃ A : ZMod M, IsUnit A ∧
      ∀ p ∈ M.primeFactors, reduced p A = η p * ((M/p:ℕ):ZMod p)^2 := by
  let z (p : ℕ) := (η p * ((M/p:ℕ):ZMod p)^2).val
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset z id M.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero) (by
      intro p hp q hq hne
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  have ht (p : ℕ) (hp : p∈M.primeFactors) :
      (b:ZMod p) = η p * ((M/p:ℕ):ZMod p)^2 := by
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have he : (b:ZMod p) = (z p:ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hb p hp)
    rw [he,show z p=(η p * ((M/p:ℕ):ZMod p)^2).val from rfl,ZMod.natCast_zmod_val]
  refine ⟨(b:ZMod M),(ZMod.isUnit_iff_coprime _ _).mpr ?_,?_⟩
  · rw [← Nat.prod_primeFactors_of_squarefree hM]
    refine Nat.coprime_prod_right_iff.mpr fun p hp => (ZMod.isUnit_iff_coprime _ _).mp ?_
    rw [ht p hp]
    exact (hu p hp).mul ((complement_unit hM (Nat.dvd_of_mem_primeFactors hp)).pow 2)
  intro p hp
  rw [red_nat (Nat.dvd_of_mem_primeFactors hp),ht p hp]

/-- The physical product over the given local parameters on an arbitrary residue. -/
def local_row (M : ℕ) (η : ∀ p, ZMod p) (d : ℕ) (x : ZMod M) :=
  ∏ p ∈ M.primeFactors, prime_factor p (η p) d (reduced p x)

def local_sum (M : ℕ) (η : ∀ p, ZMod p) (d : ℕ) (n : ℤ) :=
  ∏ p ∈ M.primeFactors, prime_factor p (η p) d n

theorem local_row_int {M : ℕ} [NeZero M] (η : ∀ p, ZMod p) (d : ℕ) (n : ℤ) :
    local_row M η d n = local_sum M η d n := by
  refine prod_congr rfl fun p hp => ?_
  rw [red_int (Nat.dvd_of_mem_primeFactors hp)]

theorem lift_row {M : ℕ} [NeZero M] (hM : Squarefree M) (η : ∀ p, ZMod p)
    (A : ZMod M) (hA : ∀ p ∈ M.primeFactors, reduced p A = η p * ((M/p:ℕ):ZMod p)^2)
    (d : ℕ) (x : ZMod M) : physical A d x = local_row M η d x := by
  refine prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hpr⟩
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hn := isUnit_iff_ne_zero.mp (complement_unit hM hd)
  simp only [prime_factor,dite_eq_left hpr,scaled,hA p hp,red_nat hd]
  have hh : ((M/p:ℕ):ZMod p)⁻¹ * (η p * ((M/p:ℕ):ZMod p)^2) *
      (((M/p:ℕ):ZMod p)⁻¹ * reduced p x) = η p * reduced p x := by
    field_simp
  rw [hh]

theorem lift_sum {M : ℕ} [NeZero M] (hM : Squarefree M) (η : ∀ p, ZMod p)
    (A : ZMod M) (hA : ∀ p ∈ M.primeFactors, reduced p A = η p * ((M/p:ℕ):ZMod p)^2)
    (d : ℕ) (n : ℤ) : physical A d n = local_sum M η d n := by
  rw [lift_row hM η A hA,local_row_int]

#print axioms std_nontrivial
#print axioms rank_four_two
#print axioms rank_four_normalization
#print axioms all_rank_four_iff
#print axioms red_nat
#print axioms red_int
#print axioms complement_unit
#print axioms lift_units
#print axioms local_row_int
#print axioms lift_row
#print axioms lift_sum
end PrimeGap37.PeriodFront.Window

