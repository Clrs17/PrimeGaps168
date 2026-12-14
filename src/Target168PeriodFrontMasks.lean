import Target168PeriodFrontOrigin

/-! target168_periodfront_bilinear.md §§5, 12.  All Möbius signs and the
actual ce-line retained on every divisor of E, even when E=1. -/
noncomputable section
open Finset PrimeGap182Audit
namespace PrimeGap37.PeriodFront.Window

def lineMod (S : Finset ℕ) := ∏ p ∈ S, p

theorem line_divisor {E : ℕ} (hE : Squarefree E) {S : Finset ℕ}
    (hs : S∈E.primeFactors.powerset) : lineMod S ∣ E := by
  have h := prod_dvd_prod_of_subset S E.primeFactors (fun p => p) (mem_powerset.mp hs)
  rwa [Nat.prod_primeFactors_of_squarefree hE] at h

theorem prime_masks {E L : ℕ} (h : E.Coprime L) {B : ℤ} (hb : (E:ℤ)∣B)
    (c d : ℕ) (A ρ : Points) (n : ℤ) :
    (∏ p ∈ (E*L).primeFactors, polar (E*L) d c 1 A ρ B p (n:ZMod p)) =
    (∏ p ∈ E.primeFactors, ((1:ℂ)-if (n:ZMod p)+ρ p*d=0 then 1 else 0)) *
    (∏ p ∈ L.primeFactors, polar L d c E A ρ B p (n:ZMod p)) := by
  rw [h.primeFactors_mul,prod_union h.disjoint_primeFactors]
  refine congrArg₂ (·*·) (prod_congr rfl fun p hp => ?_) ?_
  · have hpr := Nat.prime_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨hpr⟩
    have hu : (B:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)) hb)
    simp only [polar,dite_eq_left hpr,hu,mul_zero,zero_div,AddChar.map_zero_eq_one]
    split <;> simp
  · refine prod_congr rfl fun p _ => ?_
    simp only [polar,one_mul]

theorem all_masks {E L : ℕ} (h : E.Coprime L) {B : ℤ} (hb : (E:ℤ)∣B)
    (c d : ℕ) (A ρ : Points) (n : ℤ) :
    (∏ p ∈ (E*L).primeFactors, polar (E*L) d c 1 A ρ B p (n:ZMod p)) =
    (∑ S ∈ E.primeFactors.powerset, (-1:ℂ)^S.card *
      (if ∀ p ∈ S, (n:ZMod p)+ρ p*d=0 then 1 else 0)) *
    (∏ p ∈ L.primeFactors, polar L d c E A ρ B p (n:ZMod p)) := by
  rw [prime_masks h hb,Finset.prod_sub]
  simp only [prod_const_one,mul_one,Finset.prod_boole]

theorem prime_line {S : Finset ℕ} (hu : ∀ p∈S, Nat.Prime p) (ρ : Points) (d₀ : ℕ) :
    ∃ b : ℕ, ∀ p ∈ S, (b:ZMod p) = -(ρ p*d₀) := by
  let z (p : ℕ) := (-(ρ p*d₀)).val
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset z id S
    (fun _ hp => (hu _ hp).ne_zero) (by
      intro p hp q hq hne
      exact (Nat.coprime_primes (hu p hp) (hu q hq)).mpr hne)
  refine ⟨b,fun p hp => ?_⟩
  let : Fact p.Prime := ⟨hu p hp⟩
  have he : (b:ZMod p)=(z p:ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hb p hp)
  rw [he,show z p = (-(ρ p*d₀)).val by rfl,ZMod.natCast_zmod_val]

theorem level_zero (m : ℕ) (n b : ℤ) :
    (n:ZMod m)=(b:ZMod m) ↔ (m:ℤ)∣n-b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]

theorem line_mod_iff {S : Finset ℕ} (hu : ∀ p∈S, Nat.Prime p) (n b : ℤ) :
    (n:ZMod (lineMod S))=(b:ZMod (lineMod S)) ↔ ∀ p∈S, (n:ZMod p)=(b:ZMod p) := by
  rw [level_zero,lineMod,Nat.cast_prod]
  simp only [level_zero]
  constructor
  · intro h p hp
    exact dvd_trans (dvd_prod_of_mem _ hp) h
  · intro h
    refine Finset.prod_dvd_of_coprime ?_ h
    intro p hp q hq hne
    exact ((Nat.coprime_primes (hu p hp) (hu q hq)).mpr hne).isCoprime

theorem actual_line {S : Finset ℕ} {c : ℕ} (hu : ∀ p∈S, Nat.Prime p)
    (hc : c.Coprime (lineMod S)) (ρ : Points) (d₀ : ℕ) (r : ZMod c) :
    ∃ n₀ : ZMod (c*lineMod S), ∀ d : ℕ, d ≡ d₀ [MOD c*lineMod S] → ∀ n : ℤ,
      ((n:ZMod c)=r ∧ ∀ p∈S, (n:ZMod p)+ρ p*d=0) ↔
      (n:ZMod (c*lineMod S))=n₀ := by
  obtain ⟨b,hb⟩ := prime_line hu ρ d₀
  refine ⟨(ZMod.chineseRemainder hc).symm (r,(b:ZMod (lineMod S))), fun d hd n => ?_⟩
  have hcrt : ((n:ZMod (c*lineMod S))=
      (ZMod.chineseRemainder hc).symm (r,(b:ZMod (lineMod S)))) ↔
      (n:ZMod c)=r ∧ (n:ZMod (lineMod S))=(b:ZMod (lineMod S)) := by
    rw [RingEquiv.eq_symm_apply,map_intCast,Prod.mk.injEq]
    rfl
  rw [hcrt,← Int.cast_natCast b,line_mod_iff hu]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => ?_
  have hp' : p ∣ c*lineMod S := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => i) hp) c
  have he : (d:ZMod p)=(d₀:ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hd.of_dvd hp')
  rw [he,Int.cast_natCast,hb p hp,eq_neg_iff_add_eq_zero]

#print axioms line_divisor
#print axioms prime_masks
#print axioms all_masks
#print axioms prime_line
#print axioms level_zero
#print axioms line_mod_iff
#print axioms actual_line
end PrimeGap37.PeriodFront.Window

