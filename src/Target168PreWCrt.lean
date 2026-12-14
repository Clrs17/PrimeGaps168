import Target168PreWCenter
/-! Full squarefree zero-frequency CRT, with the actual factor m·u³.
No prime estimate on non-zero shifts is used. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreW
open RoughInitial ExtW6 PeriodFront.Gram PreCenter
set_option maxHeartbeats 1600000

def corr {q : ℕ} [NeZero q] (χ : AddChar (ZMod q) ℂ) (A B : Root q) : ℂ :=
  ∑ h : Root q, trace3 χ (A*h) * star (trace3 χ (B*h))

theorem corr_crt {p n : ℕ} [NeZero p] [NeZero n] [NeZero (p*n)]
    (h : p.Coprime n) (χ : AddChar (ZMod (p*n)) ℂ) (A B : Root (p*n)) :
    corr χ A B = corr (fstPart h χ) (split h A).1 (split h B).1 *
      corr (sndPart h χ) (split h A).2 (split h B).2 := by
  let F := fun y : Root p => trace3 (fstPart h χ) ((split h A).1*y) *
    star (trace3 (fstPart h χ) ((split h B).1*y))
  let G := fun y : Root n => trace3 (sndPart h χ) ((split h A).2*y) *
    star (trace3 (sndPart h χ) ((split h B).2*y))
  have hh (x : Root (p*n)) : trace3 χ (A*x) * star (trace3 χ (B*x)) =
      F (split h x).1 * G (split h x).2 := by
    unfold F G
    rw [trace3_crt h χ,trace3_crt h χ,map_mul,map_mul,star_mul]
    simp only [Prod.fst_mul,Prod.snd_mul]
    ring
  unfold corr
  simp_rw [hh]
  have he := (split h).toEquiv.sum_comp (fun x => F x.1 * G x.2)
  rw [Fintype.sum_prod_type] at he
  refine he.trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun y _ => by rw [mul_sum]

theorem corr_prod {q : ℕ} [nz : NeZero q] (hq : Squarefree q)
    (χ : AddChar (ZMod q) ℂ) (hi : Function.Injective χ) (A B : Root q)
    (a b : ℕ) (he : (A:ZMod q)*a=(B:ZMod q)*b) (hb : b.Coprime q) :
    corr χ A B = ∏ p ∈ q.primeFactors, ((p:ℂ) *
      (if p ∣ ((a:ℤ)-b).natAbs then 1 else 0) - kappa3 p) := by
  induction q using induction_on_primes generalizing nz with
  | zero => exact (hq.ne_zero rfl).elim
  | one =>
    have ht (x : Root 1) : trace3 χ x = 1 := by
      simp [trace3,complete,phase,show ∀ x : ZMod 1, x=0 from fun _ => Subsingleton.elim _ _]
    simp [corr,ht]
  | prime_mul p n hp ih =>
    have hn : Squarefree n := hq.of_mul_right
    have h := Nat.coprime_of_squarefree_mul hq
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : NeZero n := ⟨hn.ne_zero⟩
    have hm := congrArg (ZMod.chineseRemainder h) he
    rw [map_mul,map_mul,map_natCast,map_natCast] at hm
    have h1 : ((split h A).1:ZMod p)*a = ((split h B).1:ZMod p)*b := congrArg Prod.fst hm
    have h2 : ((split h A).2:ZMod n)*a = ((split h B).2:ZMod n)*b := congrArg Prod.snd hm
    have hu := Nat.coprime_mul_iff_right.mp hb
    have hk : (split h A).1 = (split h B).1 ↔ p ∣ ((a:ℤ)-b).natAbs := by
      rw [← Int.natCast_dvd_natCast,Int.natCast_natAbs,dvd_abs,← ZMod.intCast_zmod_eq_zero_iff_dvd,
        Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_eq_zero]
      constructor
      · intro heq
        rw [heq] at h1
        exact (Units.isUnit _).mul_right_inj.mp h1
      · intro heq
        rw [heq] at h1
        exact Units.ext (((ZMod.isUnit_iff_coprime b p).mpr hu.1).mul_left_inj.mp h1)
    have hpf : (p * n).primeFactors = insert p n.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hn.ne_zero,hp.primeFactors,singleton_union]
    have hnot : p ∉ n.primeFactors := fun h' =>
      hp.coprime_iff_not_dvd.mp h (Nat.dvd_of_mem_primeFactors h')
    rw [hpf,prod_insert hnot,corr_crt h,ih hn _ (snd_injective h hi) _ _ h2 hu.2]
    congr 1
    have h0 := shared_zero_exact (fstPart h χ) (fst_injective h hi) (split h A).1 (split h B).1
    simp only [hk] at h0
    exact h0

#print axioms corr_crt
#print axioms corr_prod
end PrimeGap37.PreW
end
