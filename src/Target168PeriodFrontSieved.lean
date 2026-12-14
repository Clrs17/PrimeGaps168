import PrimeGaps186
import Target168PeriodFrontDyadic

/-! target168_periodfront_opening.md §9. Small-prime removal with the exact
186 threshold and the same actual q,r map used by assigned. -/
noncomputable section
open Finset Filter PrimeGap186
namespace PrimeGap37.PeriodFront.Sieved
open Bilinear

def tiny (B : ℕ) := ∏ p ∈ (Icc 1 B).filter Nat.Prime, p
def cut (x : ℝ) := ⌊Real.exp ((Real.log x)^(1/3:ℝ))⌋₊
def size (x : ℝ) := Real.exp ((Real.log x)^(2/3:ℝ))

theorem tiny_pos (B : ℕ) : 0 < tiny B :=
  prod_pos fun _ hp => (mem_filter.mp hp).2.pos

theorem small_eq {m : ℕ} (hm : Squarefree m) (B : ℕ) :
    smallPrimePart B m = m.gcd (tiny B) := by
  have hs := hm.squarefree_of_dvd (Nat.gcd_dvd_left m (tiny B))
  rw [smallPrimePart,← Nat.prod_primeFactors_of_squarefree hs,
    Nat.primeFactors_gcd hm.ne_zero (tiny_pos B).ne',tiny,
    Nat.primeFactors_prod (fun _ hp => (mem_filter.mp hp).2)]
  congr 1
  ext p
  simp only [mem_filter,mem_inter,mem_Icc]
  constructor
  · rintro ⟨hp,hp'⟩
    have ht := Nat.prime_of_mem_primeFactors hp
    exact ⟨hp,⟨ht.pos,hp'⟩,ht⟩
  · exact fun h => ⟨h.1,h.2.1.2⟩

theorem rough {q p : ℕ} {x : ℝ}
    (h : q.Coprime (tiny (cut x))) (hp : p.Prime) (hd : p∣q) :
    Real.exp ((Real.log x)^(1/3:ℝ)) < (p:ℝ) := by
  by_contra! hx
  have hmem : p ∈ (Icc 1 (cut x)).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor hx⟩,hp⟩
  exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd
    (show p∣tiny (cut x) from dvd_prod_of_mem id hmem))

theorem small_drift :
    ∀ᶠ x : ℕ in atTop, ∀ m : ℕ, Squarefree m →
      smallPrimePart (cut x) m ≤ size x → logAt x (m.gcd (tiny (cut x))) ≤ drift := by
  have hd : 0<drift := by norm_num [drift]
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp
    Real.tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1,ht.eventually (gt_mem_nhds hd)] with x hx hs
  intro m hm h
  have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hpos : (0:ℝ) < (m.gcd (tiny (cut x)):ℝ) :=
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm.ne_zero))
  rw [small_eq hm] at h
  have hu := Real.log_le_log hpos h
  rw [size,Real.log_exp] at hu
  change (Real.log (x:ℝ))^(-(1/3):ℝ)<drift at hs
  rw [logAt,div_le_iff₀ hlog]
  refine hu.trans ?_
  rw [show (2/3:ℝ)=-(1/3)+1 by norm_num,Real.rpow_add hlog,Real.rpow_one]
  exact mul_le_mul_of_nonneg_right hs.le hlog.le

theorem convolution_exception (k J : ℕ) (C A : ℝ) (hC : 1 ≤ C) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (S : Finset ℕ) (a : ℕ → ℕ) (α β : ℕ →₀ ℂ) (M N c W : ℝ),
        S ⊆ Icc 1 ⌊x^(0.539:ℝ)⌋₊ → (∀ m ∈ S, (a m).Coprime m) →
        0<M → 0<N → 0<c → 0≤W → M*N ≤ C*x →
        (∀ m ∈ α.support, c*M ≤ (m:ℝ) ∧ (m:ℝ) ≤ C*M) →
        (∀ n ∈ β.support, c*N ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*N) →
        (∀ n ∈ α.support, ‖α n‖ ≤ W * (n.divisors.card:ℝ)^k * (Real.log x)^k) →
        (∀ n ∈ β.support, ‖β n‖ ≤ W * (n.divisors.card:ℝ)^k * (Real.log x)^k) →
        (∑ m ∈ S.filter (fun m => size x < (smallPrimePart (cut x) m:ℝ)),
          (m.divisors.card:ℝ)^J * ‖fullDiscrepancy (finiteConvolution α β) m (a m)‖)
          ≤ K * W^2 * x / (Real.log x)^A := by
  obtain ⟨K,X,hk,_,ht⟩ := exceptional_smallPrimePart_fullDiscrepancy_log_saving
    0.539 (by norm_num) (by norm_num) (2*k+1) J ((2*k:ℕ):ℝ) (C^3)
    (one_le_pow₀ hC) A hA
  refine ⟨K,hk,?_⟩
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop (1:ℝ)] with x hx hx'
  intro S a α β M N c W hs ha hm hn hc hw hmn hα hβ hα' hβ'
  obtain ⟨hsupp,hbound⟩ := finiteConvolution_support_and_divisor_bound α β x M N c C W k
    hx' hm hn hc hC hw hmn hα hβ hα' hβ'
  refine ht x hx (W^2) (sq_nonneg _) S hs a ha (finiteConvolution α β) hsupp ?_
  intro n _
  rw [Real.rpow_natCast]
  exact hbound n

#print axioms tiny_pos
#print axioms small_eq
#print axioms rough
#print axioms small_drift
#print axioms convolution_exception
#print axioms PrimeGap186.finiteConvolution_support_and_divisor_bound
#print axioms PrimeGap186.exceptional_smallPrimePart_fullDiscrepancy_log_saving
#print axioms PrimeGap186.weighted_fullDiscrepancy_positiveSupport_log_growth
end PrimeGap37.PeriodFront.Sieved

