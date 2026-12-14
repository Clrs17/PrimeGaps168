import Target168PreSmallMarks
/-! Song--Yue 10:294--305 (Polymath Lemma 1.3(ii),(iii)).
Use y=3X, C=2, ε=1/4, D=2r with r≥1. The same progression estimate
also bounds the unit centre, including outside the original window. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open UnifiedError
set_option maxHeartbeats 1700000

def tau (n : ℕ) := (n.divisors.card:ℝ)
def logCap (X : ℕ) := 1+Real.log X

theorem unit_of_all {q : ℕ} (hq : 0 < q) (S : Finset ℕ) (F : ℕ → ℝ)
    (h0 : ∀ n, 0 ≤ F n) {K : ℝ} (h : ∀ b, residueSum S F q b ≤ K) :
    unitMean S F q ≤ K := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let T := S.filter fun n => n.Coprime q
  have hg (u : (ZMod q)ˣ) : (∑ n ∈ T.filter (fun n => residueUnit q n = u), F n) ≤ K := by
    refine le_trans ?_ (h (u:ZMod q).val)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => h0 n)
    intro n hn
    obtain ⟨ht,he⟩ := mem_filter.mp hn
    obtain ⟨hs,hu⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨hs,?_⟩
    rw [residueUnit,dite_eq_left hu] at he
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,← he,ZMod.coe_unitOfCoprime]
  have h1 := sum_le_sum (s:=univ) (fun u _ => hg u)
  rw [sum_fiberwise_of_maps_to (fun n _ => mem_univ (residueUnit q n)),
    sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,mul_comm] at h1
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))).mpr h1

def ProgressionMoment (X r b : ℕ) (K : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (X:ℝ)^(0.539:ℝ) → ∀ a,
    residueSum (Icc 1 (3*X)) (fun n => tau n^(2*r)) q a ≤
      K * (3*(X:ℝ)/q*tau q^b*logCap X^b + (X:ℝ)^(1/4:ℝ))

theorem tau_one {n : ℕ} (hn : 0 < n) : 1 ≤ tau n := by
  have h : 0 < n.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
  unfold tau
  exact_mod_cast Nat.succ_le_of_lt h

theorem priced_residue {X r b q : ℕ} {S : Finset ℕ} {K : ℝ}
    (hx : 1 ≤ (X:ℝ)) (hk : 0 ≤ K) (hs : S ⊆ Icc 1 (3*X))
    (hp : ProgressionMoment X r b K) (hq : 0 < q)
    (hQ : (q:ℝ) ≤ (X:ℝ)^(0.539:ℝ)) (a : ℕ) :
    residueSum S (fun n => (divisorWeight r (Real.log X) n)^2) q a ≤
      4*K*X/q*tau q^b*logCap X^(b+2*r) := by
  have hx' := zero_lt_one.trans_le hx
  have h0 : 1 ≤ logCap X := le_add_of_nonneg_right (Real.log_nonneg hx)
  have h1 : (X:ℝ)^(1/4:ℝ) ≤ X/(q:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ (X:ℝ)^(1/4:ℝ))).trans ?_
    rw [← Real.rpow_add hx']
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num :
      (1/4:ℝ)+0.539 ≤ 1)).trans_eq (Real.rpow_one _)
  have h2 : (X:ℝ)^(1/4:ℝ) ≤ X/(q:ℝ)*tau q^b*logCap X^b :=
    h1.trans ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (tau_one hq))).trans
      (le_mul_of_one_le_right (by unfold tau; positivity) (one_le_pow₀ h0)))
  have h3 : residueSum S (fun n => tau n^(2*r)) q a ≤ 4*K*X/q*tau q^b*logCap X^b := by
    refine le_trans ?_ ((hp q hq hQ a).trans ?_)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
        (fun _ _ _ => by unfold tau; positivity)
    · exact (mul_le_mul_of_nonneg_left (add_le_add_right h2 _) hk).trans_eq (by ring)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h3
    (by positivity : 0 ≤ logCap X^(2*r))).trans_eq (by rw [pow_add,mul_assoc]))
  rw [residueSum,residueSum,sum_mul]
  refine sum_le_sum fun n _ => ?_
  rw [divisorWeight,mul_pow,← pow_mul,← pow_mul,mul_comm r]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hx)
    (by unfold logCap; linarith : Real.log X ≤ logCap X) _) (by positivity)

#print axioms unit_of_all
#print axioms priced_residue
end PrimeGap37.PreX
end
