import Target168ExtSixthMeanInterface
/-! Uniform absorption of bounded costs per prime (including 2,3,5).
Allow any fixed polynomial bound n ≤ x^R. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreW
set_option maxHeartbeats 1600000

theorem omega_cost {B R ε : ℝ} (hb : 1 ≤ B) (hr : 0 < R) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 1 ≤ x → ∀ n : ℕ, Squarefree n →
      (n:ℝ) ≤ x ^ R → B ^ n.primeFactors.card ≤ C * x ^ ε := by
  let t := ε / R
  have ht : 0 < t := by unfold t; positivity
  have hb0 := zero_lt_one.trans_le hb
  obtain ⟨N,hN⟩ := exists_nat_gt (B ^ (1/t))
  refine ⟨B^N,by positivity,?_⟩
  intro x hx n hs hn
  let F := n.primeFactors.filter (fun p => p < N)
  let G := n.primeFactors.filter (fun p => ¬ p < N)
  have hsub : F ⊆ range N := fun _ h => mem_range.mpr (mem_filter.mp h).2
  have hfc : F.card ≤ N := (card_le_card hsub).trans_eq (card_range _)
  have hfg : F.card + G.card = n.primeFactors.card :=
    card_filter_add_card_filter_not (s:=n.primeFactors) (fun p => p < N)
  have hg : B^G.card ≤ ∏ p ∈ G, (p:ℝ)^t := by
    rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ => hb0.le)
    intro p hp
    have hp' : N ≤ p := le_of_not_gt (mem_filter.mp hp).2
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hb0.le (1/t))
      (hN.le.trans (Nat.cast_le.mpr hp')) ht.le
    rwa [← Real.rpow_mul hb0.le,one_div,inv_mul_cancel₀ ht.ne',Real.rpow_one] at h1
  have hh : (∏ p ∈ G, (p:ℝ)^t) ≤ ∏ p ∈ n.primeFactors, (p:ℝ)^t := by
    apply prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _) (fun p _ => by positivity)
    intro p hp _
    exact Real.one_le_rpow (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le) ht.le
  rw [Real.finsetProd_rpow n.primeFactors (fun p : ℕ => (p:ℝ)) (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hs] at hh
  have hx' := zero_lt_one.trans_le hx
  have h2 := Real.rpow_le_rpow (Nat.cast_nonneg n) hn ht.le
  rw [← Real.rpow_mul hx'.le,show R*t=ε from by unfold t; field_simp] at h2
  rw [← hfg,pow_add]
  exact mul_le_mul (pow_le_pow_right₀ hb hfc) (hg.trans (hh.trans h2)) (by positivity) (by positivity)

#print axioms omega_cost
end PrimeGap37.PreW
end
