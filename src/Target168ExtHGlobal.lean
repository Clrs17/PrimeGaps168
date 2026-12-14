import Target168ExtHSum

/-! Summation on a genuine dyadic box. The weights and all three transforms
may depend on both summation indices. No regularity of the root as q varies
is used for this particular absolute error. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.ExtH
set_option maxHeartbeats 2400000

theorem divisor_pair_bound {δ : ℝ} (hδ : 0 < δ) (d e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), 1 ≤ x → ∀ q m : ℕ+,
      (q.val:ℝ) ≤ x^(2:ℝ) → (m.val:ℝ) ≤ x^(2:ℝ) →
      tau q^(d+4) * tau m^e ≤ C*x^δ := by
  let η : ℝ := δ / (2 * ((d:ℝ)+4+e))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨L,hL,h⟩ := Vendor.exists_card_divisors_bound hη
  refine ⟨L^(d+4+e), by positivity, ?_⟩
  intro x hx q m hq hm
  have hx0 : 0 < x := by linarith
  have bound (n : ℕ+) (hn : (n.val:ℝ) ≤ x^(2:ℝ)) : tau n ≤ L*x^(2*η) := by
    rw [Real.rpow_mul hx0.le]
    exact (h n.val n.property.ne').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hn hη.le) hL.le)
  refine (mul_le_mul (pow_le_pow_left₀ (tau_nonneg _) (bound q hq) (d+4))
    (pow_le_pow_left₀ (tau_nonneg _) (bound m hm) e)
    (pow_nonneg (tau_nonneg m) _) (by positivity)).trans_eq ?_
  rw [← pow_add,mul_pow,← Real.rpow_mul_natCast hx0.le]
  have he : 2 * η * ((d+4+e:ℕ):ℝ) = δ := by
    unfold η
    push_cast
    have ht : (0:ℝ) < d+4+(e:ℝ) := by positivity
    field_simp
  rw [he]

theorem dyadic_total {δ : ℝ} (hδ : 0 < δ) (d e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x ε Q M N₁ N₂ N₃ Bw B : ℝ)
      (qs ms : Finset ℕ+) (ψ₁ ψ₂ ψ₃ : Axis) (W : ℕ+ → ℕ+ → ℂ),
    1 ≤ x → 0 < Q → 0 < M → 0 < N₁ → 0 < N₂ → 0 < N₃ → 0 ≤ Bw → 0 ≤ B →
    (∀ q ∈ qs, Q ≤ (q.val:ℝ) ∧ (q.val:ℝ) ≤ 2*Q ∧ (q.val:ℝ) ≤ x^(2:ℝ) ∧ Squarefree q.val) →
    (∀ m ∈ ms, (m.val:ℝ) ≤ 2*M ∧ (m.val:ℝ) ≤ x^(2:ℝ)) →
    (∀ q ∈ qs, ∀ m ∈ ms, ∀ t, ‖ψ₁ q m t‖ ≤ Bw ∧ ‖ψ₂ q m t‖ ≤ Bw ∧ ‖ψ₃ q m t‖ ≤ Bw) →
    (∀ q ∈ qs, ∀ m ∈ ms, m.val.Coprime q.val → ‖W q m‖ ≤ B * tau q ^ d * tau m ^ e) →
    (∑ q ∈ qs, ∑ m ∈ ms, masked x ε Q N₁ N₂ N₃ ψ₁ ψ₂ ψ₃ W q m) ≤
      C * B * Bw^3 * M * x^(3*ε/2+δ) := by
  obtain ⟨K,hK,hdiv⟩ := divisor_pair_bound hδ d e
  refine ⟨32*K, by positivity, ?_⟩
  intro x ε Q M N₁ N₂ N₃ Bw B qs ms ψ₁ ψ₂ ψ₃ W hx hQ hM h1 h2 h3 hb hB hq hm hψ hw
  have hx0 := zero_lt_one.trans_le hx
  let F := 8 * B * Bw^3 * x^(3*ε/2) * (K*x^δ) / Q
  have hF : 0 ≤ F := by unfold F; positivity
  have hqs := dyadic_card hQ.le (s:=qs) (fun q h => (hq q h).2.1)
  have hms := dyadic_card hM.le (s:=ms) (fun m h => (hm m h).1)
  calc
    _ ≤ ∑ _q ∈ qs, ∑ _m ∈ ms, F := by
      refine sum_le_sum fun q hq' => sum_le_sum fun m hm' => ?_
      obtain ⟨hl,_,hqx,hs⟩ := hq q hq'
      have h := hψ q hq' m hm'
      refine (masked_le hx0 hQ h1 h2 h3 hb hB d e q m hl hs
        (fun t => (h t).1) (fun t => (h t).2.1) (fun t => (h t).2.2) (hw q hq' m hm')).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hdiv x hx q m hqx (hm m hm').2) (by positivity)) hQ.le
    _ = qs.card * ((ms.card : ℝ) * F) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ 2*Q * (2*M * F) :=
      mul_le_mul hqs (mul_le_mul_of_nonneg_right hms hF) (by positivity) (by positivity)
    _ = _ := by
      unfold F
      rw [Real.rpow_add hx0]
      field_simp
      ring

#print axioms divisor_pair_bound
#print axioms dyadic_total
end PrimeGap37.ExtH
end
