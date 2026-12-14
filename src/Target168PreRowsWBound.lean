import Target168PreRowsWPhysical
/-! The direct hmean argument of PreHit.rows_ready from the exact
primitive mean. No second application of a physical fibre bound. -/
noncomputable section
open Finset
namespace PrimeGap37.PreShared
open PreW PreRows
variable {N e : ℕ} {ι : Type*} {X R A M C K : ℝ}
set_option maxHeartbeats 2100000

theorem source_price (G : ℕ+) (s : ℕ+) (he : 0 < e) (hd : e ∣ s.val*G.val)
    (hsq : Squarefree (s.val*G.val))
    (j : Coherent) (m n : Fin N → ℕ) (hm : translated m A M) (hn : translated n A M)
    (hM : 1 ≤ M) (hW : ((s.val*G.val:ℕ):ℝ) ≤ X^R) (hsy : SYPrimitive X R A M C N) :
    let r := s.val*G.val/e
    meanCost G (actual G e j m n) s ≤
      (((9:ℝ)^6)^e.primeFactors.card*C) * (e:ℝ)^5 * ((r:ℝ)^3*M^4+(r:ℝ)^2*M^6) := by
  let r := s.val*G.val/e
  have hd' : r ∣ s.val*G.val := Nat.div_dvd_of_dvd hd
  have hp := Nat.mul_pos s.property G.property
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hp hd) he
  let _ : NeZero r := ⟨hr.ne'⟩
  let _ : NeZero e := ⟨he.ne'⟩
  have heq : r*e = s.val*G.val := Nat.div_mul_cancel hd
  have hc : Nat.Coprime r e := Nat.coprime_of_squarefree_mul (heq.symm ▸ hsq)
  have hsize : (r:ℝ) ≤ X^R :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hp hd')).trans hW
  have hb := hsy r (Squarefree.squarefree_of_dvd hd' hsq) hsize hM (scale j (s.val*G.val) e)
    m n hm hn (kept (s.val*G.val) m) (kept (s.val*G.val) n)
    (kept_unit hd') (kept_unit hd')
  apply (mean_cost G s heq hc (Squarefree.squarefree_of_dvd hd hsq)
    (source r (s.val*G.val) e j m n) (fun x => atUnit e (m x)) (fun y => atUnit e (n y))
    (actual G e j m n) (actual_code G s e hd j m n)).trans
  apply (mul_le_mul_of_nonneg_left hb (show 0 ≤ maskPrice e by unfold maskPrice; positivity)).trans_eq
  dsimp only [maskPrice,r]
  ring

theorem hmean (G : ℕ+) (I : Finset ι) (σ : ι → Sample G.val e)
    (he : 0 < e) (j : Coherent) (m n : Fin N → ℕ)
    (hm : translated m A M) (hn : translated n A M) (hM : 1 ≤ M)
    (hp : ∀ i ∈ I, ((σ i).s.val:ℝ)*G.val ≤ X^R)
    (hsy : SYPrimitive X R A M C N) (hk : ((9:ℝ)^6)^e.primeFactors.card*C ≤ K) :
    ∀ s ∈ shared I σ, let r := s.val*G.val/e
      meanCost G (actual G e j m n) s ≤ K * (e:ℝ)^5 * ((r:ℝ)^3*M^4 + (r:ℝ)^2*M^6) := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  have h := source_price G (σ i).s he (σ i).edvd (σ i).sq j m n hm hn hM
    (by rw [Nat.cast_mul]; exact hp i hi) hsy
  apply h.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) (by positivity)

theorem omega_uniform {ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : ℝ, 1 ≤ x → ∀ d : ℕ, Squarefree d → (d:ℝ) ≤ x^R →
      ∀ c : ℝ, 0 ≤ c → ((9:ℝ)^6)^d.primeFactors.card*c ≤ C₀*x^ε*c := by
  obtain ⟨C₀,hc,h⟩ := omega_cost (by norm_num : (1:ℝ) ≤ 9^6) hr he
  exact ⟨C₀,hc,fun x hx d hd hd' _ hc' => mul_le_mul_of_nonneg_right (h x hx d hd hd') hc'⟩

end PrimeGap37.PreShared
end
