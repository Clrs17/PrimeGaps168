import Target168ExtSRestore
/-! target168_periodfront_rows §1. The c=0 term after the second
Poisson transform; D=m u^3 - n v^3. Bounds are for subsets of
the integer samples, without enlarging the zero locus. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter

def D (u v m n : ℕ) : ℕ := ((m:ℤ)*u^3 - (n:ℤ)*v^3).natAbs

theorem D_zero {u v m n : ℕ} : D u v m n = 0 ↔ m*u^3 = n*v^3 := by
  rw [D,Int.natAbs_eq_zero,sub_eq_zero]
  exact_mod_cast Iff.rfl

theorem zero_param {u v m n : ℕ} (_hu : 0 < u) (hv : 0 < v)
    (hc : u.Coprime v) (hm : 0 < m) (hz : D u v m n = 0) :
    ∃ k : ℕ, 0 < k ∧ m = v^3*k ∧ n = u^3*k := by
  have he := D_zero.mp hz
  have hdiv : v^3 ∣ m*u^3 := he.symm ▸ dvd_mul_left _ _
  have hp : Nat.Coprime (v^3) (u^3) := (hc.symm.pow_left _).pow_right _
  obtain ⟨k,hk⟩ := hp.dvd_of_dvd_mul_right hdiv
  refine ⟨k,Nat.pos_of_ne_zero (fun e => ?_),hk,?_⟩
  · simp [e] at hk
    omega
  · apply Nat.eq_of_mul_eq_mul_right (pow_pos hv 3)
    rw [← he,hk]
    ring

theorem card_cap (S : Finset ℕ) {X : ℝ}
    (hs : ∀ n ∈ S, 0 < n ∧ (n:ℝ) ≤ X) (hx : 0 ≤ X) : (S.card:ℝ) ≤ X := by
  have hh : S ⊆ Icc 1 ⌊X⌋₊ :=
    fun n hn => mem_Icc.mpr ⟨(hs n hn).1,Nat.le_floor (hs n hn).2⟩
  have h := card_le_card hh
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hx)

theorem zero_count (u v : ℕ) {M U : ℝ} (hM : 0 ≤ M) (hU : 0 < U)
    (hu : 0 < u) (hv : U ≤ (v:ℝ)) (hc : u.Coprime v)
    (S : Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, 0 < p.1 ∧ (p.1:ℝ) ≤ 2*M ∧ D u v p.1 p.2 = 0) :
    (S.card:ℝ) ≤ 2*M/U^3 := by
  have hv' : 0 < v := by exact_mod_cast hU.trans_le hv
  let J := Icc 1 ⌊2*M/U^3⌋₊
  have h : S ⊆ J.image (fun k => (v^3*k,u^3*k)) := by
    rintro ⟨m,n⟩ hmn
    obtain ⟨hm,hb,hz⟩ := hs (m,n) hmn
    obtain ⟨k,hk,he,he'⟩ := zero_param hu hv' hc hm hz
    refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk,Nat.le_floor ?_⟩,Prod.ext he.symm he'.symm⟩
    rw [le_div_iff₀ (by positivity),mul_comm]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU.le hv 3)
      (Nat.cast_nonneg k)).trans ?_
    change m = v^3*k at he
    change (m:ℝ) ≤ 2*M at hb
    rw [he,Nat.cast_mul,Nat.cast_pow] at hb
    exact hb
  have hn := (card_le_card h).trans card_image_le
  simp only [J,Nat.card_Icc,Nat.add_sub_cancel] at hn
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))

theorem gcd_price {g t : ℕ} (hg : 0 < g) (ht : 0 < t)
    (S : Finset ℕ) {V : ℝ} (hv : 0 < V)
    (hs : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ 2*V) :
    (∑ s ∈ S, (Nat.gcd (s*g) t : ℝ)) ≤ g * (2*V) * (t.divisors.card:ℝ) := by
  have h (s : ℕ) : Nat.gcd (s*g) t ≤ g * Nat.gcd t s := by
    apply Nat.le_of_dvd (Nat.mul_pos hg (Nat.gcd_pos_of_pos_left _ ht))
    rw [← Nat.gcd_mul_left]
    refine Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left t g)) ?_
    rw [mul_comm g s]
    exact Nat.gcd_dvd_left _ _
  calc
    _ ≤ ∑ s ∈ S, (g:ℝ) * (Nat.gcd t s:ℝ) :=
      sum_le_sum fun s _ => by exact_mod_cast h s
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((ExtS.ell_sum_pos (L := ⌊2*V⌋₊) ht (fun s h' => ⟨(hs s h').1,Nat.le_floor (hs s h').2⟩)).trans
        (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _))) (by positivity)

#print axioms zero_param
#print axioms zero_count
#print axioms gcd_price
end PrimeGap37.PreCenter
end
