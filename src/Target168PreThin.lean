import Target168PreSmallMarks
/-! Last solution §5. Pay all gate layers once, allowing overlap.
The comparisons for two last primes include the equal-prime case. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
set_option maxHeartbeats 1300000

theorem layer_count (S : Finset ℕ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ d ∈ S, a ≤ d ∧ (d:ℝ) ≤ b) :
    (S.card:ℝ) ≤ b-a+1 := by
  by_cases hn : S.Nonempty
  · let m := S.min' hn
    have h1 : (m:ℝ) ≤ b := (h _ (min'_mem S hn)).2
    have h2 : a ≤ (m:ℝ) := (h _ (min'_mem S hn)).1
    have h3 : S ⊆ Icc m ⌊b⌋₊ :=
      fun d hd => mem_Icc.mpr ⟨min'_le S _ hd,Nat.le_floor (h d hd).2⟩
    have h4 := card_le_card h3
    rw [Nat.card_Icc] at h4
    have h5 : m ≤ ⌊b⌋₊ := Nat.le_floor h1
    have h6 : (S.card:ℝ)+m ≤ (⌊b⌋₊:ℝ)+1 := by
      exact_mod_cast (show S.card+m ≤ ⌊b⌋₊+1 by omega)
    linarith [Nat.floor_le (show 0 ≤ b from (Nat.cast_nonneg m).trans h1)]
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    linarith

theorem band_sum (S : Finset ℕ) {Y δ : ℝ} (hy : 0 < Y) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (h : ∀ d ∈ S, |(d:ℝ)-Y| ≤ δ*Y) : harmonic S ≤ 4*δ+2/Y := by
  have h1 := layer_count S (show Y-δ*Y ≤ Y+δ*Y by nlinarith)
    (fun d hh => by constructor <;> linarith [(abs_le.mp (h d hh)).1,(abs_le.mp (h d hh)).2])
  refine le_trans (b:=∑ _d ∈ S, 2/Y) ?_ ?_
  · refine sum_le_sum fun d hh => ?_
    have hb : Y ≤ 2*(d:ℝ) := by nlinarith [(abs_le.mp (h d hh)).1]
    rw [div_le_div_iff₀ (by linarith : 0 < (d:ℝ)) hy]
    linarith
  · rw [sum_const,nsmul_eq_mul]
    field_simp
    linarith

theorem union_sum {ι : Type*} (T : Finset ι) (S : ι → Finset ℕ) :
    harmonic (T.biUnion S) ≤ ∑ i ∈ T, harmonic (S i) := by
  let J := T.sigma S
  let f : (Σ _i : ι, ℕ) → ℕ := fun y => y.2
  have h : T.biUnion S = J.image f := by
    ext d
    constructor
    · intro hd
      obtain ⟨i,hi,hd⟩ := mem_biUnion.mp hd
      exact mem_image.mpr ⟨⟨i,d⟩,mem_sigma.mpr ⟨hi,hd⟩,rfl⟩
    · intro hd
      obtain ⟨⟨i,n⟩,hy,rfl⟩ := mem_image.mp hd
      exact mem_biUnion.mpr ⟨i,(mem_sigma.mp hy).1,(mem_sigma.mp hy).2⟩
  rw [h,harmonic]
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans_eq ?_
  rw [sum_sigma]
  rfl

theorem coarse_sum {ι : Type*} (T : Finset ι) (S : ι → Finset ℕ) (Y : ι → ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hy : ∀ i ∈ T, 0 < Y i ∧ 1 ≤ δ*Y i)
    (h : ∀ i ∈ T, ∀ d ∈ S i, |(d:ℝ)-Y i| ≤ δ*Y i) :
    harmonic (T.biUnion S) ≤ T.card*(6*δ) := by
  refine (union_sum T S).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => (band_sum (S i) (hy i hi).1 hd hd' (h i hi)).trans ?_
  have h1 : 2/Y i ≤ 2*δ := (div_le_iff₀ (hy i hi).1).mpr (by linarith [(hy i hi).2])
  linarith

theorem pair_sum (P : Finset ℕ) (S : ℕ → Finset ℕ) {x : ℕ} {δ B : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hb : 0 < B)
    (hp : ∀ p ∈ P, B ≤ p ∧ p ≤ x) (h : ∀ p ∈ P, ∀ d ∈ S p, |(d:ℝ)-p| ≤ δ*p) :
    harmonic (P.biUnion fun p => (S p).image (p*·)) ≤
      (1+Real.log x)*(4*δ+2/B) := by
  have h0 (p : ℕ) (hh : p ∈ P) := hb.trans_le (hp p hh).1
  have hx : P ⊆ Icc 1 x := fun p hh =>
    mem_Icc.mpr ⟨Nat.cast_pos.mp (h0 p hh),(hp p hh).2⟩
  have hharm : harmonic P ≤ 1+Real.log x := by
    refine (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => by positivity)).trans ?_
    simpa using PrimeGap186.sum_card_divisors_pow_div_le_log_pow 0 x
  refine (union_sum P (fun p => (S p).image (p*·))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hharm (by positivity : 0 ≤ 4*δ+2/B))
  rw [harmonic,sum_mul]
  refine sum_le_sum fun p hh => ?_
  have hi := Nat.cast_pos.mp (h0 p hh)
  rw [harmonic,sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hi he)]
  have ha := (band_sum (S p) (h0 p hh) hd hd' (h p hh)).trans
    (add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hb (hp p hh).1) _)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1/(p:ℝ)))
  rw [harmonic,mul_sum]
  exact sum_congr rfl fun d _ => by rw [Nat.cast_mul]; ring

#print axioms layer_count
#print axioms band_sum
#print axioms union_sum
#print axioms coarse_sum
#print axioms pair_sum
end PrimeGap37.PreX
end
