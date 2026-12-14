import Target168PreCenterCount
/-! rows §3, h=0, z≠0. Use the signed divisor estimate of ExtS
on actual nonzero z and on the off-diagonal differences m-n. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
variable {γ : ℕ}
set_option maxHeartbeats 1600000

def rt (γ : ℕ) (z : ℤ) : ℝ := Real.sqrt (Nat.gcd γ z.natAbs)

theorem rt_total (hp : 0 < γ) (Z : Finset ℤ) {B : ℝ} (hb : 0 ≤ B)
    (hz : ∀ z ∈ Z, z ≠ 0 ∧ (z.natAbs:ℝ) ≤ B) :
    (∑ z ∈ Z, rt γ z) ≤ 2*B*(γ.divisors.card:ℝ) := by
  have h (z : ℤ) : 1 ≤ (Nat.gcd γ z.natAbs : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_left z.natAbs hp
  refine (sum_le_sum (s:=Z) (fun z _ => show rt γ z ≤ (Nat.gcd γ z.natAbs:ℝ) from
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [h z]⟩))).trans ?_
  have h0 : ∀ z ∈ Z, z ≠ 0 ∧ |z| ≤ (⌊B⌋₊:ℤ) := by
    intro z h'
    refine ⟨(hz z h').1,?_⟩
    rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.le_floor (hz z h').2
  exact (ExtS.ell_sum hp h0).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.floor_le hb) (by norm_num)) (by positivity))

theorem rt_diff (hp : 0 < γ) (I : Finset ℕ) {M : ℝ} (hm : 0 ≤ M)
    (hi : ∀ m ∈ I, 0 < m ∧ (m:ℝ) ≤ 2*M) (m : ℕ) (hm' : m ∈ I) :
    (∑ n ∈ I.erase m, rt γ ((m:ℤ)-n)) ≤ 4*M*(γ.divisors.card:ℝ) := by
  let d := fun n : ℕ => (m:ℤ)-n
  have hd : Set.InjOn d (I.erase m) := by
    intro n _ k _ h
    simpa [d] using h
  rw [← sum_image (f:=rt γ) hd]
  have hs : ∀ z ∈ (I.erase m).image d, z ≠ 0 ∧ (z.natAbs:ℝ) ≤ 2*M := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨hne,hn⟩ := mem_erase.mp hn
    refine ⟨by unfold d; omega,?_⟩
    by_cases h : m ≤ n
    · exact le_trans (Nat.cast_le.mpr (show (d n).natAbs ≤ n by unfold d; omega)) (hi n hn).2
    · exact le_trans (Nat.cast_le.mpr (show (d n).natAbs ≤ m by unfold d; omega)) (hi m hm').2
  exact (rt_total hp _ (by positivity) hs).trans_eq (by ring)

def cell (γ : ℕ) (z : ℤ) (m n : ℕ) : ℝ :=
  if n=m then (γ:ℝ) else Real.sqrt γ * rt γ z * rt γ ((m:ℤ)-n)

theorem flat_row (hp : 0 < γ) (z : ℤ) (I : Finset ℕ) {M : ℝ} (hm : 0 ≤ M)
    (hi : ∀ m ∈ I, 0 < m ∧ (m:ℝ) ≤ 2*M) (m : ℕ) (hm' : m ∈ I) :
    (∑ n ∈ I, cell γ z m n) ≤
      γ + Real.sqrt γ * rt γ z * (4*M*(γ.divisors.card:ℝ)) := by
  rw [← add_sum_erase _ _ hm']
  refine add_le_add (le_of_eq (by simp [cell])) ?_
  refine le_trans (b:=Real.sqrt γ * rt γ z * ∑ n ∈ I.erase m, rt γ ((m:ℤ)-n))
    ?_ (mul_le_mul_of_nonneg_left (rt_diff hp I hm hi m hm') (by unfold rt; positivity))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun n hn => ite_eq_right (mem_erase.mp hn).1)

theorem flat_grid (hp : 0 < γ) (Z : Finset ℤ) (I : Finset ℕ)
    {B M : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ M)
    (hz : ∀ z ∈ Z, z ≠ 0 ∧ (z.natAbs:ℝ) ≤ B)
    (hi : ∀ m ∈ I, 0 < m ∧ (m:ℝ) ≤ 2*M) :
    (∑ z ∈ Z, ∑ m ∈ I, ∑ n ∈ I, cell γ z m n) ≤
      16*B*(γ.divisors.card:ℝ)^2*((γ:ℝ)*M + Real.sqrt γ*M^2) := by
  let T := (γ.divisors.card:ℝ)
  have ht : 1 ≤ T := by
    have h1 : 0 < γ.divisors.card := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩⟩
    unfold T
    exact_mod_cast Nat.succ_le_of_lt h1
  have h0 (z : ℤ) : 1 ≤ rt γ z := by
    unfold rt
    exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.gcd_pos_of_pos_left z.natAbs hp)
  have h1 (z : ℤ) (m : ℕ) (hm' : m ∈ I) :
      (∑ n ∈ I, cell γ z m n) ≤ rt γ z * ((γ:ℝ) + Real.sqrt γ * (4*M*T)) := by
    refine (flat_row hp z I hm hi m hm').trans ?_
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) (h0 z)) (by unfold T; exact le_of_eq (by ring))
  have h2 := PreCenter.card_cap I hi (by positivity)
  have h3 (z : ℤ) : (∑ m ∈ I, ∑ n ∈ I, cell γ z m n) ≤
      rt γ z * (2*M*((γ:ℝ) + Real.sqrt γ * (4*M*T))) := by
    refine (sum_le_sum (h1 z)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h2 (by unfold rt T; positivity)).trans_eq ?_
    ring
  refine (sum_le_sum (s:=Z) fun z _ => h3 z).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (rt_total hp Z hb hz) (by unfold T; positivity)).trans ?_
  change 2*B*T*(2*M*((γ:ℝ)+Real.sqrt γ*(4*M*T))) ≤ 16*B*T^2*_
  have ht' : 4*(γ:ℝ) ≤ 16*T*γ := by nlinarith [Nat.cast_nonneg (α:=ℝ) γ]
  nlinarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ B*T*M by unfold T; positivity)]

#print axioms rt_total
#print axioms rt_diff
#print axioms flat_row
#print axioms flat_grid
end PrimeGap37.PreHit
end
