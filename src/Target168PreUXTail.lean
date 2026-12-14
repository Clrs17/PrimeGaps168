import Target168PreUXPrime
import Target168PreUOrdered

/-! The exceptional term of Song–Yue 3.36 is paid on the SW scale
only, using the existing 186:9983 bound at K=B=0. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PeriodFront.Outer (supported shortSW)
variable {x R b c q a r : ℕ} {Z N : ℝ} {f : ℕ →₀ ℂ}

def residue (x R b c : ℕ) (Z : ℝ) := side (frozenAfter Z R b) R x c
def regular (x R b c : ℕ) (Z : ℝ) := (residue x R b c Z).filter (large x)
def smooth (x R b c : ℕ) (Z : ℝ) := (residue x R b c Z).filter (fun n => ¬large x n)

theorem residue_bound (n : ℕ) : ‖residue x R b c Z n‖ ≤ 1 := by
  rw [residue,side_val,Complex.norm_real,Real.norm_eq_abs,axis]
  unfold frozenAfter
  split_ifs <;> norm_num

theorem residue_split (x R b c : ℕ) (Z : ℝ) :
    residue x R b c Z = regular x R b c Z + smooth x R b c Z := by
  ext n
  simp only [regular,smooth,Finsupp.add_apply,Finsupp.filter_apply]
  split_ifs <;> simp_all

theorem support_valid {P : ℕ → Prop} [DecidablePred P] {l u w : ℝ} {k : ℕ}
    (hs : supported x N l u w k f) : supported x N l u w k (f.filter P) := by
  intro n hn
  rw [Finsupp.mem_support_iff,Finsupp.filter_apply] at hn
  rw [Finsupp.filter_apply]
  split at hn
  next hh => rw [ite_eq_left hh]; exact hs n (Finsupp.mem_support_iff.mpr hn)
  exact (hn rfl).elim

theorem full_norm_le (hq : 0 < q) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖fullDiscrepancy f q a‖ ≤ 2*(f.support.card:ℝ) := by
  have h (P : ℕ → Prop) [DecidablePred P] :
      ‖∑ n ∈ f.support, if P n then f n else 0‖ ≤ (f.support.card:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ f.support, (1:ℝ) := sum_le_sum (fun n _ => by
        split; exact hf n; simp)
      _ = _ := by simp
  have hφ : 1 ≤ ‖(q.totient:ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast Nat.totient_pos.mpr hq
  rw [fullDiscrepancy,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (h (fun n => n%q=a%q)) ?_)
  rw [norm_div]
  exact (div_le_self (norm_nonneg _) hφ).trans (h (fun n => n.Coprime q))

theorem smooth_sw (A : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ (N : ℝ), (x:ℝ)^((1:ℝ)/8) ≤ N → N ≤ (x:ℝ)^2 →
      ∀ (R b c : ℕ) (Z : ℝ), supported x N (1/2) 4 1 3 (residue x R b c Z) →
      shortSW x N A 2 1 (smooth x R b c Z) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_exceptional_divisor_mass_le 0 A 0 2 (1/8) 4 (by norm_num) (by norm_num)),
    eventually_gt_atTop 1] with x hx h1
  intro N hl hu R b c Z hs q r a hq hr _
  have hx0 : 0 < Real.log x := Real.log_pos (by exact_mod_cast h1)
  have hN := (Real.rpow_nonneg (Nat.cast_nonneg x) ((1:ℝ)/8)).trans hl
  let g := (smooth x R b c Z).filter fun n => n.Coprime r
  have he := hx N hl (by simpa using hu)
  rw [Real.rpow_zero,one_mul] at he
  have hc : (g.support.card:ℝ) ≤ N * Real.log x ^ (-A) := by
    simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one] at he
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) he
    intro n hn
    rw [Finsupp.mem_support_iff] at hn
    simp only [g,smooth,Finsupp.filter_apply] at hn
    split_ifs at hn with h h' <;> try exact (hn rfl).elim
    have hm := Finsupp.mem_support_iff.mpr hn
    have h0 : 0 < n := (mem_Icc.mp (mem_filter.mp (side_support hm)).1).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h0,Nat.le_floor (hs n hm).2.1⟩,Or.inl
      (Nat.mem_factoredNumbers_of_primeFactors_subset h0.ne' ?_)⟩
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (le_of_not_gt (fun hy => h' ⟨p,hp,hy⟩)),
      Nat.prime_of_mem_primeFactors hp⟩
  have hτ : (1:ℝ) ≤ (q*r).divisors.card := by
    exact_mod_cast (show 1 ≤ (q*r).divisors.card from
      card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(Nat.mul_pos hq hr).ne'⟩⟩)
  refine (full_norm_le (f:=g) hq ?_).trans ((mul_le_mul_of_nonneg_left hc
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  swap
  · rw [Real.rpow_neg hx0.le,pow_one,←div_eq_mul_inv,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) hτ) hN) (by positivity)
  intro n
  simp only [g,smooth,Finsupp.filter_apply]
  split_ifs <;> first | exact residue_bound n | simp

#print axioms residue_split
#print axioms full_norm_le
#print axioms smooth_sw
end PrimeGap37.PreUX
