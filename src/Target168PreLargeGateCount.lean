import Target168PreUnitClass
/-! rough_inverse §4. Keep the original D test. For a large marker
d, freeze only the small complementary integer e in the counting proof.
No endpoint or comparison in the coefficient is moved to e. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open Helmert GateAuditFrozen RoughChoice UnifiedError
set_option maxHeartbeats 1600000

variable {x q a : ℕ} {Y δ : ℝ}

theorem gate_class (hq : 0 < q) (ha : a.Coprime q) (hy : 0 < Y) (hd : 0 ≤ δ)
    (M : Finset ℕ) (hm : ∀ d ∈ M, |(d:ℝ)-Y| ≤ δ*Y) (e : ℕ) :
    ((M.filter (fun d => Nat.ModEq q (e*d) a)).card:ℝ) ≤ 2*δ*Y/q+1 := by
  let U := M.filter (fun d => Nat.ModEq q (e*d) a)
  change (U.card:ℝ) ≤ _
  by_cases hn : U.Nonempty
  · obtain ⟨d,hd'⟩ := hn
    have hu := (mem_filter.mp hd').2
    have hc : Nat.Coprime (e*d) q := by
      rw [Nat.coprime_iff_gcd_eq_one,hu.gcd_eq]; exact ha.gcd_eq_one
    have hq' := ((Nat.coprime_mul_iff_left.mp hc).1).symm
    refine span_count U (b:=d) hq (by positivity) ?_ ?_
    · intro n hn m hm'
      have h1 := (abs_le.mp (hm n (mem_filter.mp hn).1)).2
      have h2 := (abs_le.mp (hm m (mem_filter.mp hm').1)).1
      linarith
    exact fun n hn => Nat.ModEq.cancel_left_of_coprime hq'.gcd_eq_one
      (((mem_filter.mp hn).2).trans hu.symm)
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  positivity

theorem gate_count (hq : 0 < q) (ha : a.Coprime q) (hy : 0 < Y) (hd : 0 ≤ δ)
    (hd' : δ ≤ 1/2) (S M : Finset ℕ) (hs : S ⊆ Icc 1 (3*x))
    (hm : ∀ d ∈ M, |(d:ℝ)-Y| ≤ δ*Y) (hh : ∀ n ∈ S, ∃ d ∈ M, d ∣ n) :
    residueSum S (fun _ => (1:ℝ)) q a ≤ 6*x/Y*(2*δ*Y/q+1) := by
  let E := Icc 1 ⌊6*(x:ℝ)/Y⌋₊
  let B := fun e : ℕ => (M.filter fun d => Nat.ModEq q (e*d) a).image (fun d => e*d)
  have he : (E.card:ℝ) ≤ 6*x/Y := by
    unfold E
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hsub : S.filter (fun n => Nat.ModEq q n a) ⊆ E.biUnion B := by
    intro n hn
    obtain ⟨hn',hc⟩ := mem_filter.mp hn
    obtain ⟨d,hdm,e,heq⟩ := hh n hn'
    rw [mul_comm] at heq
    have hl := mem_Icc.mp (hs hn')
    have hp : 0 < e := Nat.pos_of_dvd_of_pos (by rw [heq]; exact dvd_mul_right _ _) hl.1
    have hul : (e:ℝ)*d ≤ 3*x := by exact_mod_cast (heq.symm.le.trans hl.2)
    have hlow : Y ≤ 2*(d:ℝ) := by
      nlinarith [(abs_le.mp (hm d hdm)).1]
    have hcap : (e:ℝ) ≤ 6*x/Y := (le_div_iff₀ hy).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α:=ℝ) e)])
    refine mem_biUnion.mpr ⟨e,mem_Icc.mpr ⟨hp,Nat.le_floor hcap⟩,
      mem_image.mpr ⟨d,mem_filter.mpr ⟨hdm,?_⟩,heq.symm⟩⟩
    rwa [← heq]
  rw [residueSum,sum_const,nsmul_eq_mul,mul_one]
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun e _ => (Nat.cast_le.mpr (card_image_le (s:=M.filter
    (fun d => Nat.ModEq q (e*d) a)) (f:=fun d => e*d))).trans
    (gate_class hq ha hy hd M hm e))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right he (by positivity)

#print axioms gate_class
#print axioms gate_count

end PrimeGap37.PreX
end
