import Target168PreDirection
/-! target168_periodfront_rows §3, h=0 and z≠0. Fixed u,u',s,c0,c0',z.
The line variable j is the quotient of v by A₁. Its initial point on the
second leg may be negative. Bound an entire positive square before expanding. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
set_option maxHeartbeats 1600000
variable {a b γ : ℕ}

theorem line_residue (hc : Nat.Coprime a b) {v w r s : ℕ}
    (h : (b:ℤ)*v - (a:ℤ)*w = (b:ℤ)*r - (a:ℤ)*s) :
    v%a = r%a := by
  have hd : Nat.ModEq a (b*v) (b*r) := by
    rw [Nat.modEq_iff_dvd, Nat.cast_mul,Nat.cast_mul]
    exact ⟨(s:ℤ)-w,by linarith⟩
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hd

theorem line_param (ha : 0 < a) (hc : Nat.Coprime a b) {v w r s : ℕ}
    (h : (b:ℤ)*v - (a:ℤ)*w = (b:ℤ)*r - (a:ℤ)*s) :
    v = r%a + a*(v/a) ∧ (w:ℤ) = ((s:ℤ) - b*(r/a:ℕ)) + (b:ℤ)*(v/a:ℕ) := by
  have h1 : v = r%a + a*(v/a) := by rw [← line_residue hc h,Nat.mod_add_div]
  refine ⟨h1,?_⟩
  have h2 : (v:ℤ) = (r%a:ℕ) + (a:ℤ)*(v/a:ℕ) := by exact_mod_cast h1
  have h3 : (r:ℤ) = (r%a:ℕ) + (a:ℤ)*(r/a:ℕ) := by exact_mod_cast (Nat.mod_add_div r a).symm
  apply mul_left_cancel₀ (show (a:ℤ) ≠ 0 by positivity)
  linear_combination (b:ℤ)*h2 - (b:ℤ)*h3 - h

theorem period_index (hp : 0 < γ) (ha : 0 < a) {v : ℕ} (hv : v ≤ 4*(γ*a)) :
    v/a/γ ∈ range 5 ∧ v/a%γ ∈ range γ := by
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),mem_range.mpr (Nat.mod_lt _ hp)⟩
  rw [Nat.div_div_eq_div_mul]
  have h := Nat.div_le_div_right (c:=a*γ) hv
  rwa [Nat.mul_comm γ a,Nat.mul_div_cancel _ (Nat.mul_pos ha hp)] at h

theorem line_extend (hp : 0 < γ) (ha : 0 < a) (hc : Nat.Coprime a b)
    (S : Finset (ℕ × ℕ)) (r s : ℕ) (L : ℤ → ℤ → ℝ)
    (hL : ∀ i j, 0 ≤ L i j)
    (hperiod : ∀ i j : ℤ, ∀ k : ℕ,
      L (i + (γ*a:ℕ)*(k:ℤ)) (j + (γ*b:ℕ)*(k:ℤ)) = L i j)
    (hs : ∀ p ∈ S, p.1 ≤ 4*(γ*a) ∧
      (b:ℤ)*p.1 - (a:ℤ)*p.2 = (b:ℤ)*r - (a:ℤ)*s) :
    (∑ p ∈ S, L p.1 p.2) ≤ 5 * ∑ j ∈ range γ,
      L ((r%a:ℕ) + (a:ℤ)*j) (((s:ℤ) - (b:ℤ)*(r/a:ℕ)) + (b:ℤ)*j) := by
  let J := range 5 ×ˢ range γ
  let F := fun y : ℕ × ℕ => L ((r%a:ℕ) + (a:ℤ)*y.2)
    (((s:ℤ) - (b:ℤ)*(r/a:ℕ)) + (b:ℤ)*y.2)
  let f := fun p : ℕ × ℕ => (p.1/a/γ,p.1/a%γ)
  have hin : Set.MapsTo f S J := fun p h => mem_product.mpr (period_index hp ha (hs p h).1)
  have inj : Set.InjOn f S := by
    intro p hp' q hq he
    have hq1 : p.1/a/γ = q.1/a/γ := congrArg Prod.fst he
    have hq2 : p.1/a%γ = q.1/a%γ := congrArg Prod.snd he
    have h3 : p.1/a=q.1/a := by
      rw [← Nat.div_add_mod (p.1/a) γ,hq1,hq2,Nat.div_add_mod]
    obtain ⟨hv,hw⟩ := line_param ha hc (hs p hp').2
    obtain ⟨hV,hW⟩ := line_param ha hc (hs q hq).2
    rw [h3] at hv hw
    exact Prod.ext (hv.trans hV.symm) (Int.ofNat_inj.mp (hw.trans hW.symm))
  calc
    _ = ∑ y ∈ S.image f, F y := by
      rw [sum_image inj]
      refine sum_congr rfl fun p hp' => ?_
      obtain ⟨hv,hw⟩ := line_param ha hc (hs p hp').2
      have h1 : (p.1:ℤ) = (r%a:ℕ) + (a:ℤ)*(p.1/a:ℕ) := by exact_mod_cast hv
      have h2 : ((p.1/a:ℕ):ℤ) = (p.1/a%γ:ℕ) + (γ:ℤ)*(p.1/a/γ:ℕ) := by
        exact_mod_cast (Nat.mod_add_div (p.1/a) γ).symm
      dsimp only [F,f]
      conv_rhs => rw [← hperiod _ _ (p.1/a/γ)]
      congr 1
      · simp only [Nat.cast_mul]
        linear_combination h1 + (a:ℤ)*h2
      · simp only [Nat.cast_mul]
        linear_combination hw + (b:ℤ)*h2
    _ ≤ ∑ y ∈ J, F y := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hin)
        (fun _ _ _ => hL _ _)
    _ = _ := by rw [sum_product]; simp only [F,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]

#print axioms line_residue
#print axioms line_param
#print axioms line_extend
end PrimeGap37.PreHit
end
