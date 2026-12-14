import Target168PeriodFrontActual

/-! target168_periodfront_bilinear.md §2.  The common dyadic lengths refer to
the integers after all tiny primes have moved to r.  The old third divisor
remains a divisor of the enlarged integer. -/
noncomputable section
namespace PrimeGap37.PeriodFront.Bilinear
open SAudit

variable {x m n r q z y w j D R Q V U : ℕ} {γ : ℝ} {dual : Bool}

theorem logAt_mul (x : ℕ) (hm : 0 < m) (hn : 0<n) :
    logAt x (m*n) = logAt x m+logAt x n := by
  unfold logAt
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hm.ne')
    (Nat.cast_ne_zero.mpr hn.ne'),add_div]

theorem logAt_mono (hx : 1<x) (hm : 0 < m) (hn : m≤n) :
    logAt x m ≤ logAt x n := by
  rcases hn.eq_or_lt with rfl|h
  · exact le_rfl
  · exact ((logAt_lt hx hm (hm.trans h)).mpr h).le

theorem logAt_nonneg (hx : 1<x) (hm : 0 < m) : 0 ≤ logAt x m := by
  simpa only [logAt,Nat.cast_one,Real.log_one,zero_div] using
    (logAt_mono (m:=1) hx Nat.one_pos hm)

theorem dyadic (hx : 1<x) (h₂ : logAt x 2 ≤ drift)
    (hl : 0 < m) (hn : m≤n ∧ n<2*m) :
    logAt x m ≤ logAt x n ∧ logAt x n ≤ logAt x m+drift := by
  have hh := logAt_mono hx (hl.trans_le hn.1) hn.2.le
  rw [logAt_mul x (by decide) hl] at hh
  exact ⟨logAt_mono hx hl hn.1,by linarith only [hh,h₂]⟩

/-- Here z is the factor moved from q to r, and j is the part of the
prescribed factor moving with it.  Use v₀ = j*w. -/
theorem integer_box (hx : 1<x) (h₂ : logAt x 2 ≤ drift)
    (hr : 0<r) (hy : 0<y) (hw : 0<w) (hj : 0<j) (hz : 0<z)
    (hjz : j∣z) (hzs : logAt x z ≤ drift)
    (hR : 0<R) (hQ : 0<Q) (hV : 0<V) (hU : 0<U)
    (br : R≤r*z ∧ r*z<2*R) (bq : Q≤y ∧ y<2*Q)
    (bv : V≤w ∧ w<2*V) (bd : U≤D ∧ D<2*U)
    (γ : ℝ) (dual : Bool) :
    Box (logAt x (r*(z*y))) (γ-logAt x r) (Joint dual (logAt x (j*w)))
      (logAt x D) (logAt x (R*Q)) (γ-logAt x R) (Joint dual (logAt x V)) (logAt x U) := by
  obtain ⟨hr1,hr2⟩ := dyadic hx h₂ hR br
  obtain ⟨hq1,hq2⟩ := dyadic hx h₂ hQ bq
  obtain ⟨hv1,hv2⟩ := dyadic hx h₂ hV bv
  obtain ⟨hd1,hd2⟩ := dyadic hx h₂ hU bd
  have hj1 := logAt_nonneg hx hj
  have hj2 := (logAt_mono hx hj (Nat.le_of_dvd hz hjz)).trans hzs
  have hz1 := logAt_nonneg hx hz
  rw [logAt_mul x hr hz] at hr1 hr2
  rw [logAt_mul x hr (mul_pos hz hy),logAt_mul x hz hy,logAt_mul x hR hQ,logAt_mul x hj hw]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_,abs_le.mpr ⟨?_,?_⟩,logAt_nonneg hx hU⟩
  all_goals try linarith only [hr1,hr2,hq1,hq2,hzs,hz1,hd1,hd2]
  cases dual <;> simp only [Joint,Bool.false_eq_true,ite_false,ite_true,abs_le]
  all_goals constructor <;> linarith only [hv1,hv2,hj1,hj2]

theorem moving_piece (hq : Squarefree q) (hv : m∣q) (hz : z∣q) (hd : D∣r) :
    D∣r*z ∧ (m/m.gcd z)∣(q/z) ∧ (m/m.gcd z).Coprime z := by
  have hm : Squarefree m := hq.squarefree_of_dvd hv
  have hm0 : m ≠ 0 := hm.ne_zero
  have hc : (q/z).Coprime z := Nat.coprime_of_squarefree_mul
    (by rwa [Nat.div_mul_cancel hz])
  have h1 : m∣ (q/z)*z := by rwa [Nat.div_mul_cancel hz]
  have he : m/m.gcd z ∣ q/z := by
    have hg := Nat.gcd_pos_of_pos_left z (Nat.pos_of_ne_zero hm0)
    have hp := Nat.coprime_div_gcd_div_gcd hg
    refine hp.dvd_of_dvd_mul_right ?_
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m z),←mul_assoc,
      mul_comm (m.gcd z) (q/z),mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right m z)]
    exact h1
  exact ⟨dvd_mul_of_dvd_left hd z,he,hc.of_dvd_left he⟩

#print axioms logAt_mul
#print axioms logAt_mono
#print axioms logAt_nonneg
#print axioms dyadic
#print axioms integer_box
#print axioms moving_piece
end PrimeGap37.PeriodFront.Bilinear


