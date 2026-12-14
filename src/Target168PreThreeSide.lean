import Target168PreThreeClip
import Target168PreRowsDirectBase
/-! Original tricolour smooth window. Peel the last smooth axis only
for the low-modulus BV bound, before taking any absolute values. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PreUX ExtU PreDirect PreU
open PeriodFront.Outer (shortSW supported)
set_option maxHeartbeats 2100000
variable {X R u v w n i j k : ℕ}

def twoAxis (R u v : ℕ) (f : ℕ → ℝ) :=
  conv (conv f (sample R u)) (sample R v)

theorem open_two {f : ℕ → ℝ} (hn : twoAxis R u v f n ≠ 0) :
    ∃ d a b, f d ≠ 0 ∧ 0 < d ∧ sample R u a ≠ 0 ∧ sample R v b ≠ 0 ∧ n = d*a*b := by
  unfold twoAxis conv at hn
  obtain ⟨t,ht,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h
  obtain ⟨d,hd,hd'⟩ := exists_ne_zero_of_sum_ne_zero hu
  exact ⟨d,t/d,n/t,(mul_ne_zero_iff.mp hd').1,Nat.pos_of_mem_divisors hd,
    (mul_ne_zero_iff.mp hd').2,hv,by rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,
      Nat.mul_div_cancel' (Nat.mem_divisors.mp ht).1]⟩

theorem locate (hR : 1 ≤ R) (h : sample R j n ≠ 0) : n ∈ axisSet R j :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨sample_pos hR h,Nat.le_floor (present hR h).2.le⟩,h⟩

theorem two_window (hR : 32 ≤ R) {f : ℕ → ℝ}
    (hl : ∀ d, 0 < d → f d ≠ 0 → liveLabel X R u v w d)
    (d : ℕ) (_ : 0 < d) (hd : twoAxis R u v f d ≠ 0)
    (t : ℕ) (_ : 0 < t) (ht : sample R w t ≠ 0) : d*t ≤ 3*X := by
  have hr : 1 ≤ R := by omega
  obtain ⟨p,a,b,hp,hp',ha,hb,rfl⟩ := open_two hd
  have hh := (mem_Icc.mp (slab_support hR hp' (hl p hp' hp)
    (locate hr ha) (locate hr hb) (locate hr ht))).2
  simpa only [mul_assoc] using hh

theorem two_sides (hR : 32 ≤ R) {f : ℕ → ℝ}
    (hl : ∀ d, 0 < d → f d ≠ 0 → liveLabel X R u v w d)
    (hn : twoAxis R u v f n ≠ 0) :
    (X:ℝ) ≤ 16*n*center R w ∧ (n:ℝ)*center R w ≤ 8*X := by
  have hr : 1 ≤ R := by omega
  obtain ⟨p,a,b,hp,hp',ha,hb,he⟩ := open_two hn
  have hc := hl p hp' hp
  obtain ⟨y,z,t,hy,hz,ht,h₁,_⟩ := hc
  have h₁' : (X:ℝ) ≤ (p:ℝ)*(y*z*t) := by exact_mod_cast h₁
  have hh := Nat.mul_pos (Nat.mul_pos hp' (sample_pos hr ha)) (sample_pos hr hb)
  have hh' := two_window hR hl n (he.symm ▸ hh) hn t (sample_pos hr ht) ht
  have h₂ : (n:ℝ)*t ≤ 3*X := by exact_mod_cast hh'
  refine ⟨?_,(mul_le_mul_of_nonneg_left (sample_size hr ht).1
    (Nat.cast_nonneg n)).trans (by linarith [Nat.cast_nonneg (α:=ℝ) X])⟩
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul (axis_ratio hR hy ha) (axis_ratio hR hz hb) (by positivity)
      (by positivity)) (sample_size hr ht).2 (by positivity) (by positivity)) (Nat.cast_nonneg p)
  have hw : 0 < center R w := pow_pos (zero_lt_one.trans (theta_range hr).1) _
  rw [he,Nat.cast_mul,Nat.cast_mul]
  linarith only [h₁',hm,show (0:ℝ) ≤ (p:ℝ)*a*b*center R w by positivity]

#print axioms open_two
#print axioms locate
#print axioms two_window
#print axioms two_sides
end PrimeGap37.PreThree
end
