import Target168PreThreeFibre
import Target168PreRowsConv
/-! The signed three-axis sum of the original unhit labels equals a
single Dirichlet convolution on all naturals, including the empty
coefficient at zero. No replacement of the short fibre by absolute
values, and no removal of non-squarefree products. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreThree
open PreUX
set_option maxHeartbeats 1500000
variable {R n m : ℕ}

def fibreWeight (D : Finset ShortTag) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ z ∈ tagsAt D n, c * sign3 z

theorem fibre_bound (D : Finset ShortTag) (c : ℝ) (hn : 0 < n)
    (hp : ∀ z ∈ D, ∀ p ∈ z.1, p.Prime) :
    |fibreWeight D c n| ≤ |c| * tau n ^ 3 := by
  have he : shortAlpha D c ⟨n,hn⟩ = (fibreWeight D c n:ℂ) := by
    rw [fibreWeight,Complex.ofReal_sum]
    rfl
  have h := alpha_bound D c ⟨n,hn⟩ hp
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

def spike (d : ℕ) (a : ℝ) (n : ℕ) : ℝ := if n=d then a else 0

theorem conv_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ℕ → ℝ) :
    conv (fun n => ∑ i ∈ s, f i n) g = (fun n => ∑ i ∈ s, conv (f i) g n) := by
  funext d
  simp only [conv,sum_mul]
  rw [sum_comm]

theorem spike_conv (hn : 0 < n) (hm : 0 < m) (a b : ℝ) :
    conv (spike n a) (spike m b) = spike (n*m) (a*b) := by
  funext d
  unfold conv spike
  simp only [ite_mul,zero_mul]
  rw [sum_ite_eq' d.divisors n,mul_ite,mul_zero]
  by_cases hd : d = n*m
  · subst d
    rw [ite_eq_left (Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(Nat.mul_pos hn hm).ne'⟩),
      Nat.mul_div_cancel_left _ hn,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right hd]
  split
  next h =>
    exact ite_eq_right (fun h' => hd ((Nat.mul_div_cancel' (Nat.mem_divisors.mp h).1).symm.trans
      (congrArg (n * ·) h')))
  rfl

theorem sample_spikes (hR : 1 ≤ R) (j : ℕ) :
    sample R j = fun d => ∑ a ∈ axisSet R j, spike a (sample R j a) d := by
  funext d
  simp only [spike,sum_ite_eq]
  split
  · rfl
  next hd =>
    by_contra h
    exact hd (mem_filter.mpr ⟨mem_Icc.mpr ⟨sample_pos hR h,Nat.le_floor (present hR h).2.le⟩,h⟩)

theorem spike_axis (hR : 1 ≤ R) (hn : 0 < n) (a : ℝ) (j : ℕ) :
    conv (spike n a) (sample R j) =
      fun d => ∑ u ∈ axisSet R j, spike (n*u) (a * sample R j u) d := by
  conv_lhs => rw [conv_comm,sample_spikes hR j,conv_sum_left]
  funext d
  refine sum_congr rfl fun u hu => ?_
  rw [conv_comm,spike_conv hn (mem_Icc.mp (mem_filter.mp hu).1).1]

theorem signedCube_conv (hR : 1 ≤ R) (u v w : ℕ) (D : Finset ShortTag) (c : ℝ)
    (hD : ∀ z ∈ D, 0 < shortN z) :
    signedCube R u v w D c =
      conv (conv (conv (fibreWeight D c) (sample R u)) (sample R v)) (sample R w) := by
  have hw : fibreWeight D c = fun d => ∑ z ∈ D, spike (shortN z) (c * sign3 z) d := by
    funext d
    rw [fibreWeight,tagsAt,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : shortN z = d
    · rw [h,spike,ite_eq_left rfl]
    rw [spike,ite_eq_right h,ite_eq_right (Ne.symm h)]
  rw [hw,conv_sum_left,conv_sum_left,conv_sum_left]
  funext d
  unfold signedCube
  refine sum_congr rfl fun z hz => ?_
  have hp := hD z hz
  rw [spike_axis hR hp,conv_sum_left,conv_sum_left,cube,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have ha' := Nat.mul_pos hp (mem_Icc.mp (mem_filter.mp ha).1).1
  rw [spike_axis hR ha',conv_sum_left,mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' := Nat.mul_pos ha' (mem_Icc.mp (mem_filter.mp hb).1).1
  rw [spike_axis hR hb',mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [spike,mul_ite,mul_zero,mul_assoc]

#print axioms fibre_bound
#print axioms conv_sum_left
#print axioms spike_conv
#print axioms sample_spikes
#print axioms spike_axis
#print axioms signedCube_conv
end PrimeGap37.PreThree
end
