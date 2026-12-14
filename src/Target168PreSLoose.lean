import Target168PreSMidPrice

/-! rough_inverse §§3–6. The unhit term retains the original marked
prime, the full slotMark reciprocal, and every Möbius divisor. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreTag
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open RoughLabel (a lam zeta I)
open ExtT
open RoughSchedule (read)
variable {k x R m j l : ℕ}

def core (k x R m : ℕ) := ∑ b ∈ tags k x R, loose k x R b m

theorem core_conv (k x R m : ℕ) :
    looseColumn k x R m = conv (core k x R) (fun _ => 1) m := by
  simp only [looseColumn,conv,core,mul_one]
  exact sum_comm

theorem core_formula (k x R m : ℕ) : core k x R m =
    ∑ p ∈ marks k x, if p ∣ m then
      freeCoeff (tagHead k x R (bin R p)) ((x:ℝ)^lam k) ((x:ℝ)^a k) (m/p) else 0 := by
  have hmap : ∀ p ∈ marks k x, bin R p ∈ tags k x R := fun _ h => mem_image_of_mem _ h
  conv_rhs => rw [←sum_fiberwise_of_maps_to hmap]
  unfold core loose attachP
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ hp => by rw [(mem_filter.mp hp).2]

theorem core_bound (hk : k < 18) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, 1 < x → ∀ R m, 0 < m →
      |core k x R m| ≤ C * PreUX.tau m ^ 2 := by
  obtain ⟨C,hc,h⟩ := slot_cap hk
  refine ⟨C,hc,fun x hx R n hn => ?_⟩
  rw [core_formula,←sum_filter]
  have hs : (marks k x).filter (fun p => p ∣ n) ⊆ n.divisors := fun _ h =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hn.ne'⟩
  have h' (p : ℕ) (hp : p ∈ (marks k x).filter (fun p => p ∣ n)) :
      |freeCoeff (tagHead k x R (bin R p)) ((x:ℝ)^lam k) ((x:ℝ)^a k) (n/p)| ≤
        C*PreUX.tau n := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have h3 := Nat.div_dvd_of_dvd h2
    exact (PreX.coeff_bound _ hc.le (h x hx _ (prime_weights hx hk h1 R).2) _ _
      (Nat.pos_of_dvd_of_pos h3 hn)).trans (mul_le_mul_of_nonneg_left (tau_mono hn h3) hc.le)
  refine (bound_by_card _ _ h').trans ?_
  rw [show C*PreUX.tau n ^ 2 = PreUX.tau n * (C*PreUX.tau n) by ring]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
    (mul_nonneg hc.le (Nat.cast_nonneg _))

theorem core_length (hx : 1 < x) (h : core k x R m ≠ 0) :
    (m:ℝ) < (x:ℝ)^(1-I k-0.00002) := by
  rw [core_formula,←sum_filter] at h
  obtain ⟨p,hp,hf⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1,hd⟩ := mem_filter.mp hp
  obtain ⟨_,hpr,_,hz⟩ := mem_filter.mp h1
  have h2 : ((m/p:ℕ):ℝ) < (x:ℝ)^a k := lt_of_not_ge fun hu =>
    hf (PreX.coeff_zero _ _ _ hu)
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have h3 := (Real.logb_lt_iff_lt_rpow hx1
    (by exact_mod_cast hpr.pos : (0:ℝ) < p)).mp hz
  rw [show (1-I k-0.00002) = zeta k + a k by unfold zeta; ring,
    Real.rpow_add (zero_lt_one.trans hx1)]
  calc
    (m:ℝ) = (p:ℝ)*(m/p:ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
    _ < _ := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h3.le h2 (Nat.cast_nonneg _)
      (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _)

theorem quotient_length (hx : 1 < x) (hm : 0 < m) (h : core k x R m ≠ 0) :
    (x:ℝ)^(I k + 0.00002) < (x:ℝ)/m := by
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hx0 := zero_lt_one.trans hx1
  rw [lt_div_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)]
  refine (mul_lt_mul_of_pos_left (core_length hx h) (Real.rpow_pos_of_pos hx0 _)).trans_eq ?_
  rw [←Real.rpow_add hx0,show I k + 0.00002 + (1-I k-0.00002) = 1 by ring,Real.rpow_one]

theorem free_parameters {y : ℝ} (hk : k < 18) (hl : 0.499986 ≤ y)
    (hg : MicroGap (read (RoughSchedule.grid[k]!).1) y) :
    0 < b1Omega y ∧ 0 < b1Delta (read (RoughSchedule.grid[k]!).1) y ∧
    0 < b1I (I k) ∧ b1I (I k) < 1/2 ∧
    1/4+7*b1Omega y+2*b1Delta (read (RoughSchedule.grid[k]!).1) y+0.0001445 <
      b1I (I k) ∧ a k + b1Theta y + 0.005 < 1 := by
  have ho := RoughLabel.index_valid hk
  have hy := sub_nonneg.mp hg.nonneg
  have ht : b1T y ≤ max 0.500001 (y+0.000004) := by unfold b1T micro; norm_num
  have hd := lossD_upper (read (RoughSchedule.grid[k]!).1) y
  have hp := lossD_nonneg _ _ hg
  obtain ⟨_,hs,hi⟩ := RoughSchedule.smooth (d:=lossD (read (RoughSchedule.grid[k]!).1) y)
    ho hl hy ht (by norm_num [micro] at hd ⊢; exact hd)
  have hmax : b1T y ≤ read (RoughSchedule.grid[k]!).1+0.000004 := by
    refine ht.trans (max_le ?_ ?_)
    · linarith [ho.1]
    linarith
  have hb : 0.500001 ≤ b1T y := le_max_left _ _
  unfold RoughLabel.I a b1Omega b1Delta b1I b1Theta micro
  have h0 := ho.2.1
  have h1 := ho.2.2.2.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

#print axioms core_conv
#print axioms core_formula
#print axioms core_bound
#print axioms core_length
#print axioms quotient_length
#print axioms free_parameters
end PrimeGap37.PreTag
end
