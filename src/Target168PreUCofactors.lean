import Target168PreUSlots

/-! Source: target168_periodfront_b1.md §4, 186:47879.
A fixed divisor bound on the labelled cofactor fibres suffices to pay
for all slots and their (p,d)>1 exclusions. Fibre sizes are not counted
again when invoking SW. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreU
open ExtU (Slot)
variable {τ : Type*}

theorem exclusion_le_tau (S : Slot) :
    1+((exclusions S).card:ℝ) ≤ (S.d.divisors.card:ℝ) := by
  have h : insert 1 (exclusions S) ⊆ S.d.divisors := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact Nat.one_mem_divisors.mpr S.d_pos.ne'
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2.2,S.d_pos.ne'⟩
  have h1 : 1 ∉ exclusions S := fun h => (mem_filter.mp h).2.1.ne_one rfl
  have hh := card_le_card h
  rw [card_insert_of_notMem h1,add_comm] at hh
  exact_mod_cast hh

set_option maxHeartbeats 650000 in
theorem cofactor_budget {x : ℕ} (hx : 1 ≤ Real.log x)
    (I : Finset τ) (S : τ → Slot) (c : τ → ℂ) (A : ℝ) (k : ℕ) (hA : 0≤A)
    (hd : ∀ j ∈ I, (S j).d ≤ x^3)
    (hf : ∀ d : ℕ, d ∈ Icc 1 (x^3) →
      (∑ j ∈ I with (S j).d = d, ‖c j‖) ≤ A*(d.divisors.card:ℝ)^k*(Real.log x)^k) :
    (∑ j ∈ I, ‖c j‖ * ((1+((exclusions (S j)).card:ℝ))/((S j).d:ℝ))) ≤
      A*4^(2^(k+1)) * (Real.log x)^((k+2^(k+1):ℕ):ℝ) := by
  have hx0 := zero_le_one.trans hx
  have hmap : ∀ j ∈ I, (S j).d ∈ Icc 1 (x^3) :=
    fun j hj => mem_Icc.mpr ⟨(S j).d_pos,hd j hj⟩
  calc
    _ ≤ ∑ j ∈ I, ‖c j‖ * (((S j).d.divisors.card:ℝ)/((S j).d:ℝ)) := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (exclusion_le_tau _) (Nat.cast_nonneg _)) (norm_nonneg _)
    _ ≤ A*(Real.log x)^k * ∑ d ∈ Icc 1 (x^3), (d.divisors.card:ℝ)^(k+1)/(d:ℝ) := by
        rw [←sum_fiberwise_of_maps_to hmap,mul_sum]
        apply sum_le_sum
        intro d hd'
        calc
          _ = (∑ j ∈ I with (S j).d = d, ‖c j‖) * ((d.divisors.card:ℝ)/(d:ℝ)) := by
              rw [sum_mul]
              exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
          _ ≤ A*(d.divisors.card:ℝ)^k*(Real.log x)^k * ((d.divisors.card:ℝ)/(d:ℝ)) :=
              mul_le_mul_of_nonneg_right (hf d hd') (by positivity)
          _ = _ := by rw [pow_succ]; ring
    _ ≤ A*(Real.log x)^k * (1 + Real.log ((x^3:ℕ):ℝ))^(2^(k+1)) :=
        mul_le_mul_of_nonneg_left (sum_card_divisors_pow_div_le_log_pow _ _) (by positivity)
    _ ≤ A*(Real.log x)^k * (4 * Real.log x)^(2^(k+1)) := by
        rw [Nat.cast_pow,Real.log_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ <;> norm_num <;> linarith
    _ = _ := by rw [Real.rpow_natCast,pow_add,mul_pow]; ring

theorem cofactor_cap {x : ℕ} {X : ℕ} {N C : ℝ} (S : Slot) (hc : 0 ≤ C)
    (hx : C ≤ x) (hn : N ≤ (x:ℝ)^2)
    (hl : Real.exp (Real.sqrt (Real.log x)) ≤ (X:ℝ))
    (hu : (X:ℝ) ≤ C*N/(S.d:ℝ)) : S.d ≤ x^3 := by
  have hd : (0:ℝ) < S.d := by exact_mod_cast S.d_pos
  have ht := Real.one_le_exp_iff.mpr (Real.sqrt_nonneg (Real.log x))
  have hp : (S.d:ℝ) ≤ C*N := by
    simpa only [one_mul] using (le_div_iff₀ hd).mp ((ht.trans hl).trans hu)
  have hh : (S.d:ℝ) ≤ (x:ℝ)^3 := calc
    _ ≤ C*N := hp
    _ ≤ C*(x:ℝ)^2 := mul_le_mul_of_nonneg_left hn hc
    _ ≤ (x:ℝ)*(x:ℝ)^2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ = _ := by ring
  exact_mod_cast hh

/-- Only arithmetic label data, with constants and thresholds before all
boxes and every auxiliary modulus. -/
def SlotFibres (τ : Type*) (x : ℕ) (N C L : ℝ) (e : ℕ) (f : ℕ →₀ ℂ) : Prop :=
  ∃ (I : Finset τ) (S : τ → Slot) (c : τ → ℂ) (X : τ → ℕ),
    (∀ j ∈ I, Real.exp (Real.sqrt (Real.log x)) ≤ (X j:ℝ)) ∧
    (∀ j ∈ I, (X j:ℝ) ≤ C*N/((S j).d:ℝ)) ∧
    (∀ j ∈ I, (S j).hi ≤ X j) ∧
    (∀ d ∈ Icc 1 (x^3), (∑ j ∈ I with (S j).d = d, ‖c j‖) ≤
      L*(d.divisors.card:ℝ)^e*(Real.log x)^e) ∧
    f = ∑ j ∈ I, c j • (S j).coeff

variable {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {k e : ℕ} {c C W L : ℝ}

theorem of_slot_fibres (hc : 0<c) (hC : 1≤C) (hW : 0≤W) (hL : 0≤L)
    (hd : ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      validEighth x (M x i) (N x i) c C W k (α x i) (β x i))
    (hw : ∀ᶠ x : ℕ in atTop, ∀ i, active x i →
      SlotFibres τ x (N x i) C L e (β x i)) :
    UniformEighth active M N α β c C W k 1 := by
  refine of_windows (τ:=Σ _ : τ, ℕ) (B:=((e + 2^(e+1):ℕ):ℝ)) (H:=L * 4^(2^(e+1)))
    hc hC hW (by positivity) hd ?_
  filter_upwards [hd,hw,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (max C (Real.exp 1)))] with x ht hs hx
  intro i hi
  obtain ⟨I,S,w,X,hxl,hxu,hu,hf,he⟩ := hs i hi
  obtain ⟨_,hp,hm,hn,_,_⟩ := ht i hi
  obtain ⟨hcx,hxe⟩ := max_le_iff.mp hx
  have hx1 : (1:ℝ) ≤ x := hC.trans hcx
  have hlog := (Real.le_log_iff_exp_le (zero_lt_one.trans_le hx1)).mpr hxe
  have hx2 := Real.one_le_rpow hx1 (show (0:ℝ) ≤ 1/8 by norm_num)
  have hh : N x i ≤ (x:ℝ)^2 := calc
    N x i ≤ M x i * N x i :=
      le_mul_of_one_le_left (zero_le_one.trans (hx2.trans hn)) (hx2.trans hm)
    _ ≤ C*x := hp
    _ ≤ (x:ℝ)^2 := by rw [sq]; gcongr
  exact windows_of_slots ⟨I,S,w,X,hxl,hxu,hu,cofactor_budget hlog I S w L e hL
    (fun j hj => cofactor_cap (S j) (zero_le_one.trans hC) hcx hh (hxl j hj) (hxu j hj)) hf,he⟩

#print axioms exclusion_le_tau
#print axioms cofactor_budget
#print axioms cofactor_cap
#print axioms of_slot_fibres
end PrimeGap37.PreU
