import Target168GateAuditLabelsPnt
import Target168RoughInput
import Target168RoughLookup
section




/-! target168_gateaudit_price.md §1. Reuse low_8 and high_6 exactly.
No external integer calculation enters the proof of the price inequality.
The hypotheses on the continuous integrals are stated separately. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

open RoughPrice (boundB)
open RoughChoice (keep ScalarBounds)
open PrimeGap37.Helmert.Box (Owner)

def rates : List (List ℕ) :=
  [[0,0,0,0,0,0,0,0,0,0],
   [0,0,455569300,2577087500,0,0,0,0,0,0],
   [0,0,9260495700,26991326700,0,0,0,0,0,0],
   [0,0,52259077600,104344449300,0,0,0,0,0,0],
   [0,0,175241039300,269718498200,0,0,0,0,0,0],
   [0,0,388452710100,497398417300,0,0,0,0,0,0],
   [4275730988463,5242904297000,231834774282,529094075617,0,0,0,0,0,0],
   [5090902388854,5596059516938,274193647958,626827920479,0,0,0,0,0,0],
   [5892449637316,6037070331245,330883776187,724230419775,0,0,0,0,0,0],
   [6637475877802,6393338192789,383405127989,812793877240,0,0,0,0,0,0],
   [7865630972930,6944926066834,496067956217,942011941454,0,0,0,0,0,0],
   [9148731497603,7380615188012,785757418865,919814553771,22,1,0,0,0,0],
   [10465417467461,7832149965860,1154398588860,850830762201,686815151,578124,0,0,0,0],
   [12425446980373,8401666952598,1353796392043,893730859146,11952709479,20181806,0,0,0,0],
   [16530346430686,9391141463262,939515981190,1159876893685,98641819233,395701476,0,0,0,0],
   [21106198104365,10336439134942,475146819913,258057366291,172433648400,415205631,0,0,0,0],
   [23238836400522,10433577514655,608103028782,522169471252,361104131729,2781443,1,1,0,0],
   [25624672401238,10378364229228,1193871614382,937501156463,479978088658,8078753010,125650,12689,0,0]]

def rate (k j : ℕ) : ℕ := (rates[k]!)[j]!
def amount (k : ℕ) : ℕ := ∑ j ∈ range 10, rate k j
def excess (k : ℕ) : ℝ := ∑ j ∈ range 10, value (j+1) (.inner k k)
def ExactPrice : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < 18 → (1-boundB k)*(1+excess k) ≤ 1
def RowPrice : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < 18 → excess k ≤ (amount k:ℝ)/10^14
def ItemPrice : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < 18 → ∀ j ∈ range 10, value (j+1) (.inner k k) ≤ (rate k j:ℝ)/10^14

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem integer_prices :
    ∀ i : Fin 18, (10^8-RoughLookup.table[i.val]!)*(10^14+amount i) ≤ (10:ℕ)^22 := by
  decide +kernel

theorem items_to_rows (hp : ItemPrice) : RowPrice := by
  intro k hk hu
  have h := sum_le_sum (hp k hk hu)
  rwa [←sum_div,←Nat.cast_sum] at h

theorem real_price {B R : ℕ} (hB : B ≤ 10^8) (h : (10^8-B)*(10^14+R) ≤ (10:ℕ)^22) :
    (1-(B:ℝ)/10^8)*(1+(R:ℝ)/10^14) ≤ 1 := by
  have hc : ((↑(10^8-B:ℕ)):ℝ) * (10^14+(R:ℝ)) ≤ (10:ℝ)^22 := by exact_mod_cast h
  rw [Nat.cast_sub hB,Nat.cast_pow,Nat.cast_ofNat] at hc
  nlinarith

attribute [local irreducible] boundB in
theorem rows_to_exact (hp : RowPrice) : ExactPrice := by
  intro k hk hu
  have hp' := hp k hk hu
  have hr := (RoughLookup.price_range (k:=k) (by omega)).2
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp')
    (by linarith : 0 ≤ 1-boundB k)).trans ?_
  rw [RoughLookup.price_at (by omega : k ≤ 18)] at hr ⊢
  have hB : RoughLookup.table[k]! ≤ 10^8 := by
    have hB' : (RoughLookup.table[k]!:ℝ) ≤ 10^8 := by linarith
    exact_mod_cast hB'
  exact real_price hB (integer_prices ⟨k,hu⟩)

attribute [local irreducible] boundB in
theorem scalar_bounds (hp : ExactPrice) : ScalarBounds := by
  intro i k hk hu
  refine ⟨_,scalar_limit _ i,?_⟩
  have hr := (RoughLookup.price_range (k:=k) (by omega)).2
  change (1-boundB k)*(1-boundB k)*(1+excess k) ≤ 1-boundB k
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hp k hk hu) (by linarith : 0 ≤ 1-boundB k)).trans_eq
    (mul_one _)

attribute [local irreducible] boundB in
theorem necessary_price (i : Owner) (hs : ScalarBounds) : ExactPrice := by
  intro k hk hu
  obtain ⟨z,hz,h⟩ := hs i k hk hu
  have he : z = spectrum (.inner k k) := tendsto_nhds_unique hz (scalar_limit _ i)
  rw [he] at h
  have hr := (RoughLookup.price_range (k:=k) (by omega)).2
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-boundB k)
  rw [mul_one,←mul_assoc]
  exact h

theorem scalar_from_rows (hp : RowPrice) : ScalarBounds := scalar_bounds (rows_to_exact hp)
theorem scalar_from_items (hp : ItemPrice) : ScalarBounds :=
  scalar_from_rows (items_to_rows hp)

#print axioms RoughLookup.price_at
#print axioms RoughLookup.price_range

#print axioms integer_prices
#print axioms items_to_rows
#print axioms real_price
#print axioms rows_to_exact
#print axioms scalar_bounds
#print axioms necessary_price
#print axioms scalar_from_rows
#print axioms scalar_from_items
end
end PrimeGap37.GateAuditSpectrum

end
section


/-! target168_gateaudit_price.md §2. These are eliminations on the
limiting simplex only. The original finite sum was not truncated. -/
open MeasureTheory Filter Metric
open scoped Classical Topology NNReal ENNReal
namespace PrimeGap37.GateAuditSpectrum
noncomputable section
variable {n : ℕ} {x : ℝ}
open Finset
open RoughLabel (a u lam zeta edge coeff alphaBeta A)
open GateAuditOrdinary (Arm radius)
open GateAuditCenter (Test label)
open GateAuditSel (kernels model)

variable {k : ℕ}

theorem lower_mass {z : cube n} (hs : support k z) (D : SetN n) :
    (D.card:ℝ) * lam k ≤ total z D := by
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => hs.1 i

theorem support_mass (t : cube n) (hs : support k (finish t)) :
    ((n+1:ℕ):ℝ) * lam k ≤ 1 := by
  have h := lower_mass hs univ
  rwa [card_univ,Fintype.card_fin,total,finish_sum] at h

theorem charge_absent (k n : ℕ) (h : ∀ t : cube n, ¬ support k (finish t)) :
    value n (.inner k k) = 0 := by
  unfold value
  have hz (t : cube n) : markA k (finish t) = 0 := by
    rw [markA,ite_eq_right (fun hg => h t hg.2.2)]
  simp only [charge,hz,zero_mul,zero_div,integral_zero]

theorem too_many (k n : ℕ) (h : 1 < ((n+1:ℕ):ℝ) * lam k) :
    value n (.inner k k) = 0 :=
  charge_absent _ _ (fun t hs => h.not_ge (support_mass t hs))

theorem no_ten (hk : k < 18) (hn : 10 ≤ n+1) : value n (.inner k k) = 0 := by
  have h := RoughLabel.index_valid hk
  change RoughSchedule.ok _ (a k) (u k) (RoughLabel.I k) at h
  have hl : 0.1 < lam k := by unfold lam; linarith [h.2.2.2.1]
  have hn' : (10:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hn
  apply too_many
  exact lt_of_lt_of_le (by linarith : 1 < 10 * lam k)
    (mul_le_mul_of_nonneg_right hn' (by linarith))

theorem no_six (hn : 6 ≤ n+1) (h : a k < 3*lam k) (hk : k < 18) :
    value n (.inner k k) = 0 := by
  apply charge_absent
  intro t hs
  have hl := (margins hk).low.1
  have hU : 3 ≤ (univ : SetN (n+1)).card := by simp; omega
  obtain ⟨D,hD,hd⟩ := Finset.exists_subset_card_eq hU
  have hE : 3 ≤ Dᶜ.card := by rw [card_compl,Fintype.card_fin,hd]; omega
  have hbig (U : SetN (n+1)) (hu : 3 ≤ U.card) : a k < total (finish t) U :=
    h.trans_le ((mul_le_mul_of_nonneg_right (by exact_mod_cast hu : (3:ℝ) ≤ U.card) hl.le).trans
      (lower_mass hs U))
  have h1 := hbig D hd.ge
  have h2 := hbig Dᶜ hE
  have hsum : total (finish t) D + total (finish t) Dᶜ = 1 :=
    (sum_add_sum_compl D (finish t)).trans (finish_sum t)
  rcases hs.2 D (mem_powerset.mpr hD) with h'|h'
  · exact h1.not_ge (le_of_lt h')
  linarith

set_option maxHeartbeats 900000 in
theorem low_no_six (hk : k ≤ 5) (hn : 6 ≤ n+1) : value n (.inner k k) = 0 := by
  apply no_six hn _ (by omega)
  interval_cases k <;> norm_num [a,lam,RoughSchedule.read,RoughSchedule.grid]

#print axioms lower_mass
#print axioms support_mass
#print axioms charge_absent
#print axioms too_many
#print axioms no_ten
#print axioms no_six
#print axioms low_no_six
end
end PrimeGap37.GateAuditSpectrum

end
