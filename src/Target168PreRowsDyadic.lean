import Target168PreRowsShell
/-! Song--Yue 80:1598–1608. The selected divisor can depend on the outer
modulus. The label tuple may not enter the selection. We pay for dyadic
lengths once per family, retaining the explicit logarithmic square. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
open PreRows
variable {M B U C : ℝ}
set_option maxHeartbeats 2100000

def nBins (M : ℝ) := Nat.log 2 ⌊M⌋₊ + 1
def dyad (D : ℕ+ → ℕ) (n : ℕ+) := Nat.log 2 (D n)
def cut (A : Finset ℕ+) (D : ℕ+ → ℕ) (k : ℕ) := A.filter (fun n => dyad D n = k)

theorem moment_bins (I : Finset ℕ) (A : Finset ℕ+) (D : ℕ+ → ℕ) :
    selectedMoment I A ≤ ((A.image (dyad D)).card:ℝ) *
      ∑ k ∈ A.image (dyad D), selectedMoment I (cut A D k) := by
  let T := A.image (dyad D)
  have hs : ∀ n ∈ A, dyad D n ∈ T := fun _ h => mem_image_of_mem _ h
  unfold selectedMoment
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro v _
  rw [← sum_fiberwise_of_maps_to hs]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := T) (f := fun k => ‖∑ n ∈ cut A D k, kCorr n v‖))

/-- Exactly the projected, fixed-scale estimate used from Lemma 8.28.
The original positive short interval is supplied by the caller. -/
def SY828 (I : Finset ℕ) (M U C : ℝ) :=
  ∀ (F : ℕ), 0 < F → ∀ (A : Finset ℕ+) (D : ℕ+ → ℕ) (L : ℝ), 1 ≤ L → L ≤ M →
    (∀ n ∈ A, Squarefree n.val ∧ U ≤ 2*((F:ℝ)*n.val) ∧ (F:ℝ)*n.val ≤ 2*U ∧
      D n ∣ n.val ∧ L ≤ (D n:ℝ) ∧ (D n:ℝ) < 2*L) →
    selectedMoment I A ≤ C * syMoment (U/F) M L

def available (M B : ℝ) (F : ℕ) (n : ℕ+) (D : ℕ) :=
  0 < D ∧ D ∣ n.val ∧ (D:ℝ) ≤ M ∧
    (D:ℝ)⁻¹+((D:ℝ)/M)^6 ≤ 2 * F * B

theorem dyad_bounds {D : ℕ+ → ℕ} {n : ℕ+} (h : 0 < D n) :
    (2:ℝ)^dyad D n ≤ D n ∧ (D n:ℝ) < 2*(2:ℝ)^dyad D n := by
  have h1 := Nat.pow_log_le_self 2 h.ne'
  have h2 := Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) (D n)
  rw [pow_succ,mul_comm] at h2
  unfold dyad
  exact_mod_cast And.intro h1 h2

theorem dyad_cost {d L F : ℝ} (hm : 0 < M) (hl : 0 < L) (h1 : L ≤ d)
    (h2 : d < 2*L) (h3 : d⁻¹+(d/M)^6 ≤ 2*F*B) :
    L⁻¹+(L/M)^6 ≤ 4*F*B := by
  have hd := hl.trans_le h1
  have hx : L⁻¹ ≤ 2*d⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hd,inv_mul_le_iff₀ hl]
    linarith
  have hy : (L/M)^6 ≤ (d/M)^6 := by gcongr
  linarith [show 0 ≤ (d/M)^6 by positivity]

theorem bins_count (A : Finset ℕ+) (D : ℕ+ → ℕ) (hM : ∀ n ∈ A, (D n:ℝ) ≤ M) :
    (A.image (dyad D)).card ≤ nBins M := by
  have h : A.image (dyad D) ⊆ range (nBins M) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor (hM n hn))))
  exact (card_le_card h).trans_eq (card_range _)

def binFee (M C : ℝ) := (nBins M:ℝ)^2*C*4

theorem projected {I : Finset ℕ} (A : Finset ℕ+) {F : ℕ}
    (hu : 0 < U) (hm : 0 < M) (hb : 0 ≤ B) (hc : 0 ≤ C) (hf : 0 < F)
    (hsy : SY828 I M U C)
    (hA : ∀ n ∈ A, Squarefree n.val ∧ U ≤ 2*((F:ℝ)*n.val) ∧
      (F:ℝ)*n.val ≤ 2*U ∧ ∃ d, available M B F n d) :
    selectedMoment I A ≤ binFee M C * F * baseMoment U M B := by
  classical
  have hsel : ∀ n : ℕ+, ∃ d, n ∈ A → available M B F n d := by
    intro n
    by_cases hn : n ∈ A
    · obtain ⟨d,hd⟩ := (hA n hn).2.2.2
      exact ⟨d,fun _ => hd⟩
    · exact ⟨1, fun h => (hn h).elim⟩
  choose D hD using hsel
  have hn := bins_count A D (fun n h => (hD n h).2.2.1)
  let T := A.image (dyad D)
  have hpart : ∀ k ∈ T, selectedMoment I (cut A D k) ≤ C*(4*F*baseMoment U M B) := by
    intro k hk
    obtain ⟨a,ha,hk⟩ := mem_image.mp hk
    have hv := hD a ha
    have hj := dyad_bounds (D := D) (n := a) hv.1
    rw [hk] at hj
    have hp : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    have hp' : 0 < (2:ℝ)^k := by positivity
    have hcost := dyad_cost hm hp' hj.1 hj.2 hv.2.2.2
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sy_to_base hu hm (show 1 ≤ (F:ℝ) by exact_mod_cast hf) hp' (by norm_num) hcost) hc)
    apply hsy F hf _ D _ hp (hj.1.trans hv.2.2.1)
    intro n hn'
    obtain ⟨h,h'⟩ := mem_filter.mp hn'
    have hh := hA n h
    have hx := dyad_bounds (D := D) (n := n) (hD n h).1
    rw [h'] at hx
    exact ⟨hh.1,hh.2.1,hh.2.2.1,(hD n h).2.1,hx⟩
  have hT : (T.card:ℝ) ≤ nBins M := Nat.cast_le.mpr hn
  have hbase : 0 ≤ baseMoment U M B := by unfold baseMoment; positivity
  apply (moment_bins I A D).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hpart) (Nat.cast_nonneg T.card)).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hT 2)
    (show 0 ≤ C*(4*F*baseMoment U M B) by positivity)).trans_eq (by unfold binFee; ring)

end PrimeGap37.PreRegular
end

