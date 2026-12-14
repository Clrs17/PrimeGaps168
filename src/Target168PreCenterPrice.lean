import Target168PreCenterBlock
/-! rows §1. Actual c=0 majorant with s / (s g u v) and the two exterior
zero-frequency factors 1/u,1/v. The divisor factor is taken only off D=0.
U may be as small as 1/4 on a nonempty dyadic sample. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter
set_option maxHeartbeats 2000000

abbrev Pair := ℕ × ℕ
structure Slice (g : ℕ) (M V K : ℝ) where
  U : ℝ
  legs : Finset Pair
  short : Pair → Finset Pair
  shared : Pair → Pair → Finset ℕ
  pos : 0 < g
  lower : 1/4 ≤ U
  range : ∀ l ∈ legs, U ≤ (l.1:ℝ) ∧ (l.1:ℝ) ≤ 4*U ∧
    U ≤ (l.2:ℝ) ∧ (l.2:ℝ) ≤ 4*U ∧ l.1.Coprime l.2
  labels : ∀ l ∈ legs, ∀ p ∈ short l,
    0 < p.1 ∧ (p.1:ℝ) ≤ 2*M ∧ 0 < p.2 ∧ (p.2:ℝ) ≤ 2*M
  samples : ∀ l ∈ legs, ∀ p ∈ short l, ∀ s ∈ shared l p, 0 < s ∧ (s:ℝ) ≤ 2*V
  divs : ∀ l ∈ legs, ∀ p ∈ short l,
    D l.1 l.2 p.1 p.2 ≠ 0 → ((D l.1 l.2 p.1 p.2).divisors.card : ℝ) ≤ K

variable {g : ℕ} {M V K : ℝ}

def sliceCost (A : Slice g M V K) (Hb : ℝ) : ℝ :=
  ∑ l ∈ A.legs, (Hb / ((g:ℝ)*l.1^2*l.2^2)) *
    mass l.1 l.2 g (A.short l) (A.shared l)

theorem scale_cost {u v s g : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s)
    (hg : 0 < g) (Hb : ℝ) :
    s*Hb/((u:ℝ)*v*(s*g))*(1/u)*(1/v) = Hb/((g:ℝ)*u^2*v^2) := by
  field_simp

theorem fixed_g (A : Slice g M V K) {Hb : ℝ} (hb : 0 ≤ Hb) (hm : 0 ≤ M)
    (hv : 0 < V) (hk : 1 ≤ K) :
    sliceCost A Hb ≤ 128 * Hb * (V^2*M/A.U^5 + V*M^2*K/A.U^2) := by
  have hK : 0 ≤ K := by linarith
  have hU : 0 < A.U := lt_of_lt_of_le (by norm_num) A.lower
  have hg : 0 < (g:ℝ) := Nat.cast_pos.mpr A.pos
  let L := 2*M/A.U^3 * (2*V*(2*V*g)) + (2*M)^2 * (g*(2*V)*K)
  have hcard : (A.legs.card:ℝ) ≤ (4*A.U)^2 := by
    apply pair_count _ (by positivity)
    intro l hl
    obtain ⟨h1,h2,h3,h4,_⟩ := A.range l hl
    exact ⟨Nat.cast_pos.mp (hU.trans_le h1),h2,Nat.cast_pos.mp (hU.trans_le h3),h4⟩
  unfold sliceCost
  refine le_trans (b := ∑ _l ∈ A.legs, Hb/((g:ℝ)*A.U^2*A.U^2)*L) ?_ ?_
  · refine sum_le_sum fun l hl => ?_
    obtain ⟨h1,_,h2,_,hc⟩ := A.range l hl
    have hu := Nat.cast_pos.mp (hU.trans_le h1)
    have hm' := mass_bound A.pos hU hv hm hK hu h2 hc (A.short l) (A.shared l)
      (A.labels l hl) (A.samples l hl) (A.divs l hl)
    apply mul_le_mul _ hm' (by unfold mass; positivity) (by positivity)
    gcongr
  · rw [sum_const,nsmul_eq_mul]
    have hL : 0 ≤ L := by unfold L; positivity
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    unfold L
    field_simp
    ring

theorem summed_g (G : Finset ℕ) (A : ∀ g, g ∈ G → Slice g M V K)
    {Hb Q₀ S : ℝ} (hb : 0 ≤ Hb) (hm : 0 ≤ M) (hv : 0 < V)
    (hk : 1 ≤ K) (hq : 0 ≤ Q₀) (hV : V ≤ S)
    (hG : ∀ g ∈ G, (g:ℝ) ≤ 2*Q₀/V) :
    (∑ g : G, sliceCost (A g.val g.property) Hb) ≤
      262144 * K * Hb * Q₀ * (M^2+M*S) := by
  have hK : 0 ≤ K := by linarith
  have hcard := card_cap G (fun g h => ⟨(A g h).pos,hG g h⟩) (by positivity)
  let B := 128 * Hb * (V^2*M*K*1024 + V*M^2*K*1024)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine le_trans (b := ∑ _g : G, B) ?_ ?_
  · refine sum_le_sum fun g _ => (fixed_g _ hb hm hv hk).trans ?_
    let U := (A g.val g.property).U
    have hU : 1/4 ≤ U := (A g.val g.property).lower
    have hp : 0 < U := by linarith
    have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hU 5
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hU 2
    dsimp only [B]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · change V^2*M/U^5 ≤ _
      rw [div_le_iff₀ (by positivity),mul_assoc _ (1024:ℝ)]
      calc
        _ ≤ V^2*M*K := le_mul_of_one_le_right (by positivity) hk
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
    · change V*M^2*K/U^2 ≤ _
      rw [div_le_iff₀ (by positivity),mul_assoc _ (1024:ℝ)]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
  · rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard hB).trans ?_
    calc
      _ = 262144 * K * Hb * Q₀ * (M^2+M*V) := by dsimp [B]; field_simp; ring
      _ ≤ _ := by gcongr

#print axioms scale_cost
#print axioms fixed_g
#print axioms summed_g
end PrimeGap37.PreCenter
end
