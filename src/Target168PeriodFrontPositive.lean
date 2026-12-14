import Target168PeriodFrontSeparation

/-! target168_periodfront_window.md §§1–4,6.
Combine the repeated integral-angle samples with the actual 182 box at the
peeled support 2X < M. AllIncidenceRankFourBounds remains an explicit premise. -/
noncomputable section
open Finset PrimeGap182Audit
namespace PrimeGap37.PeriodFront.Window

def rows (d L : ℕ) := ({d} : Finset ℕ) ×ˢ range (d*L)

def square (M : ℕ) [NeZero M] (A : ZMod M) (S : Finset ℤ) (a : ℤ → ℂ) (d : ℕ) :=
  if hd : d≠0 then
    letI : NeZero d := ⟨hd⟩
    ∑ t : ZMod d, ‖bucket S (fun n => a n * physical A d n) t‖^2
  else 0

theorem row_price {M d : ℕ} [NeZero M] [NeZero d] (hM : Squarefree M)
    (A : ZMod M) (hA : IsUnit A) (S : Finset ℤ) (a : ℤ → ℂ)
    (hd : d.Coprime M) (L : ℕ) {D : ℝ} (hD : D ≤ d) :
    D * L * square M A S a d ≤ ∑ z ∈ rows d L, ‖applied A z.1 z.2 S a‖^2 := by
  have hue : IsUnit (d:ZMod M) := (ZMod.isUnit_iff_coprime d M).mpr hd
  have hs : 0 ≤ square M A S a d := by
    simp only [square,dite_eq_left (NeZero.ne d)]
    positivity
  have hj : (L:ℝ)*d*square M A S a d =
      ∑ i ∈ range L, ∑ b : ZMod d, ‖applied A d (angle b i) S a‖^2 := by
    rw [positive_square A hd]
    simp only [square,dite_eq_left (NeZero.ne d),physical_eq hM _ _ _ hA hue]
  have hsl : D*L ≤ (L:ℝ)*d := by rw [mul_comm];exact mul_le_mul_of_nonneg_left hD (by positivity)
  refine (mul_le_mul_of_nonneg_right hsl hs).trans ?_
  rw [hj,rows,sum_product,sum_singleton,sum_comm]
  let pairs := (univ : Finset (ZMod d)) ×ˢ range L
  let f := fun z : ZMod d × ℕ => angle z.1 z.2
  have hsub : pairs.image f ⊆ range (d*L) := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact mem_range.mpr (angle_lt _ (mem_range.mp (mem_product.mp hz).2))
  calc
    _ = ∑ g ∈ pairs.image f, ‖applied A d g S a‖^2 := by
      rw [sum_image (show Set.InjOn f (pairs:Set (ZMod d × ℕ)) from angle_injective.injOn),
          show pairs=(univ:Finset (ZMod d)) ×ˢ range L by rfl, sum_product]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

theorem inj_short {M : ℕ} [NeZero M] {X : ℝ} (S : Finset ℤ)
    (hs : ∀ n ∈ S, |(n:ℝ)|≤X) (hx : 2*X<M) :
    Set.InjOn (fun n : ℤ => (n:ZMod M)) (S:Set ℤ) := by
  intro n hn m hm hnm
  have hd : (M:ℤ) ∣ n-m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    rw [Int.cast_sub];exact sub_eq_zero.mpr hnm)
  have ht : |(n:ℝ)-m| < M := (abs_sub _ _).trans_lt (by linarith [hs n hn,hs m hm])
  have hi : |n-m| < (M:ℤ) := by exact_mod_cast ht
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [← Int.ofNat_lt]; simpa using hi))

theorem aggregate {M : ℕ} [NeZero M] (hM : Squarefree M)
    (A : ZMod M) (hA : IsUnit A) (S : Finset ℤ) (a : ℤ → ℂ)
    (U : Finset ℕ) (L : ℕ) {D : ℝ} (hD : 0<D)
    (hu : ∀ d ∈ U, d.Coprime M ∧ D≤d) :
    D * L * (∑ d ∈ U, square M A S a d) ≤
    ∑ z ∈ U.biUnion (fun d => rows d L), ‖applied A z.1 z.2 S a‖^2 := by
  have hp : Set.PairwiseDisjoint (U:Set ℕ) (fun d => rows d L) := by
    intro d _ e _ h
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact h ((mem_singleton.mp (mem_product.mp hz).1).symm.trans
      (mem_singleton.mp (mem_product.mp hz').1))
  rw [sum_biUnion hp,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' : (0:ℝ)<d := lt_of_lt_of_le hD (hu d hd).2
  let : NeZero d := ⟨by exact_mod_cast hd'.ne'⟩
  exact row_price hM A hA S a (hu d hd).1 L (hu d hd).2

theorem original_window (hK : AllIncidenceRankFourBounds) (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℕ, ∀ [NeZero M], Squarefree M →
      ∀ A : ZMod M, IsUnit A → ∀ D X : ℝ, 0<D → 0<X → 2*X<M →
      ∀ U : Finset ℕ, (∀ d ∈ U, d.Coprime M ∧ D≤d ∧ (d:ℝ)≤2*D) →
      ∀ S : Finset ℤ, (∀ n ∈ S, |(n:ℝ)|≤X) →
      ∀ a : ℤ → ℂ,
        let L := (⌊(M:ℝ)/X⌋₊:ℝ)
        D * L * (∑ d ∈ U, square M A S a d) ≤
        C * incidenceWindowScale η M (2*D) (2*D*L) * ∑ n ∈ S, ‖a n‖^2 := by
  obtain ⟨C,hC,h⟩ := separated_window hK η hη
  refine ⟨C,hC,?_⟩
  intro M _ hM A hA D X hD hx hX U hu S hs a
  let L := ⌊(M:ℝ)/X⌋₊
  obtain ⟨hL,_,hL'⟩ := angle_count hx (show X≤M by linarith)
  have hpos : (0:ℝ)<L := lt_of_lt_of_le zero_lt_one hL
  have hr : ∀ z ∈ U.biUnion (fun d => rows d L),
      z.1.Coprime M ∧ (z.1:ℝ)≤2*D ∧ (z.2:ℝ)≤2*D*L ∧ |theta M X z|≤1 := by
    rintro ⟨d,g⟩ hz
    obtain ⟨e,he,hz⟩ := mem_biUnion.mp hz
    have hed : d=e := mem_singleton.mp (mem_product.mp hz).1
    subst e
    have hg : g<d*L := mem_range.mp (mem_product.mp hz).2
    obtain ⟨hc,hd,hd'⟩ := hu d he
    have hm : (0:ℝ)<M := by linarith
    have hd0 := lt_of_lt_of_le hD hd
    have hgl : (g:ℝ)≤d*L := by exact_mod_cast hg.le
    refine ⟨hc,hd',hgl.trans (mul_le_mul_of_nonneg_right hd' hpos.le),?_⟩
    change |(g:ℝ)*X/((M:ℝ)*d)| ≤ 1
    rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_right hgl hx.le).trans
      (by simpa only [mul_assoc,mul_comm (d:ℝ) (M:ℝ)] using
        mul_le_mul_of_nonneg_left hL' hd0.le)
  exact (aggregate hM A hA S a U L hD (fun d hd => ⟨(hu d hd).1,(hu d hd).2.1⟩)).trans
    (h M hM A hA _ _ X (by positivity) (by positivity) hx _ hr S (inj_short S hs hX) hs a)

theorem precise_cost {η D X L : ℝ} {M : ℕ} [NeZero M] (hη : 0<η)
    (hd : 0<D) (hx : D≤X) (hl : 1≤L) (hq : (M:ℝ)≤2*X*L) :
    incidenceWindowScale η M (2*D) (2*D*L) ≤
      D*L*(4*(M:ℝ)^η*(D+4*X*Real.sqrt M/D)) := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hp : (0:ℝ)<M := lt_of_lt_of_le zero_lt_one hm
  have hr := Real.one_le_rpow hm hη.le
  have hh := (div_le_iff₀ (show 0<D*L by positivity)).mp (window_cost hd hx hl hq)
  unfold incidenceWindowScale
  rw [← incidence_rpow_three_half _ _ hp,← incidence_rpow_half _ _ hp]
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*(M:ℝ)^η by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hr (show 0≤D^2*L by positivity)
  have h₃ : 0 ≤ (M:ℝ)^η * M * Real.sqrt M := by positivity
  have h₄ : 0 ≤ (M:ℝ)^η * Real.sqrt M * (D+D*L) := by positivity
  linarith only [h₁,h₂,h₃,h₄]

theorem physical_positive (hK : AllIncidenceRankFourBounds) (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ, 0<K ∧ ∀ M : ℕ, ∀ [NeZero M], Squarefree M →
      ∀ A : ZMod M, IsUnit A → ∀ D X : ℝ, 0<D → D≤X → 2*X<M →
      ∀ U : Finset ℕ, (∀ d ∈ U, d.Coprime M ∧ D≤d ∧ (d:ℝ)≤2*D) →
      ∀ S : Finset ℤ, (∀ n ∈ S, |(n:ℝ)|≤X) →
      ∀ a : ℤ → ℂ,
        (∑ d ∈ U, square M A S a d) ≤
        K * (M:ℝ)^η * (D+4*X*Real.sqrt M/D) * ∑ n ∈ S, ‖a n‖^2 := by
  obtain ⟨C,hC,h⟩ := original_window hK η hη
  refine ⟨4*C,by positivity,?_⟩
  intro M _ hM A hA D X hd hx hq U hu S hs a
  have hx' := lt_of_lt_of_le hd hx
  let L := (⌊(M:ℝ)/X⌋₊:ℝ)
  obtain ⟨hl,hb,_⟩ := angle_count hx' (show X≤M by linarith)
  have hpos : 0<L := lt_of_lt_of_le zero_lt_one hl
  refine le_of_mul_le_mul_left ?_ (show 0<D*L by positivity)
  refine (h M hM A hA D X hd hx' hq U hu S hs a).trans ?_
  have hw : incidenceWindowScale η M (2*D) (2*D*L) ≤
      D*L*(4*(M:ℝ)^η*(D+4*X*Real.sqrt M/D)) := precise_cost hη hd hx hl hb
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC.le)
    (show 0 ≤ ∑ n ∈ S, ‖a n‖^2 by positivity)).trans (le_of_eq ?_)
  ring

#print axioms precise_cost
#print axioms physical_positive
#print axioms row_price
#print axioms inj_short
#print axioms aggregate
#print axioms original_window
end PrimeGap37.PeriodFront.Window


