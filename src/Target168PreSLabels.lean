import Target168PreSJoined

/-! target168_periodfront_bilinear.md §7. The actual intersection
labels and all signed nonzero displacements of Outer.bandCost. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Outer

variable {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool}
  {Q : ℕ} {d : Label}

def panels (S : Finset Member) (dual : Bool) (V : Member → ℕ) :=
  (entries S).image (outside dual V)

theorem panel_arithmetic (hs : Held V S G) (hq : ∀ p ∈ S, p.1 ≤ 2*Q)
    (hd : d ∈ panels S dual V) :
    d.1 ∈ Icc 1 (2*Q) ∧ d.2 ∈ d.1.divisors ×ˢ d.1.divisors := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
  have hp := (hs.positive ht).1
  have hc := Nat.gcd_pos_of_pos_left t.2.1 hp
  have hle := Nat.le_of_dvd hp (Nat.gcd_dvd_left t.1.1 t.2.1)
  exact ⟨mem_Icc.mpr ⟨hc,hle.trans (hq _ (mem_entries.mp ht).1)⟩,
    mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hc.ne'⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hc.ne'⟩⟩⟩

theorem panel_fiber (hs : Held V S G) (hq : ∀ p ∈ S, p.1 ≤ 2*Q) (dual : Bool) (c : ℕ) :
    ((panels S dual V).filter (fun d => d.1 = c)).card ≤ (c.divisors.card)^2 := by
  rw [sq,← card_product]
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro d hd
    obtain ⟨hd',hc⟩ := mem_filter.mp hd
    rw [← hc]
    exact (panel_arithmetic hs hq hd').2
  · intro d hd t ht he
    exact Prod.ext ((mem_filter.mp hd).2.trans (mem_filter.mp ht).2.symm) he

def kweight (c : ℕ) (ℓ : ℤ) := (Nat.gcd c ℓ.natAbs : ℝ) / c

theorem offset_weight {Z : ℝ} (hz : 0 ≤ Z) {c : ℕ} (hc : 0 < c) :
    (∑ ℓ ∈ offsets Z, kweight c ℓ) ≤ 2*Z*(c.divisors.card:ℝ)/c := by
  have hh : ∀ ℓ ∈ offsets Z, ℓ ≠ 0 ∧ |ℓ| ≤ (⌊Z⌋₊:ℤ) := by
    intro ℓ h
    obtain ⟨hne,hb⟩ := mem_offsets.mp h
    refine ⟨hne,?_⟩
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (Nat.le_floor (by simpa using hb))
  unfold kweight
  rw [← sum_div]
  exact div_le_div_of_nonneg_right ((ExtS.ell_sum hc hh).trans
    (by have := Nat.floor_le hz; gcongr)) (Nat.cast_nonneg _)

theorem panel_total (hs : Held V S G) (hq : ∀ p ∈ S, p.1 ≤ 2*Q) (dual : Bool)
    {Z : ℝ} (hz : 0 ≤ Z) :
    (∑ ℓ ∈ offsets Z, ∑ d ∈ panels S dual V, kweight d.1 ℓ) ≤
      2*Z*(1+Real.log ((2*Q:ℕ):ℝ))^(2^3) := by
  have hm : ∀ d ∈ panels S dual V, d.1 ∈ Icc 1 (2*Q) :=
    fun _ h => (panel_arithmetic hs hq h).1
  rw [sum_comm,← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ExtS.c_sum Q) (by positivity : 0 ≤ 2*Z))
  rw [mul_sum]
  refine sum_le_sum fun c hc => ?_
  have hcp : 0 < c := (mem_Icc.mp hc).1
  let T := (panels S dual V).filter (fun d => d.1 = c)
  calc
    _ ≤ ∑ _ ∈ T, 2*Z*(c.divisors.card:ℝ)/c := by
      refine sum_le_sum fun d hd => ?_
      rw [(mem_filter.mp hd).2]
      exact offset_weight hz hcp
    _ ≤ (c.divisors.card:ℝ)^2 * (2*Z*(c.divisors.card:ℝ)/c) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast panel_fiber hs hq dual c) (by positivity)
    _ = _ := by ring

theorem palette_count (G : ℕ) :
    (Fintype.card (Palette G):ℝ) = (2:ℝ)^G.primeFactors.card := by
  simp [Palette]

#print axioms panel_arithmetic
#print axioms panel_fiber
#print axioms offset_weight
#print axioms panel_total
#print axioms palette_count
end PrimeGap37.PreS
end
