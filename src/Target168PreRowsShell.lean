import Target168PreRowsPart
/-! The true dyadic input for the nondegenerate sector at 80:1626–1659.
The four divisor counts are evaluated at the actual nonzero integers in
each pair. They are not bounds on a direction count. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreRegular
open PreRows
variable {g e N : ℕ} {ι : Type*} {V U W C0 : ℝ} {K : ℕ}
  {I : Finset ι} {σ : ι → Sample g e} {j : ∀ p : ℕ, (ZMod p)ˣ}
  {ρ : ∀ i, UnitAt (modulus (σ i))}
set_option maxHeartbeats 2300000

structure Shell (I : Finset ι) (σ : ι → Sample g e)
    (ρ : ∀ i, UnitAt (modulus (σ i))) (j : ∀ p : ℕ, (ZMod p)ˣ)
    (V U C0 W : ℝ) (K : ℕ) : Prop where
  inj : Set.InjOn σ I
  win : ∀ i ∈ I, PreHit.Window V U C0 (σ i)
  lu : ∀ i ∈ I, U ≤ 2*(σ i).u.val
  wc : ∀ i ∈ I, W ≤ ((σ i).s.val:ℝ)*g
  lc : ∀ i ∈ I, C0 ≤ ((σ i).c₀.natAbs:ℝ)
  sq : ∀ i ∈ I, Squarefree (σ i).u.val
  sign : ∀ i ∈ I, ∀ k ∈ I, sameSign (σ i) (σ k)
  row : ∀ i ∈ I, leg (σ i) (modulus (σ i)) j (ρ i)
  caps : ∀ i ∈ regularSet I σ, let x := σ i.1; let y := σ i.2
    (numerator x y).natAbs.divisors.card ≤ K ∧
    (direct x y).natAbs.divisors.card ≤ K ∧ (denom x y).divisors.card ≤ K ∧
    (PreHit.A x y * PreHit.A y x).divisors.card ≤ K

theorem Shell.regular (s : Shell I σ ρ j V U C0 W K)
    {d : Sector} {n : ℕ+ × ℕ+} {i : Ix ι} (hi : i ∈ cell I σ d n) :
    Regular V U C0 W K d n j (params σ ρ d n i) (σ i.1) (σ i.2) := by
  obtain ⟨h,hn⟩ := mem_filter.mp hi
  obtain ⟨h',hd⟩ := mem_filter.mp h
  obtain ⟨h1,h2,hs,hz,hc⟩ := mem_regular.mp h'
  obtain ⟨cap1,cap2,cap3,cap4⟩ := s.caps i h'
  subst d n
  refine ⟨hs,s.sign _ h1 _ h2,s.win _ h1,s.win _ h2,s.lu _ h1,s.lu _ h2,
    ?_,s.lc _ h1,s.lc _ h2,s.sq _ h1,s.sq _ h2,hc,hz,rfl,rfl,rfl,?_,?_,
    cap1,cap2,cap3,cap4⟩
  · rw [Nat.cast_mul]
    exact s.wc _ h1
  · simpa only [params,mods,reindex_self] using s.row _ h1
  · simpa only [params,mods,reindex_self] using s.row _ h2

theorem Shell.norm (s : Shell I σ ρ j V U C0 W K)
    (hg : 0 < g) (he : 0 < e) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W)
    (d : Sector) (n : ℕ+ × ℕ+) :
    norm32 (cell I σ d n) (params σ ρ d n) ≤ dirK K * ((C0/d.1)^2*(U^2/W))^(2/3 : ℝ) *
      (directionFactor (C0/d.1) (e*(d.2.1 * (d.2.2:ℝ))) U W)^(1/3 : ℝ) *
      (gamma d.2.1 d.2.2 n:ℝ)^(1/3 : ℝ) := by
  apply regular_norm (cell I σ d n) (fun i => σ i.1) (fun i => σ i.2) (params σ ρ d n)
    hg he hu hc hw (fun _ hi => s.regular hi)
  exact (inj_regular I σ s.inj).mono (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1)

def fee (K : ℕ) (L : ℝ) :=
  dirK K * ((4*pSum (3/2))^(2/3 : ℝ)*L^(1/3 : ℝ)) *
    (pSum (4/3) * (pSum (7/3))^2)

theorem part_paid (s : Shell I σ ρ j V U C0 W K)
    (m : Fin N → ℕ) (hm : Function.Injective m)
    (hg : 0 < g) (he : 0 < e) (hv : 0 < V) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W)
    {H M b δ L : ℝ} (hH : 0 < H) (hM : 0 < M) (hb : 0 < b) (hd : 0 < δ)
    (hZ : V*H^2 = U^2/W/g) (hL : 0 ≤ L)
    (hsel : ∀ d ∈ sectors I σ, Real.sqrt
      (selectedMoment (interval m) (left I σ d) * selectedMoment (interval m) (right I σ d)) ≤
        L*((d.2.1:ℝ)*d.2.2)*baseMoment U M (b*g*δ*M^(-(6:ℝ)/7))) :
    PreHit.part I σ (fun i => X m (σ i) (ρ i)) false C0 H V U ≤
      fee K L * regular M C0 U W b g e δ := by
  rw [part_eq I σ m hm ρ C0 H V U]
  exact sum_slices _ _ _ _ _ _ hc hv hu hw hM hb (by exact_mod_cast hg) (by exact_mod_cast he)
    hd hH rfl hZ hL (mul_nonneg (by norm_num) (pSum_nonneg _)) (dirK_nonneg K)
    (sectors_pos I σ) (fun d _ n _ => s.norm hg he hu hc hw d n)
    (actual_gamma I σ hu s.win) hsel

end PrimeGap37.PreRegular
end

