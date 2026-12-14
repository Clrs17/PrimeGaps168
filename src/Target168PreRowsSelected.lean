import Target168PreRowsDyadic
/-! Exact use of the peeled T selector and the fixed-interval estimate 8.28.
For each projected modulus take one original witness before applying 8.28. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreRegular
open PreRows
variable {g e N : ℕ} {ι : Type*} {V U W C0 M B C : ℝ} {K : ℕ}
  {I : Finset ι} {σ : ι → Sample g e} {j : ∀ p : ℕ, (ZMod p)ˣ}
  {ρ : ∀ i, UnitAt (modulus (σ i))}
set_option maxHeartbeats 2300000

theorem tv_available {P : ExtT.Physical} {H u s l m d b : ℝ}
    (S : ExtT.SixthSelection P H u s l m d) (h : PreTV.Fourier) (r₂ : ℕ+)
    (x : Sample g e) (hu : PreTV.Leg.U S h r₂ = x.u.val)
    (hg : PreTV.Leg.g S h r₂ = g) (hb : (h.b P:ℝ) = b)
    (hm : 0 ≤ m) (hd : 0 ≤ ExtT.sixthE H u s l m) :
    ∃ D, available ((P.x:ℝ)^m)
      (b*g*(P.x:ℝ)^(ExtT.sixthE H u s l m)*((P.x:ℝ)^m)^(-(6:ℝ)/7))
      (f x) (modulus x) D := by
  let c := (e:ℤ) * x.c₀
  have hf : PreTV.Leg.f S h r₂ c = f x := by
    rw [PreTV.Leg.f,hu,f]
    simp only [c,Int.natAbs_mul,Int.natAbs_natCast]
  have hpos : 0 < PreTV.Leg.selected S h r₂ c := P.divisor_pos _
  refine ⟨PreTV.Leg.selected S h r₂ c,hpos,?_,?_,?_⟩
  · have hs := PreTV.Leg.selected_dvd S h r₂ c
    rw [hu,hf] at hs
    exact hs
  · rw [← PreTV.index_rpow P hpos]
    exact Real.rpow_le_rpow_of_exponent_le (PreTV.base_gt_one P).le
      (le_trans (PreTV.Leg.selected_size S h r₂ c).2 (by linarith))
  · have hs := PreTV.selected_cost S h r₂ c hd
    dsimp only at hs
    rw [PreTV.Leg.bgf,hf,hg,Nat.cast_mul,Nat.cast_mul,hb] at hs
    apply hs.trans_eq
    rw [← Real.rpow_mul (PreTV.base_pos P).le,
      show m*(-(6:ℝ)/7) = -(6*m/7) by ring,← mul_assoc, mul_assoc (b*g),
      ← Real.rpow_add (PreTV.base_pos P),← sub_eq_add_neg]
    ring

theorem Shell.projected (s : Shell I σ ρ j V U C0 W K)
    (hu : 0 < U) (hm : 0 < M) (hb : 0 ≤ B) (hc : 0 ≤ C) (L : Finset ℕ)
    (hsy : SY828 L M U C)
    (hs : ∀ i ∈ I, ∃ D, available M B (f (σ i)) (modulus (σ i)) D)
    (F : ℕ) (hf : 0 < F) :
    selectedMoment L (family I σ F) ≤ binFee M C * F * baseMoment U M B := by
  apply PreRegular.projected _ hu hm hb hc hf hsy
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  obtain ⟨h,hf'⟩ := mem_filter.mp hi
  rw [← hf',← Nat.cast_mul,f_modulus]
  exact ⟨Squarefree.squarefree_of_dvd (f_modulus (σ i) ▸ dvd_mul_left _ _) (s.sq i h),
    s.lu i h,(s.win i h).u,hs i h⟩

theorem Shell.two_families (s : Shell I σ ρ j V U C0 W K)
    (hu : 0 < U) (hm : 0 < M) (hb : 0 ≤ B) (hc : 0 ≤ C) (L : Finset ℕ)
    (hsy : SY828 L M U C)
    (hs : ∀ i ∈ I, ∃ D, available M B (f (σ i)) (modulus (σ i)) D)
    (d : Sector) (hd : d ∈ sectors I σ) :
    Real.sqrt (selectedMoment L (left I σ d) * selectedMoment L (right I σ d)) ≤
      binFee M C *((d.2.1:ℝ)*d.2.2)*baseMoment U M B := by
  have hp := (sectors_pos I σ d hd).2
  have h1 := s.projected hu hm hb hc L hsy hs _ hp.1
  have h2 := s.projected hu hm hb hc L hsy hs _ hp.2
  have hbase : 0 ≤ baseMoment U M B := by unfold baseMoment; positivity
  have hfee : 0 ≤ binFee M C := by unfold binFee; positivity
  have h1' := h1.trans (le_mul_of_one_le_right (by positivity)
    (show (1:ℝ) ≤ d.2.2 by exact_mod_cast hp.2))
  have h2' := h2.trans (le_mul_of_one_le_right (by positivity)
    (show (1:ℝ) ≤ d.2.1 by exact_mod_cast hp.1))
  have h3 := mul_le_mul h1' h2'
    (show 0 ≤ selectedMoment L (family I σ d.2.2) from sum_nonneg (fun _ _ => sq_nonneg _))
    (by positivity)
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,h3.trans_eq (by ring)⟩

theorem selected_paid (s : Shell I σ ρ j V U C0 W K)
    (m : Fin N → ℕ) (hm : Function.Injective m)
    (hg : 0 < g) (he : 0 < e) (hv : 0 < V) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W)
    {H b δ : ℝ} (hH : 0 < H) (hM : 0 < M) (hb : 0 < b) (hd : 0 < δ)
    (hZ : V*H^2 = U^2/W/g) (hC : 0 ≤ C)
    (hsy : SY828 (interval m) M U C)
    (hs : ∀ i ∈ I, ∃ D, available M (b*g*δ*M^(-(6:ℝ)/7)) (f (σ i)) (modulus (σ i)) D) :
    PreHit.part I σ (fun i => X m (σ i) (ρ i)) false C0 H V U ≤
      fee K (binFee M C) * regular M C0 U W b g e δ :=
  part_paid s m hm hg he hv hu hc hw hH hM hb hd hZ (by unfold binFee; positivity)
    (s.two_families hu hM (by positivity) hC _ hsy hs)

end PrimeGap37.PreRegular
end
