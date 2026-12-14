import Target168PreSSubbox

/-! Four simultaneous dyadic coordinates after fixing V,D. Use the
half-open shell in each coordinate so that every original modulus
pays once. See bilinear §2 and 186's local dyadic count in the
B1 proof, with the elementary inequality Real.natLog_le_logb. -/
open Finset Filter PrimeGap186
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Opening PeriodFront.Bilinear PeriodFront.Sieved

abbrev Bin := ℕ × ℕ × ℕ × ℕ
def index (F : ℕ → Member) (V D : Member → ℕ) (m : ℕ) : Bin :=
  (Nat.log 2 (F m).2,Nat.log 2 (F m).1,Nat.log 2 (V (F m)),Nat.log 2 (D (F m)))
def bins (T : Finset ℕ) (F : ℕ → Member) (V D : Member → ℕ) := T.image (index F V D)
def bucket (T : Finset ℕ) (F : ℕ → Member) (V D : Member → ℕ) (t : Bin) :=
  T.filter (fun m => index F V D m = t)

variable {x W G : ℕ} {γ : ℝ} {dual : Bool} {T : Finset ℕ} {F : ℕ → Member}
    {V D : Member → ℕ} {t : Bin}

theorem bucket_live (h : t ∈ bins T F V D) :
    bucket T F V D t ⊆ T ∧ (bucket T F V D t).Nonempty := by
  obtain ⟨m,hm,he⟩ := mem_image.mp h
  exact ⟨filter_subset _ _,m,mem_filter.mpr ⟨hm,he⟩⟩

theorem shell {n : ℕ} (hn : 0 < n) : 2^Nat.log 2 n ≤ n ∧ n < 2*2^Nat.log 2 n :=
  ⟨Nat.pow_log_le_self 2 hn.ne',by simpa only [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n⟩

theorem lengths (held : Held V (T.image F) G)
    (ht : ∀ m ∈ T.image F, retain x W γ dual m (V m) (D m))
    {n : ℕ} (hn : n ∈ T) :
    0 < (F n).2 ∧ 0 < (F n).1 ∧ 0 < V (F n) ∧ 0 < D (F n) ∧
    V (F n) ∣ (F n).1 ∧ D (F n) ∣ (F n).2 := by
  have hm := mem_image_of_mem F hn
  have h := held.primes _ hm
  have hr := Nat.pos_of_ne_zero h.of_mul_right.ne_zero
  have hq := Nat.pos_of_ne_zero h.of_mul_left.ne_zero
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hv,hd,_⟩ := ht _ hm
  exact ⟨hr,hq,Nat.pos_of_dvd_of_pos hv hq,Nat.pos_of_dvd_of_pos hd hr,hv,hd⟩

theorem shell_box (held : Held V (T.image F) G)
    (ht : ∀ m ∈ T.image F, retain x W γ dual m (V m) (D m)) (t : Bin) :
    DyadicIntegers ((bucket T F V D t).image F) V D
      (2^t.1) (2^t.2.1) (2^t.2.2.1) (2^t.2.2.2) := by
  refine ⟨by positivity,by positivity,by positivity,by positivity,?_,?_,?_,?_⟩
  all_goals
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨h,he⟩ := mem_filter.mp hn
    obtain ⟨hr,hq,hv,hd,_⟩ := lengths held ht h
    rw [←he]
  · exact shell hr
  · exact shell hq
  · exact shell hv
  · exact shell hd

def shellCap := 1 + 1 / Real.log 2

theorem shellCap_pos : 0 < shellCap := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold shellCap
  positivity

theorem count_bins (hx : Real.exp 1 ≤ (x:ℝ)) (held : Held V (T.image F) G)
    (ht : ∀ m ∈ T.image F, retain x W γ dual m (V m) (D m)) :
    ((bins T F V D).card:ℝ) ≤ shellCap^4 * (Real.log x)^4 := by
  have hx1 : 1 < x := by
    exact_mod_cast (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hx
  let B := range (Nat.log 2 x+1)
  have hc : (B.card:ℝ) ≤ shellCap*Real.log x := by
    have h := Real.natLog_le_logb x 2
    have hlog : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
    rw [Real.logb] at h
    unfold B shellCap
    rw [card_range,Nat.cast_add,Nat.cast_one]
    push_cast at h
    exact (add_le_add h hlog).trans_eq (by ring)
  have hs : bins T F V D ⊆ B ×ˢ B ×ˢ B ×ˢ B := by
    intro t h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨hr,hq,_,_,hv,hd⟩ := lengths held ht hn
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hi⟩ := ht _ (mem_image_of_mem F hn)
    have hn' : (F n).1*(F n).2 ≤ x := by
      have hu := level hx1 (Nat.mul_pos hq hr) (hi.tu.trans (by norm_num : (0.538654:ℝ) ≤ 1))
      simpa only [Real.rpow_one,Nat.floor_natCast] using hu
    have hq' := (Nat.le_mul_of_pos_right _ hr).trans hn'
    have hr' := (Nat.le_mul_of_pos_left _ hq).trans hn'
    have hb {m : ℕ} (h : m ≤ x) : Nat.log 2 m ∈ B :=
      mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h))
    exact mem_product.mpr ⟨hb hr',mem_product.mpr ⟨hb hq',mem_product.mpr
      ⟨hb ((Nat.le_of_dvd hq hv).trans hq'),hb ((Nat.le_of_dvd hr hd).trans hr')⟩⟩⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,card_product,card_product,← mul_pow]
  push_cast
  exact le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 4)

theorem split_moduli (T : Finset ℕ) (F : ℕ → Member) (V D : Member → ℕ)
    (α β : ℕ →₀ ℂ) (a : ℕ) :
    ∑ m ∈ T, ‖fullDiscrepancy (finiteConvolution α β) m a‖ =
      ∑ t ∈ (bins T F V D).attach, ∑ m ∈ bucket T F V D t.val,
        ‖fullDiscrepancy (finiteConvolution α β) m a‖ := by
  rw [← sum_fiberwise_of_maps_to
    (show ∀ m ∈ T, index F V D m ∈ bins T F V D from fun m hm => mem_image_of_mem _ hm),
    ←sum_attach (bins T F V D)]
  rfl

#print axioms bucket_live
#print axioms shell
#print axioms lengths
#print axioms shell_box
#print axioms shellCap_pos
#print axioms count_bins
#print axioms split_moduli
end PrimeGap37.PreS
end
