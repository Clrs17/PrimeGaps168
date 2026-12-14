import Target168PreSTagSW

/-! All four tagged indices, one orientation per real cell, and the
entire true modulus range. Retain the unrestricted coefficient column
separately from these crossing keys. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreTag
open PeriodFront.Outer
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open GateAuditCenter (Test)
open RoughLabel (a lam)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
variable {k j l : ℕ}

theorem one_orientation (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal (.single k) j l) (i : Owner) (e κ : ℕ) (o : Bool) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (col : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) col r →
      ∀ w, live k i e o x w →
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (entry k x (resolution e x) w.1 w.2.key) q r|) ≤ D*x/(Real.log x)^(39+κ) := by
  have hk : k < 18 := hl.2.2.2.1
  obtain ⟨u,v⟩ := oriented hk i e o
  obtain ⟨D,hD,h⟩ := PreS.high_separated hDK u κ
  obtain ⟨B,hB,hb⟩ := through_b1 hl v (b1_size hk i e o) κ
  refine ⟨B+D,by positivity,?_⟩
  filter_upwards [h,hb,PreTag.count k i e hk,eventually_ge_atTop 168] with x hd hlow hr hx
  intro col r ha w hw
  obtain ⟨_,_,_,hn,hN,_⟩ := cell_size hk hx hw
  have hx1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx0 := zero_lt_one.trans hx1
  have hp := (Real.rpow_pos_of_pos hx0 _).trans_le hn
  have hγ := (Real.le_logb_iff_rpow_le hx1 hp).mpr hn
  have hγ' := (Real.logb_le_iff_le_rpow hx1 hp).mpr hN
  have hc := as_conv hr.1 hx hw
  have h1 := hlow i col r ha w hw _ _ hc
  have h2 := hd (.single k) i j l hl col r ha w hw (Real.logb x (N x w.2))
    (Real.rpow_logb hx0 hx1.ne' hp).symm
    (by rw [←height_row,height_single]; linarith only [hγ]) (by linarith only [hγ']) _ _ hc
  rw [add_mul,add_div]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  unfold PreU.b1Moduli PreX.aboveB1
  simp only [←not_le]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

def cost (k : ℕ) (i : Owner) (j l x R r : ℕ) :=
  ∑ t ∈ family k i x R, ∑ q ∈ PreX.moduli i j l x,
    PreX.weight q * |discrepancy (Icc 1 (3*x)) (entry k x R t.1 t.2) q r|

theorem all_marked (hDK : ExtR5.DeligneKatzRankFour 19)
    (hl : Legal (.single k) j l) (i : Owner) (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (ω : Colour x (Mass.W H x) i) (r : ℕ), Projects (root x) ω r →
      cost k i j l x (resolution e x) r ≤ C*x/(Real.log x)^39 := by
  have hk : k < 18 := hl.2.2.2.1
  obtain ⟨D,hD,hf⟩ := one_orientation hDK hl i e (accuracy e) false
  obtain ⟨C,_,hg⟩ := one_orientation hDK hl i e (accuracy e) true
  refine ⟨max D C,lt_max_of_lt_left hD,?_⟩
  filter_upwards [hf,hg,PreTag.count k i e hk,eventually_gt_atTop 1] with x hd hc hr hx
  intro col r ha
  have hlog := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)
  have hkey (t : Σ _ : ℕ, ℕ) (ht : t ∈ family k i x (resolution e x)) :
      (∑ q ∈ PreX.moduli i j l x, PreX.weight q * |discrepancy (Icc 1 (3*x))
        (entry k x (resolution e x) t.1 t.2) q r|) ≤ max D C*x/(Real.log x)^(39+accuracy e) := by
    obtain ⟨o,w,hw,h1,h2⟩ := witness ht
    rw [←h1,←h2]
    cases o
    · exact (hd col r ha w hw).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left D C) (Nat.cast_nonneg _)) (by positivity))
    exact (hc col r ha w hw).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right D C) (Nat.cast_nonneg _)) (by positivity))
  refine (sum_le_sum hkey).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hr.2 (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

def loose (k x R b : ℕ) :=
  attachP (fibre k x R b) (freeCoeff (tagHead k x R b) ((x:ℝ)^lam k) ((x:ℝ)^a k))
def looseColumn (k x R : ℕ) (m : ℕ) :=
  ∑ b ∈ tags k x R, conv (loose k x R b) (fun _ => 1) m

theorem family_split (k : ℕ) (i : Owner) (x R b m : ℕ) :
    (∑ u ∈ index k i x R b, entry k x R b u m) =
      ∑ c ∈ PreUX.cells ((x:ℝ)^lam k) R, ∑ u ∈ boxes i R x (first k x R b c),
        box R x (first k x R b c) (second k x R b c) u m := by
  have hinj : Function.Injective PreUX.encode := Function.LeftInverse.injective dec_enc
  rw [index,keys,sum_image hinj.injOn,PreUX.panel,sum_sigma]
  simp only [entry,dec_enc]
  rfl

theorem joint_inside {x R m : ℕ} {i : Owner} (k : ℕ)
    (hx : 168 ≤ x) (hm : m ∈ interval i x) :
    (∑ t ∈ family k i x R, entry k x R t.1 t.2 m) + looseColumn k x R m =
      markBoth k x R m := by
  have hm' : 0 < m := lt_of_lt_of_le (by omega : 0 < x) (window_bounds hm hx).1
  rw [mark_joint k x R hm',family,sum_sigma,looseColumn,←sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [family_split,jointColumn]
  exact congrArg (· + conv (loose k x R b) (fun _ => 1) m)
    (sum_congr rfl fun _ _ => box_sum_inside _ _ R hx hm)

#print axioms one_orientation
#print axioms all_marked
#print axioms family_split
#print axioms joint_inside
end PrimeGap37.PreTag
end
