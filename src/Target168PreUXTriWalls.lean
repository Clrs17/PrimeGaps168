import Target168PreUXTriTensor
import Target168PreFinePrice
import Target168PreSlipPrice
/-! Same smooth axis, same short tag. The two actual values in
every complete colour are within a multiplicative O(1/R). If the
coarse test changes, a divisor of the integer being charged lies
in a thin interval at one of the six fixed ends of that block. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreThree
open ExtP (labelProd)
open GateAuditCenter (Test)
open Helmert.Box (Owner)
set_option maxHeartbeats 1800000
variable {x A R m n j k u v : ℕ} {i : Owner} {T : Test} {s : TriKey}
variable {b t t' : Coords} {y : ShortTag}

theorem sample_ratio (hR : 44 ≤ R) (hu : sample R j u ≠ 0) (hv : sample R j v ≠ 0) :
    (u:ℝ) ≤ (1+2/(R:ℝ))^2 * v := by
  have h1 : 1 ≤ R := by omega
  have ht := zero_lt_one.trans (theta_range h1).1
  have hh := (div_lt_iff₀ ht).mp (present h1 hv).1
  refine ((present h1 hu).2.le.trans (mul_le_mul_of_nonneg_left hh.le ht.le)).trans ?_
  rw [mul_left_comm,←sq,mul_comm (v:ℝ)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le ?_ _) (Nat.cast_nonneg _)
  exact add_le_add_right (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) _

theorem complete_ratio (hR : 44 ≤ R) (ht : t ∈ gridPoints R b) (hw : t' ∈ gridPoints R b)
    (y : ShortTag) (j : Fin 3) :
    ((rejoin y t).2 j:ℝ) ≤ (1+44/(R:ℝ))*((rejoin y t').2 j:ℝ) := by
  have aux (d : ℕ) {c u v : ℕ} (hu : sample R c u ≠ 0) (hv : sample R c v ≠ 0) :
      ((d*u:ℕ):ℝ) ≤ (1+44/(R:ℝ))*((d*v:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((sample_ratio hR hu hv).trans
      (mul_le_mul_of_nonneg_right (power_budget hR (by decide : 2 ≤ 11))
        (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  obtain ⟨ha,hb,hc⟩ := grid_data ht
  obtain ⟨hd,he,hf⟩ := grid_data hw
  fin_cases j
  · exact aux y.2.1 ha hd
  · exact aux y.2.2.1 hb he
  exact aux y.2.2.2 hc hf

theorem represented_ratio (hR : 44 ≤ R) (ht : t ∈ gridPoints R b) (hw : t' ∈ gridPoints R b)
    (y : ShortTag) : (represented y t:ℝ) ≤ (1+44/(R:ℝ))*(represented y t':ℝ) := by
  obtain ⟨ha,hb,hc⟩ := grid_data ht
  obtain ⟨hd,he,hf⟩ := grid_data hw
  have h1 := sample_ratio hR ha hd
  have h2 := sample_ratio hR hb he
  have h3 := sample_ratio hR hc hf
  unfold represented
  push_cast
  rw [mul_left_comm (1+44/(R:ℝ))]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul (mul_le_mul h1 h2 (by positivity)
    (by positivity)) h3 (by positivity) (by positivity)).trans ?_) (by positivity)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (power_budget hR (by decide : 6 ≤ 11)) (by positivity))

theorem strong_between (hu : u ∈ strongSlab A x j) (hv : v ∈ strongSlab A x j)
    (h1 : u ≤ m) (h2 : m ≤ v) : m ∈ strongSlab A x j := by
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,_⟩ := mem_filter.mp hv
  obtain ⟨_,h3⟩ := mem_filter.mp hu
  obtain ⟨h4,h5⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hu'.le.trans h1,h2.trans (mem_Icc.mp h4).2⟩,?_⟩,hu'.trans_le h1⟩
  exact le_antisymm (((bin_mono A) h2).trans_eq h5) (h3 ▸ (bin_mono A) h1)

theorem strong_change (hu : u ∈ strongSlab A x j) (hv : v ∉ strongSlab A x j)
    (h1 : (u:ℝ) ≤ (1+44/(R:ℝ))*v) (h2 : (v:ℝ) ≤ (1+44/(R:ℝ))*u) :
    ∃ Y ∈ ({lo (strongSlab A x j),hi (strongSlab A x j)} : Finset ℕ),
      Y ∈ strongSlab A x j ∧ |(v:ℝ)-Y| ≤ 44/(R:ℝ)*Y := by
  have hh : (strongSlab A x j).Nonempty := ⟨_,hu⟩
  rw [lo,hi,dite_eq_left hh,dite_eq_left hh]
  have hl := min'_le _ _ hu
  have hu' := le_max' _ _ hu
  by_cases h : v < (strongSlab A x j).min' hh
  · refine ⟨_,mem_insert_self _ _,min'_mem _ hh,?_⟩
    have ht := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le)
      (show (0:ℝ) ≤ 44/(R:ℝ) by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h.le))]
    linarith [Nat.cast_le (α:=ℝ) |>.mpr hl]
  have ht : (strongSlab A x j).max' hh < v :=
    lt_of_not_ge fun h3 => hv (strong_between (min'_mem _ hh) (max'_mem _ hh) (le_of_not_gt h) h3)
  refine ⟨_,mem_insert_of_mem (mem_singleton_self _),max'_mem _ hh,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ht.le))]
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu')
    (show (0:ℝ) ≤ 1+44/(R:ℝ) by positivity)]

def triEnds (x A : ℕ) (s : TriKey) : Finset ℝ :=
  (univ : Finset (Fin 3)).biUnion fun j =>
    (({lo (strongSlab A x (s.2 j)),hi (strongSlab A x (s.2 j))} : Finset ℕ).image
      fun n : ℕ => (n:ℝ))

theorem triEnds_count (x A : ℕ) (s : TriKey) : (triEnds x A s).card ≤ 6 := by
  refine card_biUnion_le.trans ?_
  refine le_trans (b:=∑ _ : Fin 3, 2) (sum_le_sum fun j _ => card_image_le.trans ?_) (by simp)
  exact (card_insert_le (lo (strongSlab A x (s.2 j))) {hi (strongSlab A x (s.2 j))}).trans (by simp)


theorem slip_gap (hx : 168 ≤ x) (hR : 44 ≤ R) (hm : m ∈ Icc 1 (3*x))
    (hn : n ∈ ExtY.interval i x) (ht : t ∈ gridPoints R b) (hw : t' ∈ gridPoints R b)
    (he : represented y t = m) (hf : represented y t' = n) :
    |(m:ℝ)-n| ≤ 132/(R:ℝ)*x := by
  have h1 := represented_ratio hR ht hw y
  have h2 := represented_ratio hR hw ht y
  rw [he,hf] at h1 h2
  have h3 : (m:ℝ) ≤ 3*x := by exact_mod_cast (mem_Icc.mp hm).2
  have h4 : (n:ℝ) ≤ 2*x := by exact_mod_cast (window_bounds hn hx).2
  have h5 : (0:ℝ) ≤ 44/(R:ℝ) := by positivity
  rw [show 132/(R:ℝ) = 3*(44/(R:ℝ)) by ring]
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left h3 h5],
    by linarith [mul_le_mul_of_nonneg_left (h4.trans
      (by linarith [Nat.cast_nonneg (α:=ℝ) x] : (2:ℝ)*x ≤ 3*x)) h5]⟩

theorem slip_source (hx : 168 ≤ x) (hR : 44 ≤ R) (hm : m ∈ Icc 1 (3*x))
    (h : unhitCubes T i x A R s m ≠ 0) :
    ∃ n ∈ ExtY.interval i x, |(m:ℝ)-n| ≤ 132/(R:ℝ)*x := by
  rw [cube_expansion] at h
  obtain ⟨b,_,h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y,_,h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨t,ht,h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  split at h3
  next h4 =>
    obtain ⟨w,hw,n,hn,hz⟩ := h4.1
    exact ⟨n,hn,slip_gap hx hR hm hn ht hw h4.2 (rejoin_prod hz)⟩
  exact (h3 rfl).elim

theorem co_edge_window (D : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ A : ℕ, 44 ≤ A →
    ∀ u Y : ℕ, bin A u = bin A Y → (x:ℝ)^(0.126:ℝ)/4 < u → (u:ℝ) < (x:ℝ)^(0.43662:ℝ) →
    Real.log x^D ≤ Y ∧ (Y:ℝ) ≤ (x:ℝ)^(0.45:ℝ) := by
  filter_upwards [PreX.power_log (by norm_num : (0:ℝ)<0.126) 8 (by norm_num) D,
    PreX.power_log (by norm_num : (0.43662:ℝ)<0.45) 2 (by norm_num) 0] with x h1 h2
  intro A hA u Y he hu hv
  rw [Real.rpow_zero,mul_one] at h1
  rw [pow_zero,mul_one] at h2
  have h3 : Real.log x^D ≤ PreX.logCap x^D :=
    pow_le_pow_left₀ (Real.log_natCast_nonneg _) (by unfold PreX.logCap; linarith) _
  have h4 : (2:ℝ) ≤ A := by exact_mod_cast (show 2 ≤ A by omega)
  have h5 : (1:ℝ)+2/(A:ℝ) ≤ 2 := by
    linarith [(div_le_iff₀ (show (0:ℝ) < A by positivity)).mpr
      (show (2:ℝ) ≤ 1*A by simpa using h4)]
  have h6 := (bin_rel (by omega : 4 ≤ A) he).2.trans
    (mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _))
  have h7 := (bin_rel (by omega : 4 ≤ A) he.symm).2.trans
    (mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _))
  constructor <;> linarith

theorem current_dvd (y : ShortTag) (t : Coords) (j : Fin 3) :
    (rejoin y t).2 j ∣ represented y t := by
  rw [←free_product]
  apply dvd_mul_of_dvd_right
  rw [mul_assoc]
  fin_cases j
  · exact dvd_mul_right _ _
  · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem axis_window (hl : ExtY.Legal T j k) (ha : height T ≤ 0.43662)
    (hx : 168 ≤ x) (hA : 44 ≤ A) (hs : s ∈ activeTriples T i x A)
    (hy : y ∈ shortPool T i x A s) (hm : m ∈ ExtY.interval i x)
    (hz : rejoin y t ∈ coreTags x A m s) (c : Fin 3) :
    (x:ℝ)^(0.126:ℝ)/4 < (rejoin y t).2 c ∧ ((rejoin y t).2 c:ℝ) < (x:ℝ)^(0.43662:ℝ) := by
  obtain ⟨hp,_,_,_,_,_,hg⟩ := active_geometry hl hx hA hs hm hz
  have h1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have h2 : (1:ℝ) ≤ labelProd (rejoin y t).1 := by exact_mod_cast (mem_Icc.mp hp).1
  refine ⟨?_,((le_mul_of_one_le_left (Nat.cast_nonneg _) h2).trans_lt (hg c)).trans_le
    (Real.rpow_le_rpow_of_exponent_le h1 ha)⟩
  obtain ⟨h3,h4,h5⟩ := original_free hl hx hA hs hy hm hz
  obtain ⟨_,hd,he,hf⟩ := in_pool hy
  have aux {a d : ℕ} (h : freeRange x (height T) a) (hd : 0 < d) :
      (x:ℝ)^(0.126:ℝ)/4 < ((d*a:ℕ):ℝ) := by
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1
      (show (0.126:ℝ) ≤ 1-2*height T by linarith)) (by norm_num)).trans_lt ?_
    exact h.1.trans_le (Nat.cast_le.mpr (Nat.le_mul_of_pos_left a hd))
  fin_cases c
  · exact aux h3 (short_pos hd)
  · exact aux h4 (short_pos he)
  exact aux h5 (short_pos hf)

theorem coarse_false (hx : 168 ≤ x) (hR : 44 ≤ R) (hm : m ∈ ExtY.interval i x)
    (h : unhitColumn T i x A s m - unhitCubes T i x A R s m ≠ 0) :
    ∃ b y t, y ∈ shortPool T i x A s ∧ t ∈ gridPoints R b ∧ meets i x A R s b y ∧
      represented y t = m ∧ ∃ j, (rejoin y t).2 j ∉ strongSlab A x (s.2 j) := by
  rw [unhit_sample hx (by omega : 1 ≤ R) hm,exactSample,cube_expansion,←sum_sub_distrib] at h
  obtain ⟨b,_,h1⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [←sum_sub_distrib] at h1
  obtain ⟨y,hy,h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  rw [←sum_sub_distrib] at h2
  obtain ⟨t,ht,h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  by_cases hz : rejoin y t ∈ coreTags x A m s
  · exact (h3 (by rw [ite_eq_left hz,ite_eq_left (exact_on hm ht hz),sub_self])).elim
  rw [ite_eq_right hz] at h3
  split at h3
  next h4 =>
    have h5 := (window_bounds hm hx).1
    exact ⟨b,y,t,hy,ht,h4.1,h4.2,not_forall.mp fun hf => hz (reverse_on (by omega) hy h4.2 hf)⟩
  exact (h3 (sub_self _)).elim

theorem coarse_edge (hl : ExtY.Legal T j k) (ha : height T ≤ 0.43662) (i : Owner) (D : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ A R : ℕ, 44 ≤ A → 44 ≤ R → ∀ s ∈ activeTriples T i x A,
      ∀ m ∈ ExtY.interval i x, unhitColumn T i x A s m - unhitCubes T i x A R s m ≠ 0 →
      ∃ Y ∈ triEnds x A s, ∃ d : ℕ, d ∣ m ∧ Real.log x^D ≤ Y ∧ Y ≤ (x:ℝ)^(0.45:ℝ) ∧
        |(d:ℝ)-Y| ≤ 44/(R:ℝ)*Y := by
  filter_upwards [co_edge_window D,eventually_ge_atTop 168] with x hY hx
  intro A R hA hR s hs m hm h
  obtain ⟨b,y,t,hy,ht,⟨w,hw,n,hn,hz⟩,he,c,hc⟩ := coarse_false hx hR hm h
  have hh := core_strong (window_bounds hn hx).2 hz c
  obtain ⟨Y,h1,h2,h3⟩ := strong_change hh hc (complete_ratio hR hw ht y c)
    (complete_ratio hR ht hw y c)
  have h4 := ((mem_filter.mp (mem_filter.mp hh).1).2).trans
    ((mem_filter.mp (mem_filter.mp h2).1).2).symm
  have h5 := axis_window hl ha hx hA hs hy hn hz c
  obtain ⟨h6,h7⟩ := hY A hA _ Y h4 h5.1 h5.2
  refine ⟨(Y:ℝ),mem_biUnion.mpr ⟨c,mem_univ _,mem_image_of_mem (fun n : ℕ => (n:ℝ)) h1⟩,
    (rejoin y t).2 c,?_,h6,h7,h3⟩
  exact he ▸ current_dvd y t c

#print axioms strong_change
#print axioms triEnds_count
#print axioms slip_source
#print axioms coarse_false
#print axioms coarse_edge
end PrimeGap37.PreUX
