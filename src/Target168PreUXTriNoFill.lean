import Target168PreUXTriTensor

/-! target168_last_solution.md §§1–3, using the actual larger-colour
anchor in §1 twice. For a pair (u,v) the two inequalities against
the third colour w can both be used alongside the cross comparisons
against one another. Their weighted product rules out the putative
backfill branch on every live label, including coarse endpoint bins. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreThree
open ExtP (labelProd)
open GateAuditCenter (Test)
open Helmert.Box (Owner)
set_option maxHeartbeats 2000000
variable {x A R m n j k u v w d e P U V : ℕ} {i : Owner} {T : Test} {s : TriKey}
variable {b t : Coords} {y : ShortTag} {a l : ℝ}

theorem both_bounds (hA : 4 ≤ A) (hp : P ∈ Icc 1 (2*x)) (hv : v ∈ Icc 1 (2*x))
    (hw : w ∈ Icc 1 (2*x)) (hv' : (P:ℝ)*v < (x:ℝ)^a) (hw' : (P:ℝ)*w < (x:ℝ)^a)
    (hd : d ∈ parts x a l (anchor A x P v w) u) :
    (d:ℝ)*(P*v) ≤ 4*(x:ℝ)^a ∧ (d:ℝ)*(P*w) ≤ 4*(x:ℝ)^a := by
  have hJ := (anchor_range A hp hv hw hv' hw').1
  have h1 := ((lt_div_iff₀ hJ).mp (mem_filter.mp (mem_filter.mp hd).1).2).le
  have h2 : (d:ℝ)*(4*anchor A x P v w) ≤ 4*(x:ℝ)^a := by linarith
  refine ⟨(mul_le_mul_of_nonneg_left (anchor_rel hA hp hv w) (Nat.cast_nonneg d)).trans h2,?_⟩
  have h := anchor_rel hA hp hw v
  rw [show anchor A x P w v = anchor A x P v w by rw [anchor,max_comm,←anchor]] at h
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)).trans h2

theorem nofill_budget :
    ∀ᶠ x : ℕ in atTop, ∀ a : ℝ, a ≤ 0.43662 → (4*(x:ℝ)^a)^9 ≤ (x:ℝ)^4 := by
  filter_upwards [eventually_gt_atTop 1,((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<0.07)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop ((4:ℝ)^9))] with x hx hh
  intro a ha
  have h : (1:ℝ) < x := by exact_mod_cast hx
  have h0 := zero_lt_one.trans h
  have h1 : (4:ℝ)^9 ≤ (x:ℝ)^(0.07:ℝ) := hh
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg x)]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [←Real.rpow_add h0,←Real.rpow_natCast (x:ℝ) 4]
  exact Real.rpow_le_rpow_of_exponent_le h.le (by push_cast; linarith)

theorem nofill_pair (hx : 1 < x) (hA : 4 ≤ A) (hR : 1 ≤ R) (hp : P ∈ Icc 1 (2*x))
    (hu : u ∈ Icc 1 (2*x)) (hv : v ∈ Icc 1 (2*x)) (hw : w ∈ Icc 1 (2*x))
    (hu' : (P:ℝ)*u < (x:ℝ)^a) (hv' : (P:ℝ)*v < (x:ℝ)^a) (hw' : (P:ℝ)*w < (x:ℝ)^a)
    (hm : x ≤ P*(u*v*w)) (hd : d ∈ parts x a l (anchor A x P v w) u)
    (he : e ∈ parts x a l (anchor A x P u w) v)
    (hd' : u = d*U) (he' : v = e*V)
    (hU : sample R j U ≠ 0) (hV : sample R k V ≠ 0)
    (hbudget : (4*(x:ℝ)^a)^9 ≤ (x:ℝ)^4) :
    (x:ℝ)^a ≤ center R j*center R k := by
  obtain ⟨h1,h2⟩ := both_bounds hA hp hv hw hv' hw' hd
  obtain ⟨h3,h4⟩ := both_bounds hA hp hu hw hu' hw' he
  have hp1 : (1:ℝ) ≤ P := by exact_mod_cast (mem_Icc.mp hp).1
  have ht := zero_lt_one.trans (theta_range hR).1
  have hc : 0 ≤ center R j := (pow_pos ht _).le
  have hx0 : (0:ℝ) < x := by exact_mod_cast (zero_lt_one.trans hx)
  by_contra! hsmall
  have h5 : (U:ℝ)*V < 4*(x:ℝ)^a := by
    refine (mul_le_mul (sample_size hR hU).2 (sample_size hR hV).2 (by positivity)
      (by positivity)).trans_lt ?_
    linarith
  have h6 : (x:ℝ) ≤ (P:ℝ)*(u*v*w) := by exact_mod_cast hm
  have h7 : (x:ℝ)^4 ≤ (d:ℝ)*(P*v) * (e*(P*u)) * (d*(P*w))^2 * (e*(P*w))^2 * (U*V)^3 := by
    refine (pow_le_pow_left₀ hx0.le h6 4).trans ?_
    refine (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ (P:ℝ)^2 from one_le_pow₀ hp1)).trans_eq ?_
    rw [hd',he']; push_cast; ring
  have h8 : (d:ℝ)*(P*v) * (e*(P*u)) * (d*(P*w))^2 * (e*(P*w))^2 ≤ (4*(x:ℝ)^a)^6 := by
    have h := mul_le_mul (mul_le_mul (mul_le_mul h1 h3 (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) h2 2) (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) h4 2) (by positivity) (by positivity)
    exact h.trans_eq (by ring)
  have h9 := (mul_le_mul_of_nonneg_right h8 (show 0 ≤ ((U:ℝ)*V)^3 by positivity)).trans_lt
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h5 (by positivity) (by decide : 3 ≠ 0))
      (by positivity))
  exact (h7.trans_lt h9).not_ge (by rw [←pow_add]; exact hbudget)

theorem swap_anchor (A x P u v : ℕ) : anchor A x P u v = anchor A x P v u := by
  rw [anchor,max_comm,←anchor]

theorem kept_no_fill (hl : ExtY.Legal T j k) (ha : height T ≤ 0.43662) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ A R : ℕ, 44 ≤ A → 1 ≤ R →
    ∀ s ∈ activeTriples T i x A, ∀ b : Coords, (kept T i x A R s b).Nonempty →
    (x:ℝ)^height T ≤ center R b.1 * center R b.2.1 ∧
    (x:ℝ)^height T ≤ center R b.1 * center R b.2.2 ∧
    (x:ℝ)^height T ≤ center R b.2.1 * center R b.2.2 := by
  filter_upwards [eventually_ge_atTop 168,nofill_budget] with x hx hb
  rintro A R hA hR s hs b ⟨y,hy⟩
  obtain ⟨hy,t,ht,m,hm,hz⟩ := mem_filter.mp hy
  obtain ⟨hp,hu,he,h1,_,_,hg⟩ := active_geometry hl hx hA hs hm hz
  obtain ⟨hd,hf,hh⟩ := kept_parts hy hz
  obtain ⟨hU,hV,hW⟩ := grid_data ht
  have hx' : 1 < x := by omega
  have hA' : 4 ≤ A := by omega
  have hB := hb _ ha
  rw [←he] at h1
  have h2 := nofill_pair hx' hA' hR hp (hu 0) (hu 1) (hu 2) (hg 0) (hg 1) (hg 2) h1
    hd hf rfl rfl hU hV hB
  rw [swap_anchor] at hd
  have h3 := nofill_pair hx' hA' hR hp (hu 0) (hu 2) (hu 1) (hg 0) (hg 2) (hg 1)
    (h1.trans_eq (by ring)) hd hh rfl rfl hU hW hB
  rw [swap_anchor] at hf hh
  exact ⟨h2,h3,nofill_pair hx' hA' hR hp (hu 1) (hu 2) (hu 0) (hg 1) (hg 2) (hg 0)
    (h1.trans_eq (by ring)) hf hh rfl rfl hV hW hB⟩

#print axioms both_bounds
#print axioms nofill_budget
#print axioms nofill_pair
#print axioms kept_no_fill
end PrimeGap37.PreUX
