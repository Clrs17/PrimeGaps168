import Target168GateAuditCauchy
import Target168RoughHilbert
section



/-! target168_gateaudit_sel.md §1 and target168_uppercost_aux.md §1.
The original integer sel is exactly the 37-axis auxiliary. Expanding it
keeps the detected integer m and all its distinct prime factors. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditSel
open PrimeGap37.Helmert
open Box (Owner)
open RoughHilbert (G term sel sieve rough localTerm)
open GateAuditOrdinary (Arm cut radius indices aux)
noncomputable section
variable {W R b d e m p x : ℕ} {D : Finset ℕ}

def prodD (D : Finset ℕ) := ∏ p ∈ D, p
def primes (D : Finset ℕ) := ∀ p ∈ D, Nat.Prime p
def ratio (D : Finset ℕ) : ℝ := ∏ p ∈ D, ((p:ℝ)/(p-1:ℝ))
def hit (W R d : ℕ) := ∑ b ∈ (sieve W R).filter (d ∣ ·), term b
def signed (D : Finset ℕ) := (-1:ℝ)^D.card * (prodD D:ℝ)

theorem sieve_iff : b ∈ sieve W R ↔ b ≤ R ∧ Squarefree b ∧ b.Coprime W := by
  simp only [sieve,mem_filter,mem_range,Nat.lt_succ_iff]

theorem term_eq (hb : Squarefree b) : term b = 1/(Nat.totient b:ℝ) := by
  rw [Harmonic.totient_factor hb,term,prod_div_distrib,prod_const_one]

theorem term_nonneg (b : ℕ) : 0 ≤ term b := by
  apply prod_nonneg
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact div_nonneg zero_le_one (sub_nonneg.mpr h.le)

theorem denom_nonneg (W R : ℕ) : 0 ≤ G W R := sum_nonneg fun _ _ => term_nonneg _

theorem sieve_indices (x W : ℕ) (a : Arm) : sieve W (cut x a) = indices x W a := by
  ext b
  rw [sieve_iff,GateAuditOrdinary.indices_iff]
  exact ⟨fun h => ⟨⟨Nat.pos_of_ne_zero h.2.1.ne_zero,h.1⟩,h.2⟩,
    fun h => ⟨h.1.2,h.2⟩⟩

theorem same_G (x W : ℕ) (a : Arm) : G W (cut x a) = GateAuditOrdinary.G x W a := by
  rw [G,sieve_indices,GateAuditOrdinary.G]
  exact sum_congr rfl fun b hb => term_eq (GateAuditOrdinary.indices_iff.mp hb).2.1

theorem same_sel (x W n : ℕ) (i : Owner) (a : Arm) :
    sel W (cut x a) (n + Harmonic.shift i) = aux x W n i a := by
  rw [sel,sieve_indices,same_G,aux]
  congr 1
  refine sum_congr rfl fun b _ => prod_congr rfl fun p _ => ?_
  by_cases hp : p ∣ n + Harmonic.shift i <;> simp [localTerm,Harmonic.contrast,hp]

theorem prime_subset (h : D ⊆ m.primeFactors) : primes D := fun _ hp =>
  Nat.prime_of_mem_primeFactors (h hp)

theorem prodD_sf (h : primes D) : Squarefree (prodD D) := PrimeGap186.squarefree_prime_prod D h
theorem prodD_dvd (h : D ⊆ m.primeFactors) : prodD D ∣ m :=
  (prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd m)

theorem prodD_iff (hb : b ≠ 0) (h : primes D) :
    prodD D ∣ b ↔ D ⊆ b.primeFactors := by
  refine ⟨fun hd => ?_,prodD_dvd⟩
  have hs := Nat.primeFactors_mono hd hb
  rwa [prodD,Nat.primeFactors_prod h] at hs

theorem term_mul (h : Nat.Coprime d e) : term (d*e) = term d * term e := by
  rw [term,h.primeFactors_mul,prod_union h.disjoint_primeFactors]
  rfl

theorem multiple (hd : Squarefree d) (hw : Nat.Coprime d W) :
    e ∈ sieve (W*d) (R/d) ↔ d*e ∈ sieve W R := by
  rw [sieve_iff,sieve_iff,Nat.squarefree_mul_iff,Nat.coprime_mul_iff_left,
    Nat.coprime_mul_iff_right,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd.ne_zero),
    mul_comm e d,show Nat.Coprime e d ↔ Nat.Coprime d e from Nat.coprime_comm]
  simp only [hd,true_and]
  tauto

theorem hit_eq (R : ℕ) (hd : Squarefree d) (hw : Nat.Coprime d W) :
    hit W R d = term d * G (W*d) (R/d) := by
  rw [hit,G,mul_sum]
  symm
  refine sum_bij (fun e _ => d*e)
    (fun e he => mem_filter.mpr ⟨(multiple hd hw).mp he,dvd_mul_right _ _⟩)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.ne_zero) h) ?_ ?_
  · intro b hb
    obtain ⟨h1,e,rfl⟩ := mem_filter.mp hb
    exact ⟨e,(multiple hd hw).mpr h1,rfl⟩
  intro e he
  exact (term_mul (Nat.coprime_of_squarefree_mul
    (sieve_iff.mp ((multiple hd hw).mp he)).2.1)).symm

theorem product_expand (hm : m ≠ 0) (hb : b ≠ 0) :
    (∏ p ∈ b.primeFactors, localTerm m p) =
      ∑ D ∈ m.primeFactors.powerset, if prodD D ∣ b then signed D * term b else 0 := by
  have h : (∏ p ∈ b.primeFactors, localTerm m p) =
      (∏ p ∈ (b.primeFactors ∩ m.primeFactors), (1 + -(p:ℝ))) * term b := by
    have hi : b.primeFactors ∩ m.primeFactors =
        b.primeFactors.filter (fun p => p ∣ m) := by
      ext p
      simp only [mem_filter,mem_inter]
      exact and_congr_right fun hp => ⟨Nat.dvd_of_mem_primeFactors,fun hd =>
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hd,hm⟩⟩
    rw [hi,prod_filter,term,←prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p ∣ m <;> simp [localTerm,hp,sub_eq_add_neg,div_eq_mul_inv]
  have he : (b.primeFactors ∩ m.primeFactors).powerset =
      m.primeFactors.powerset.filter (fun D => prodD D ∣ b) := by
    ext D
    rw [mem_filter,mem_powerset,mem_powerset,subset_inter_iff]
    exact ⟨fun z => ⟨z.2,prodD_dvd z.1⟩,fun z =>
      ⟨(prodD_iff hb (prime_subset z.1)).mp z.2,z.1⟩⟩
  rw [h,prod_one_add,he,sum_mul,←sum_filter]
  refine sum_congr rfl fun D _ => ?_
  rw [prod_neg,signed,prodD,Nat.cast_prod]

theorem sel_hits (W R : ℕ) (hm : m ≠ 0) :
    sel W R m = (∑ D ∈ m.primeFactors.powerset, signed D * hit W R (prodD D)) / G W R := by
  rw [sel,sum_congr rfl (fun b hb => product_expand hm (sieve_iff.mp hb).2.1.ne_zero),sum_comm]
  congr 1
  refine sum_congr rfl fun D _ => ?_
  rw [hit,←sum_filter,mul_sum]

theorem ratio_eq (h : primes D) :
    (prodD D : ℝ) * term (prodD D) = ratio D := by
  rw [term,prodD,Nat.primeFactors_prod h,Nat.cast_prod,←prod_mul_distrib,ratio]
  exact prod_congr rfl fun _ _ => by ring

theorem sel_exact (R : ℕ) (hm : m ≠ 0) (hw : Nat.Coprime m W) :
    sel W R m = ∑ D ∈ m.primeFactors.powerset,
      (-1:ℝ)^D.card * (ratio D * G (W*prodD D) (R/prodD D) / G W R) := by
  rw [sel_hits W R hm,sum_div]
  refine sum_congr rfl fun D hD => ?_
  have hd := mem_powerset.mp hD
  have hp := prime_subset hd
  rw [hit_eq R (prodD_sf hp) (hw.of_dvd_left (prodD_dvd hd)),signed,←ratio_eq hp]
  ring

#print axioms PrimeGap186.squarefree_prime_prod
#print axioms RoughHilbert.rough_unit

#print axioms sieve_iff
#print axioms term_eq
#print axioms term_nonneg
#print axioms denom_nonneg
#print axioms sieve_indices
#print axioms same_G
#print axioms same_sel
#print axioms prime_subset
#print axioms prodD_sf
#print axioms prodD_dvd
#print axioms prodD_iff
#print axioms term_mul
#print axioms multiple
#print axioms hit_eq
#print axioms product_expand
#print axioms sel_hits
#print axioms ratio_eq
#print axioms sel_exact
end
end PrimeGap37.GateAuditSel

end
section


/-! target168_gateaudit_sel.md §2. Remove the rough-prime exclusions
jointly with d / φ(d), with a uniform explicit error at every radius. -/
open Finset Filter
open scoped Classical Topology
namespace PrimeGap37.GateAuditSel
open RoughHilbert (G term sel sieve rough)
noncomputable section
variable {W R U L p x m : ℕ} {D : Finset ℕ}

theorem radius_mono (W : ℕ) (h : U ≤ R) : G W U ≤ G W R := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => term_nonneg _)
  intro b hb
  rw [sieve_iff] at hb ⊢
  exact ⟨hb.1.trans h,hb.2⟩

theorem wheel_mono (R W d : ℕ) : G (W*d) R ≤ G W R := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => term_nonneg _)
  intro b hb
  rw [sieve_iff] at hb ⊢
  exact ⟨hb.1,hb.2.1,(Nat.coprime_mul_iff_right.mp hb.2.2).1⟩

theorem recurrence (R : ℕ) (hp : Nat.Prime p) (hw : Nat.Coprime p W) :
    G W R = G (W*p) R + 1 / (p-1:ℝ) * G (W*p) (R/p) := by
  have he : sieve (W*p) R = (sieve W R).filter (fun b => ¬p ∣ b) := by
    ext b
    rw [mem_filter,sieve_iff,sieve_iff,Nat.coprime_mul_iff_right,
      show Nat.Coprime b p ↔ ¬p ∣ b from Nat.coprime_comm.trans hp.coprime_iff_not_dvd]
    tauto
  have ht : term p = 1/(p-1:ℝ) := by simp [term,hp.primeFactors]
  rw [←ht,←hit_eq R hp.squarefree hw,G,G,he,hit,add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem one_lower (R : ℕ) (hp : Nat.Prime p) (hw : Nat.Coprime p W) :
    G W R ≤ ((p:ℝ)/(p-1:ℝ)) * G (W*p) R := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have he : ((p:ℝ)/(p-1:ℝ)) = 1 + 1/(p-1:ℝ) := by
    have hh := (sub_pos.mpr h).ne'
    field_simp
    ring
  rw [recurrence R hp hw,he,add_mul,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (radius_mono _ (Nat.div_le_self R p))
    (div_nonneg zero_le_one (sub_nonneg.mpr h.le)))

theorem lower (R : ℕ) (hp : primes D) (hw : Nat.Coprime (prodD D) W) :
    G W R ≤ ratio D * G (W*prodD D) R := by
  induction D using Finset.induction_on generalizing W with
  | empty => simp [prodD,ratio]
  | @insert p D hn ih =>
    have hq := hp p (mem_insert_self _ _)
    have hc := prodD_sf hp
    have he : prodD (insert p D) = p * prodD D := prod_insert hn
    rw [he] at hw hc ⊢
    obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_left.mp hw
    have h3 : Nat.Coprime (prodD D) (W*p) :=
      Nat.coprime_mul_iff_right.mpr ⟨h2,(Nat.coprime_of_squarefree_mul hc).symm⟩
    have h4 := ih (fun q h => hp q (mem_insert_of_mem h)) h3
    have hh : (1:ℝ) < p := by exact_mod_cast hq.one_lt
    rw [ratio,prod_insert hn,mul_assoc ((p:ℝ)/(p-1:ℝ)),←Nat.mul_assoc]
    exact (one_lower R hq h1).trans (mul_le_mul_of_nonneg_left h4
      (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hh.le)))

theorem ratio_nonneg (hp : primes D) : 0 ≤ ratio D := by
  apply prod_nonneg
  intro p h
  have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hh.le)

def error (L : ℕ) : ℝ := (1+1/(L:ℝ))^11 - 1

theorem error_nonneg (L : ℕ) : 0 ≤ error L :=
  sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

theorem upper (R W : ℕ) (hp : primes D) (hl : 1 ≤ L) (hc : D.card ≤ 11)
    (h : ∀ p ∈ D, L < p) :
    ratio D * G (W*prodD D) R ≤ (1+1/(L:ℝ))^11 * G W R := by
  have hb : ratio D ≤ (1+1/(L:ℝ))^11 := by
    have hh : (1:ℝ) ≤ 1+1/(L:ℝ) := le_add_of_nonneg_right (by positivity)
    refine le_trans ?_ (pow_le_pow_right₀ hh hc)
    rw [←prod_const]
    refine prod_le_prod₀ (fun p h' => ?_) (fun p h' => ?_)
    · have h₁ : (1:ℝ) < p := by exact_mod_cast (hp p h').one_lt
      exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h₁.le)
    · have h1 : (0:ℝ) < L := by exact_mod_cast hl
      have h2 : (L:ℝ) ≤ p-1 := by
        have h₀ : (L:ℝ)+1 ≤ p := by exact_mod_cast h p h'
        linarith
      have e : ((p:ℝ)/(p-1:ℝ)) = 1 + 1/(p-1:ℝ) := by
        have h3 := (h1.trans_le h2).ne'
        field_simp
        ring
      rw [e]
      exact add_le_add le_rfl (one_div_le_one_div_of_le h1 h2)
  exact mul_le_mul hb (wheel_mono _ _ _) (denom_nonneg _ _) (by positivity)

theorem remove_error (U : ℕ) (hU : U ≤ R) (hR : 1 ≤ R)
    (hp : primes D) (hw : Nat.Coprime (prodD D) W) (hl : 1 ≤ L) (hc : D.card ≤ 11)
    (h : ∀ p ∈ D, L < p) :
    |ratio D * G (W*prodD D) U / G W R - G W U / G W R| ≤ error L := by
  have hg := RoughHilbert.G_pos (W:=W) hR
  rw [←sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr (lower U hp hw)) hg.le),
    div_le_iff₀ hg]
  calc
    _ ≤ error L * G W U := by
      rw [error,sub_mul,one_mul]
      exact sub_le_sub (upper U W hp hl hc h) le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (radius_mono W hU) (error_nonneg L)

theorem error_zero : Tendsto error atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℕ => 1 / (L:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have he := (((h.const_add 1).pow 11).sub_const 1)
  unfold error
  simpa only [add_zero,one_pow,sub_self] using he

#print axioms radius_mono
#print axioms wheel_mono
#print axioms recurrence
#print axioms one_lower
#print axioms lower
#print axioms ratio_nonneg
#print axioms error_nonneg
#print axioms upper
#print axioms remove_error
#print axioms error_zero
end
end PrimeGap37.GateAuditSel

end
section


/-! target168_gateaudit_sel.md §3. The sharp denominator on moving short
radii. At zero the proof uses positivity and monotonicity only. -/
open Finset Filter PrimeGap186
open scoped Classical Topology
namespace PrimeGap37.GateAuditSel
open PrimeGap37.Helmert
open RoughHilbert (G term sel sieve rough)
open GateAuditOrdinary (Arm radius cut physical)
open Mass (W)
noncomputable section
variable {x R d : ℕ} {a : Arm} {u v ε : ℝ}

def atRadius (x : ℕ) (u : ℝ) := ⌊(x:ℝ)^u⌋₊

theorem radius_pos (a : Arm) : 0 < radius a := by cases a <;> norm_num [radius]

theorem as_sum (w R : ℕ) :
    G w R = ∑ b ∈ Icc 1 R, if Squarefree b ∧ b.Coprime w then 1/(b.totient:ℝ) else 0 := by
  have he : sieve w R = (Icc 1 R).filter (fun b => Squarefree b ∧ b.Coprime w) := by
    ext b
    rw [sieve_iff,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_ne_zero h.2.1.ne_zero,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [G,he,←sum_filter]
  exact sum_congr rfl fun b hb => term_eq (mem_filter.mp hb).2.1

theorem positive_radius (K : Finset ℕ) (hu : 0 < u) :
    Tendsto (fun x : ℕ => G (W K x) (atRadius x u) / Harmonic.Bx x (W K x))
      atTop (𝓝 u) := by
  have h := (sharp_harmonic_normalizer_tendsto K u hu).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [as_sum,atRadius,W,Harmonic.Bx,fragmentNormalization,Function.comp_def] using h

def normalized (K : Finset ℕ) (a : Arm) (x : ℕ) (u : ℝ) : ℝ :=
  G (W K x) (atRadius x u) / G (W K x) (cut x a)

theorem pointwise (K : Finset ℕ) (a : Arm) (hu : 0 < u) :
    Tendsto (fun x : ℕ => normalized K a x u) atTop (𝓝 (u / radius a)) := by
  have h := (positive_radius K hu).div (positive_radius K (radius_pos a)) (radius_pos a).ne'
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  change G (W K x) (atRadius x u) / Harmonic.Bx x (W K x) /
      (G (W K x) (cut x a) / Harmonic.Bx x (W K x)) =
      G (W K x) (atRadius x u) / G (W K x) (cut x a)
  exact div_div_div_cancel_right₀ (Harmonic.Bx_pos hx (Mass.W_positive _ _)).ne' _ _

theorem normalized_mono (K : Finset ℕ) (a : Arm) (hx : 1 < x) (h : u ≤ v) :
    normalized K a x u ≤ normalized K a x v :=
  div_le_div_of_nonneg_right (radius_mono _ (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx.le) h))) (denom_nonneg _ _)

theorem normalized_nonneg (K : Finset ℕ) (a : Arm) (x : ℕ) (u : ℝ) :
    0 ≤ normalized K a x u := div_nonneg (denom_nonneg _ _) (denom_nonneg _ _)

theorem uniform (K : Finset ℕ) (a : Arm) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ u ∈ Set.Icc (0:ℝ) (radius a),
      |normalized K a x u - u / radius a| < ε := by
  have ha := radius_pos a
  let δ := radius a * (ε/4)
  let z := fun k : ℕ => (k:ℝ) * δ
  let N := ⌊radius a / δ⌋₊ + 1
  have hd : 0 < δ := by unfold δ; positivity
  have hz (k : ℕ) : z (k+1) / radius a = z k / radius a + ε/4 := by
    simp only [z,Nat.cast_add,Nat.cast_one,δ]
    field_simp

  have hgrid : ∀ᶠ x : ℕ in atTop, ∀ k ∈ Icc 1 N,
      |normalized K a x (z k) - z k / radius a| < ε/4 := by
    refine (eventually_all_finset _).mpr fun k hk => ?_
    have hk' : 0 < k := (mem_Icc.mp hk).1
    have hk'' : 0 < z k := by unfold z; positivity
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (pointwise K a hk'')) (ε/4)
      (by positivity)
  filter_upwards [hgrid,eventually_gt_atTop 1] with x hg hx
  intro u hu
  let k := ⌊u / δ⌋₊
  have hkn : k+1 ≤ N :=
    Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right hu.2 hd.le))
  have hlo : z k ≤ u := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hu.1 hd.le))
  have hhi : u < z (k+1) := by
    simp only [z,Nat.cast_add,Nat.cast_one,k]
    exact (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hleft := div_le_div_of_nonneg_right hlo ha.le
  have hright := div_le_div_of_nonneg_right hhi.le ha.le
  have hupper := (abs_lt.mp (hg (k+1) (mem_Icc.mpr ⟨Nat.succ_pos _,hkn⟩))).2
  rw [abs_lt]
  constructor
  · by_cases hk : k = 0
    · have h₀ : z k / radius a = 0 := by simp [z,hk]
      linarith only [hright,hz k,h₀,he,normalized_nonneg K a x u]
    have hlow := (abs_lt.mp (hg k (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk,
      (Nat.le_succ k).trans hkn⟩))).1
    linarith only [hright,hz k,hlow,he,normalized_mono K a hx hlo]
  linarith only [hleft,hz k,hupper,he,normalized_mono K a hx hhi.le]

theorem product_cut (hx : 1 < x) (hd : 0 < d) (a : Arm) :
    cut x a / d = atRadius x (radius a - physical x d) := by
  have x0 : (0:ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hn := (Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)).ne'
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h : (x:ℝ) ^ physical x d = d := by
    rw [physical,Real.rpow_def_of_pos x0,mul_div_cancel₀ _ hn,Real.exp_log hd']
  rw [cut,atRadius,Real.rpow_sub x0,h,Nat.floor_div_natCast]

theorem within (hx : 1 < x) (hd : 0 < d) (a : Arm) :
    d ≤ cut x a ↔ physical x d ≤ radius a := by
  have x0 : (0:ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  have hn := Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [cut,Nat.le_floor_iff (by positivity),←Real.log_le_log_iff hd' (by positivity),
    Real.log_rpow x0,physical,div_le_iff₀ hn]

theorem zero_radius (w : ℕ) : G w 0 = 0 := by rw [as_sum]; simp

def positive (a : Arm) (x d : ℕ) : ℝ := max (1-physical x d / radius a) 0

theorem moving (K : Finset ℕ) (a : Arm) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ d : ℕ, 0 < d →
      |G (W K x) (cut x a / d) / G (W K x) (cut x a) - positive a x d| < ε := by
  filter_upwards [uniform K a he,eventually_gt_atTop 1] with x hu hx
  intro d hd
  have ha := radius_pos a
  by_cases h : d ≤ cut x a
  · have hv := (within hx hd a).mp h
    have hp : 0 ≤ physical x d :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hd))
        (Real.log_nonneg (by exact_mod_cast hx.le))
    have hq : radius a - physical x d ∈ Set.Icc 0 (radius a) :=
      ⟨sub_nonneg.mpr hv,sub_le_self _ hp⟩
    have hk : 0 ≤ 1-physical x d / radius a := sub_nonneg.mpr ((div_le_one ha).mpr hv)
    have hh := hu _ hq
    rw [normalized,sub_div,div_self ha.ne'] at hh
    rwa [product_cut hx hd a,positive,max_eq_left hk]
  have hv := not_le.mp (mt (within hx hd a).mpr h)
  have hn : 1-physical x d / radius a ≤ 0 := sub_nonpos.mpr ((one_le_div ha).mpr hv.le)
  rw [Nat.div_eq_of_lt (not_le.mp h),zero_radius,zero_div,positive,max_eq_right hn,
    sub_zero,abs_zero]
  exact he

#print axioms PrimeGap186.sharp_harmonic_normalizer_tendsto

#print axioms radius_pos
#print axioms as_sum
#print axioms positive_radius
#print axioms pointwise
#print axioms normalized_mono
#print axioms normalized_nonneg
#print axioms uniform
#print axioms product_cut
#print axioms within
#print axioms zero_radius
#print axioms moving
end
end PrimeGap37.GateAuditSel

end
section


/-! target168_gateaudit_sel.md §§2–3. Uniform approximation on the actual
strictly rough integers, with the full shifted interval and the original
presieving wheel. Distinct prime factors are used before squarefree cleanup. -/
open Finset Filter PrimeGap186
open scoped Classical Topology
namespace PrimeGap37.GateAuditSel
open PrimeGap37.Helmert
open Box (Owner)
open RoughHilbert (G sel rough)
open GateAuditOrdinary (Arm radius cut physical aux)
open Mass (W)
noncomputable section
variable {x m w n : ℕ} {a : Arm} {ε : ℝ} {D : Finset ℕ}

def many (x m : ℕ) : Prop := 0 < m ∧ m ≤ 3*x ∧ rough (cut x .small) m

def profile (a : Arm) (x m : ℕ) : ℝ :=
  ∑ D ∈ m.primeFactors.powerset, (-1:ℝ)^D.card *
    max (1-(∑ p ∈ D, physical x p)/radius a) 0

theorem logD (x : ℕ) (hp : primes D) :
    physical x (prodD D) = ∑ p ∈ D, physical x p := by
  unfold physical prodD
  rw [Nat.cast_prod,Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero),sum_div]

theorem profile_eq (a : Arm) (x m : ℕ) :
    profile a x m = ∑ D ∈ m.primeFactors.powerset, (-1:ℝ)^D.card * positive a x (prodD D) := by
  exact sum_congr rfl fun D hD => by rw [positive,logD x (prime_subset (mem_powerset.mp hD))]

theorem profile_bound (x m : ℕ) (a : Arm) (hx : 1 < x) (hc : m.primeFactors.card ≤ 11) :
    |profile a x m| ≤ 2048 := by
  rw [profile_eq]
  calc
    _ ≤ ∑ _D ∈ m.primeFactors.powerset, (1:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hD => ?_)
      have hd := Nat.pos_of_ne_zero (prodD_sf (prime_subset (mem_powerset.mp hD))).ne_zero
      have hp : 0 ≤ physical x (prodD D) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hd))
          (Real.log_nonneg (by exact_mod_cast hx.le))
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,positive,abs_of_nonneg
        (le_max_right _ _)]
      exact max_le (sub_le_self _ (div_nonneg hp (radius_pos a).le)) zero_le_one
    _ ≤ _ := by
      have h := Nat.pow_le_pow_right (show 0 < 2 by decide) hc
      rw [sum_const,card_powerset,nsmul_eq_mul,mul_one]
      exact_mod_cast h

theorem rough_card (hx : 1 < x) (hx' : 3 < (x:ℝ)^(0.068:ℝ)) (hm : many x m) :
    m.primeFactors.card ≤ 11 := by
  have h₀ : (0:ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hx
  have h₁ : (1:ℝ) ≤ x := by exact_mod_cast hx.le
  have hp (p : ℕ) (h : p ∈ m.primeFactors) : (x:ℝ)^(0.089:ℝ) ≤ p := by
    have hv : ⌊(x:ℝ)^(0.089:ℝ)⌋₊ < p := hm.2.2 p h
    exact ((Nat.floor_lt (by positivity)).mp hv).le
  by_contra hn
  have hc : 12 ≤ m.primeFactors.card := by omega
  have hh : (x:ℝ)^(0.089:ℝ) ≥ 1 := Real.one_le_rpow h₁ (by norm_num)
  have hge : (x:ℝ)^(0.068:ℝ)*x ≤ 3*x := by
    calc
      _ = ((x:ℝ)^(0.089:ℝ))^12 := by
        rw [←Real.rpow_mul_natCast h₀.le,←Real.rpow_add_one h₀.ne']
        norm_num
      _ ≤ ((x:ℝ)^(0.089:ℝ))^m.primeFactors.card := pow_le_pow_right₀ hh hc
      _ ≤ ∏ p ∈ m.primeFactors, (p:ℝ) := by
        rw [←prod_const]
        exact prod_le_prod₀ (fun _ _ => by positivity) hp
      _ ≤ 3*x := by
        rw [←Nat.cast_prod]
        exact_mod_cast (Nat.le_of_dvd hm.1 (Nat.prod_primeFactors_dvd m)).trans hm.2.1
  exact (not_le.mpr (mul_lt_mul_of_pos_right hx' h₀)) hge

theorem card_eventually : ∀ᶠ x : ℕ in atTop, ∀ m, many x m → m.primeFactors.card ≤ 11 := by
  have h := (tendsto_rpow_atTop (show (0:ℝ) < 0.068 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1,h.eventually_gt_atTop 3] with x hx h'
  exact fun _ hm => rough_card hx h' hm

theorem coprime_eventually (K : Finset ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ m, many x m → Nat.Coprime m (W K x) := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_presieving_factor_lt_rpow K 0.089 (by norm_num))
  filter_upwards [h] with x hx
  intro m hm
  apply Nat.coprime_of_dvd
  intro p hp hpm hpw
  have h1 : p ∈ (W K x).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hpw,(Mass.W_positive K x).ne'⟩
  have h2 : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.1.ne'⟩
  exact (not_lt_of_ge (Nat.le_floor (hx p h1).le)) (hm.2.2 p h2)

theorem cut_top (a : Arm) : Tendsto (fun x : ℕ => cut x a) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (radius_pos a)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem divisor_uniform (K : Finset ℕ) (a : Arm) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ m, many x m → ∀ D ∈ m.primeFactors.powerset,
      |ratio D * G (W K x*prodD D) (cut x a / prodD D) / G (W K x) (cut x a) -
          positive a x (prodD D)| < ε := by
  have ht := (error_zero.comp (cut_top .small)).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))
  filter_upwards [eventually_gt_atTop 1,ht,moving K a (half_pos he),card_eventually,
      coprime_eventually K] with x hx h1 h2 h3 h4
  intro m hm D hD
  have hd := mem_powerset.mp hD
  have hp := prime_subset hd
  have hW := (h4 m hm).of_dvd_left (prodD_dvd hd)
  have hR := (GateAuditOrdinary.cut_bounds hx a).1
  have hL := (GateAuditOrdinary.cut_bounds hx .small).1
  have h5 := remove_error (cut x a / prodD D) (Nat.div_le_self _ _) hR hp hW hL
    ((card_le_card hd).trans (h3 m hm)) (fun p h => hm.2.2 p (hd h))
  have h6 := h2 _ (Nat.pos_of_ne_zero (prodD_sf hp).ne_zero)
  rw [←add_halves ε]
  exact lt_of_le_of_lt (abs_sub_le _ _ _) (add_lt_add (h5.trans_lt h1) h6)

theorem sel_uniform (K : Finset ℕ) (a : Arm) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ m, many x m →
      |sel (W K x) (cut x a) m - profile a x m| < ε := by
  filter_upwards [divisor_uniform K a (show 0 < ε/4096 by positivity),
    coprime_eventually K,card_eventually] with x h1 h2 h3
  intro m hm
  rw [sel_exact _ hm.1.ne' (h2 m hm),profile_eq,←sum_sub_distrib]
  calc
    _ ≤ ∑ _D ∈ m.primeFactors.powerset, ε/4096 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hD => ?_)
      rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact (h1 m hm D hD).le
    _ ≤ 2048 * (ε/4096) := by
      rw [sum_const,card_powerset,nsmul_eq_mul]
      have hb := Nat.pow_le_pow_right (show 0 < 2 by decide) (h3 m hm)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
    _ < ε := by linarith

theorem shifted_many (hx : 168 ≤ x) (i : Owner) (hn : x ≤ n) (hn' : n < 2*x)
    (hr : rough (cut x .small) (n+Harmonic.shift i)) :
    many x (n+Harmonic.shift i) := by
  have hi := Local.shift_bound i
  exact ⟨by omega,by omega,hr⟩

theorem actual_uniform (K : Finset ℕ) (a : Arm) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ i : Owner, ∀ n ∈ Ico x (2*x),
      rough (cut x .small) (n+Harmonic.shift i) →
      |aux x (W K x) n i a - profile a x (n+Harmonic.shift i)| < ε := by
  filter_upwards [eventually_ge_atTop 168,sel_uniform K a he] with x hx hs
  intro i n hn hr
  rw [←same_sel]
  exact hs _ (shifted_many hx i (mem_Ico.mp hn).1 (mem_Ico.mp hn).2 hr)

#print axioms PrimeGap186.eventually_presieving_factor_lt_rpow

#print axioms logD
#print axioms profile_eq
#print axioms profile_bound
#print axioms rough_card
#print axioms card_eventually
#print axioms coprime_eventually
#print axioms cut_top
#print axioms divisor_uniform
#print axioms sel_uniform
#print axioms shifted_many
#print axioms actual_uniform
end
end PrimeGap37.GateAuditSel

end
