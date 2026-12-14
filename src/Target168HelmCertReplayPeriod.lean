import Target168HelmCertReplayBridge

section


/-! target168_helmcert_audit.md §8. Encode an actual leg using one retained
owner per prime and an independent occurrence of the auxiliary owner. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Period
noncomputable section
open Box (Owner)
open Bridge (Tables)
open Harmonic (erased allowed ownerRoot retProduct Ret Others)
open Local (State Config Index positions primes)
abbrev Active (t : Tables) (x W : ℕ) (i : Owner) :=
  {r : Ret i x // erased t W i r ≠ 0}
abbrev Leg (t : Tables) (x W : ℕ) (i : Owner) :=
  Active t x W i × ↥(allowed x W)
variable {t : Tables} {x W : ℕ} {i : Owner}

theorem active_good (r : Active t x W i) :
    Squarefree (retProduct r.val) ∧ Nat.Coprime (retProduct r.val) W := by
  have ex : ∃ a : Harmonic.Axis x, Harmonic.value t W (Harmonic.restore i a r.val) ≠ 0 := by
    by_contra! h
    exact r.property (by simp [erased,h])
  obtain ⟨a,ha⟩ := ex
  have h := Mass.value_permitted t _ ha
  rw [Harmonic.permitted,Harmonic.restore_product] at h
  exact ⟨h.1.squarefree_of_dvd (dvd_mul_left _ _),h.2.of_dvd_left (dvd_mul_left _ _)⟩

theorem root_good (r : Active t x W i) (j : Others i) :
    Squarefree (ownerRoot (r.val j)) ∧ Nat.Coprime (ownerRoot (r.val j)) W := by
  have hd : ownerRoot (r.val j) ∣ retProduct r.val :=
    dvd_prod_of_mem (fun k => ownerRoot (r.val k)) (mem_univ j)
  exact ⟨(active_good r).1.squarefree_of_dvd hd,(active_good r).2.of_dvd_left hd⟩

theorem root_unique (r : Active t x W i) (p : Index x W) {j k : Others i}
    (hj : p.val ∣ ownerRoot (r.val j)) (hk : p.val ∣ ownerRoot (r.val k)) : j = k := by
  by_contra h
  have hd : p.val*p.val ∣ retProduct r.val := by
    rw [retProduct,←mul_prod_erase _ _ (mem_univ j)]
    exact mul_dvd_mul hj (hk.trans (dvd_prod_of_mem (fun l => ownerRoot (r.val l))
      (mem_erase.mpr ⟨Ne.symm h,mem_univ k⟩)))
  exact (Local.is_prime p).ne_one (Nat.isUnit_iff.mp ((active_good r).1 p.val hd))

def retainedAt (r : Active t x W i) (p : Index x W) : Option (Others i) :=
  if e : ∃ j, p.val ∣ ownerRoot (r.val j) then some e.choose else none

theorem retainedAt_iff (r : Active t x W i) (p : Index x W) (k : Others i) :
    retainedAt r p = some k ↔ p.val ∣ ownerRoot (r.val k) := by
  unfold retainedAt
  split_ifs with h
  · constructor
    · intro e
      rw [← Option.some.inj e]
      exact h.choose_spec
    · exact fun h₁ => congrArg some (root_unique r p h.choose_spec h₁)
  · exact iff_of_false (by simp) (not_exists.mp h k)

def encode (u : Leg t x W i) : Config x W i :=
  fun p => (decide (p.val ∣ u.2.val),retainedAt u.1 p)

theorem encoded_aux (u : Leg t x W i) (p : Index x W) :
    i ∈ positions (encode u p) ↔ p.val ∣ u.2.val := by
  rw [Local.aux_bit,encode]
  exact decide_eq_true_iff

theorem encoded_ret (u : Leg t x W i) (p : Index x W) (k : Others i) :
    k.val ∈ positions (encode u p) ↔ p.val ∣ ownerRoot (u.1.val k) := by
  rw [Local.retained_bit]
  exact retainedAt_iff u.1 p k

theorem prime_filter {a : ℕ} (ha : a < x) (hs : Squarefree a) (hc : Nat.Coprime a W) :
    (primes x W).filter (fun p => p ∣ a) = a.primeFactors := by
  ext p
  rw [mem_filter,Nat.mem_primeFactors_of_ne_zero hs.ne_zero]
  constructor
  · rintro ⟨hp,hd⟩
    exact ⟨Local.is_prime (x:=x) (W:=W) ⟨p,hp⟩,hd⟩
  · rintro ⟨hp,hd⟩
    have hn : ¬p ∣ W := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)
    refine ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hp⟩,hn⟩,hd⟩
    rw [Real.rpow_one,Nat.floor_natCast]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd).trans ha.le

theorem select {a : ℕ} (ha : a < x) (hs : Squarefree a) (hc : Nat.Coprime a W)
    {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ p : Index x W, (if p.val ∣ a then f p.val else 1) =
      ∏ p ∈ a.primeFactors, f p := by
  rw [←prime_filter ha hs hc,Finset.prod_filter]
  exact Finset.prod_coe_sort _ (fun p : ℕ => if p ∣ a then f p else 1)

theorem aux_lt (u : Leg t x W i) (hx : 1 < x) : u.2.val < x :=
  (Harmonic.allowed_iff.mp u.2.property).1.2.trans_lt (Harmonic.cut_bounds hx).2

theorem recover_aux (u : Leg t x W i) (hx : 1 < x) :
    ∏ p : Index x W, (if i ∈ positions (encode u p) then p.val else 1) = u.2.val := by
  obtain ⟨_,hs,hc⟩ := Harmonic.allowed_iff.mp u.2.property
  have eq (p : Index x W) : (if i ∈ positions (encode u p) then p.val else 1) =
      if p.val ∣ u.2.val then p.val else 1 := if_congr (encoded_aux u p) rfl rfl
  simp_rw [eq]
  exact (select (aux_lt u hx) hs hc id).trans (Nat.prod_primeFactors_of_squarefree hs)

theorem recover_ret (u : Leg t x W i) (k : Others i) :
    ∏ p : Index x W, (if k.val ∈ positions (encode u p) then p.val else 1) =
      ownerRoot (u.1.val k) := by
  obtain ⟨hs,hc⟩ := root_good u.1 k
  have eq (p : Index x W) : (if k.val ∈ positions (encode u p) then p.val else 1) =
      if p.val ∣ ownerRoot (u.1.val k) then p.val else 1 :=
    if_congr (encoded_ret u p k) rfl rfl
  simp_rw [eq]
  exact (select (Harmonic.owner_bound _) hs hc id).trans (Nat.prod_primeFactors_of_squarefree hs)

theorem encoded_injective (t : Tables) (W : ℕ) (i : Owner) (hx : 1 < x) :
    Function.Injective (encode (t:=t) (x:=x) (W:=W) (i:=i)) := by
  intro u v e
  apply Prod.ext
  · apply Subtype.ext
    funext k
    apply Mass.owner_inj x
    rw [←recover_ret u k,←recover_ret v k,e]
  · apply Subtype.ext
    rw [←recover_aux u hx,←recover_aux v hx,e]

#print axioms active_good
#print axioms root_good
#print axioms root_unique
#print axioms retainedAt_iff
#print axioms encoded_aux
#print axioms encoded_ret
#print axioms prime_filter
#print axioms select
#print axioms aux_lt
#print axioms recover_aux
#print axioms recover_ret
#print axioms encoded_injective
end
end PrimeGap37.Helmert.Period

end

section


/-! target168_helmcert_audit.md §8. Actual arithmetic products, their
pointwise expansion, and the independently weighted diagonal. -/
open Finset
open scoped Classical
namespace PrimeGap37.Helmert.Period
noncomputable section
open Box (Owner)
open Bridge (Tables)
open Harmonic (BR G erased allowed ownerRoot Ret Others phiRet)
open Local (State Config Index positions primes principal)
variable {t : Tables} {x W : ℕ} {i : Owner}

theorem local_split {M : Type*} [CommMonoid M] (a : State i) (f : Owner → M) :
    ∏ j ∈ positions a, f j =
      (if i ∈ positions a then f i else 1) *
      ∏ k : Others i, (if k.val ∈ positions a then f k.val else 1) := by
  simp_rw [Local.aux_bit,Local.retained_bit]
  rcases a with ⟨b,_|j⟩ <;> cases b <;> simp [positions,Finset.prod_ite_eq]
  simp [j.property.symm]

theorem factors_split {M : Type*} [CommMonoid M] (u : Leg t x W i) (hx : 1 < x)
    (f : ℕ → Owner → M) :
    ∏ p : Index x W, ∏ j ∈ positions (encode u p), f p.val j =
      (∏ p ∈ u.2.val.primeFactors, f p i) *
      ∏ k : Others i, ∏ p ∈ (ownerRoot (u.1.val k)).primeFactors, f p k.val := by
  have hs (p : Index x W) :
      ∏ j ∈ positions (encode u p), f p.val j =
        (if p.val ∣ u.2.val then f p.val i else 1) *
        ∏ k : Others i, (if p.val ∣ ownerRoot (u.1.val k) then f p.val k.val else 1) := by
    rw [local_split]
    exact congrArg₂ (· * ·) (if_congr (encoded_aux u p) rfl rfl)
      (prod_congr rfl fun k _ => if_congr (encoded_ret u p k) rfl rfl)
  simp_rw [hs]
  rw [prod_mul_distrib,prod_comm (s:=univ) (t:=univ) (f:= fun (p : Index x W) (k : Others i) =>
    if p.val ∣ ownerRoot (u.1.val k) then f p.val k.val else 1)]
  obtain ⟨_,hb,hc⟩ := Harmonic.allowed_iff.mp u.2.property
  exact congrArg₂ (· * ·) (select (aux_lt u hx) hb hc (fun p => f p i))
    (prod_congr rfl fun k _ => select (Harmonic.owner_bound _) (root_good u.1 k).1
      (root_good u.1 k).2 (fun p => f p k.val))

def weight (u : Leg t x W i) : ℝ :=
  (BR x W)⁻¹^36 * (erased t W i u.1.val / G x W)

def value (a : Config x W i) (n : ℕ) : ℝ :=
  ∏ p : Index x W, Local.factors (positions (a p)) (n : ZMod p.val)

theorem pointwise (u : Leg t x W i) (n : ℕ) (hx : 1 < x) :
    value (encode u) n =
      Harmonic.localProduct u.2.val n i * Harmonic.retained i n u.1.val := by
  simp only [value,Local.actual]
  exact factors_split u hx (fun p j => Harmonic.contrast p n j)

private theorem active_sum (f : Ret i x → ℝ) (hf : ∀ r, erased t W i r = 0 → f r = 0) :
    ∑ r : Active t x W i, f r.val = ∑ s : Ret i x, f s := by
  refine sum_bij_ne_zero (fun r _ _ => r.val) (fun _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ e => Subtype.ext e) ?_ (fun _ _ _ => rfl)
  intro s _ hs
  exact ⟨⟨s,mt (hf s) hs⟩,mem_univ _,hs,rfl⟩

def series (t : Tables) (x W : ℕ) (i : Owner) (n : ℕ) : ℝ :=
  ∑ u : Leg t x W i, weight u * value (encode u) n

theorem expansion (t : Tables) (W : ℕ) (i : Owner) (n : ℕ) (hx : 1 < x) :
    series t x W i n = Harmonic.detected t x W n i * Harmonic.aux x W n i := by
  have hr := active_sum (t:=t) (W:=W) (i:=i) (x:=x)
    (fun r => erased t W i r * Harmonic.retained i n r) (fun _ he => by rw [he,zero_mul])
  rw [series,Fintype.sum_prod_type,Harmonic.detected,←hr,Harmonic.aux,
    ←Finset.sum_coe_sort (allowed x W) (fun b => Harmonic.localProduct b n i),
    mul_sum,sum_div,sum_mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun b _ => ?_
  rw [pointwise _ _ hx,weight]
  ring

theorem totients (u : Leg t x W i) (hx : 1 < x) :
    ∏ p : Index x W, ∏ _j ∈ positions (encode u p), ((p.val:ℝ)-1) =
      (u.2.val.totient : ℝ) * phiRet u.1.val := by
  refine (factors_split u hx (fun p _ => ((p:ℝ)-1))).trans ?_
  rw [Harmonic.totient_factor (Harmonic.allowed_iff.mp u.2.property).2.1]
  exact congrArg (fun y => (∏ p ∈ u.2.val.primeFactors, ((p:ℝ)-1)) * y)
    (prod_congr rfl fun k _ => (Harmonic.totient_factor (root_good u.1 k).1).symm)

theorem on_diagonal (u : Leg t x W i) (hx : 1 < x) :
    principal (encode u) (encode u) =
      1 / ((u.2.val.totient : ℝ) * phiRet u.1.val) := by
  rw [principal,←totients u hx,one_div,←prod_inv_distrib]
  exact prod_congr rfl fun p _ => by simp only [Local.D,ite_true,Finset.prod_const,one_div]

theorem off_diagonal {u v : Leg t x W i} (hne : u ≠ v) (hx : 1 < x) :
    principal (encode u) (encode v) = 0 := by
  have he : ∃ p, encode u p ≠ encode v p := by
    by_contra! h
    exact hne (encoded_injective t W i hx (funext h))
  obtain ⟨p,hp⟩ := he
  exact prod_eq_zero (mem_univ p) (by simp [Local.D,hp])

theorem diagonal_sum (t : Tables) (W : ℕ) (i : Owner) (hx : 1 < x) :
    (∑ u : Leg t x W i, ∑ v : Leg t x W i, weight u * weight v * principal (encode u) (encode v)) =
      Harmonic.independent t x W i := by
  have he (u : Leg t x W i) :
      ∑ v : Leg t x W i, weight u * weight v * principal (encode u) (encode v) =
        weight u * weight u / ((u.2.val.totient:ℝ)*phiRet u.1.val) := by
    rw [sum_eq_single u]
    · rw [on_diagonal u hx,mul_one_div]
    · exact fun v _ hv => by rw [off_diagonal hv.symm hx,mul_zero]
    · simp
  let f := fun r : Ret i x => ∑ b ∈ allowed x W, (1 / (b.totient:ℝ)) *
    ((erased t W i r / G x W)^2 / phiRet r)
  have hz (r : Ret i x) (h : erased t W i r = 0) : f r = 0 := by simp [f,h]
  simp_rw [he]
  change _ = _ * ∑ r : Ret i x, f r
  rw [←active_sum f hz,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  unfold f
  rw [←Finset.sum_coe_sort (allowed x W),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [weight,div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms local_split
#print axioms factors_split
#print axioms pointwise
#print axioms expansion
#print axioms totients
#print axioms on_diagonal
#print axioms off_diagonal
#print axioms diagonal_sum
end
end PrimeGap37.Helmert.Period

end

section


/-! target168_helmcert_audit.md §8. Mean over the actual CRT period and
its affine translate by the presieving progression. -/
open Finset PrimeGap186
open scoped Classical
namespace PrimeGap37.Helmert.Period
noncomputable section
open Box (Owner)
open Bridge (Tables)
open Local (Config Index positions primes principal actualKernel)
variable {t : Tables} {x W : ℕ} {i : Owner}

def modulus (x W : ℕ) : ℕ := ∏ p ∈ primes x W, p

theorem divides (p : Index x W) : p.val ∣ modulus x W :=
  dvd_prod_of_mem (fun p : ℕ => p) p.property

theorem prime_of_mem {p : ℕ} (h : p ∈ primes x W) : Nat.Prime p :=
  Local.is_prime (x:=x) (W:=W) ⟨p,h⟩

theorem positive (x W : ℕ) : 0 < modulus x W :=
  prod_pos fun _ h => (prime_of_mem h).pos

theorem coprime (x W : ℕ) : Nat.Coprime (modulus x W) W :=
  Nat.Coprime.prod_left fun _ h =>
    (prime_of_mem h).coprime_iff_not_dvd.mpr (mem_filter.mp h).2

theorem value_period (a : Config x W i) : Function.Periodic (value a) (modulus x W) := by
  intro n
  unfold value
  refine prod_congr rfl fun p _ => ?_
  rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr (divides p),add_zero]

theorem series_period (t : Tables) (x W : ℕ) (i : Owner) :
    Function.Periodic (series t x W i) (modulus x W) := by
  intro n
  unfold series
  exact sum_congr rfl fun u _ => congrArg (weight u * ·) (value_period (encode u) n)

theorem pair_period (a b : Config x W i) :
    (1/(modulus x W:ℝ)) * ∑ n ∈ range (modulus x W), value a n * value b n =
      actualKernel a b := by
  let f := fun p : Index x W => fun u : ZMod p.val =>
    Local.factors (positions (a p)) u * Local.factors (positions (b p)) u
  have hc := prime_product_average (primes x W) (fun _ h => prime_of_mem h) f
  simp only [value,←prod_mul_distrib]
  refine hc.trans ?_
  refine prod_congr rfl fun p _ => ?_
  rw [sum_range_eq_sum_zmod p.val (f p),one_div,inv_mul_eq_div]
  rfl

def mean (t : Tables) (x W : ℕ) (i : Owner) : ℝ :=
  (1/(modulus x W:ℝ)) * ∑ n ∈ range (modulus x W), (series t x W i n)^2

theorem affine (t : Tables) (x W b : ℕ) (i : Owner) (hx : 1 < x) :
    (1/(modulus x W:ℝ)) * ∑ n ∈ range (modulus x W),
      (Harmonic.detected t x W (b+W*n) i * Harmonic.aux x W (b+W*n) i)^2 =
    mean t x W i := by
  simp_rw [← expansion t W i _ hx]
  exact auxiliary_affine_period_average _ _ (positive x W) (coprime x W)
    (series t x W i) (series_period t x W i) b

theorem mean_expansion (t : Tables) (x W : ℕ) (i : Owner) :
    mean t x W i =
      ∑ u : Leg t x W i, ∑ v : Leg t x W i,
        weight u * weight v * actualKernel (encode u) (encode v) := by
  rw [mean]
  simp only [series,pow_two,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [←pair_period]
  simp only [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  ring

#print axioms PrimeGap186.prime_product_average
#print axioms PrimeGap186.auxiliary_affine_period_average
#print axioms divides
#print axioms prime_of_mem
#print axioms positive
#print axioms coprime
#print axioms value_period
#print axioms series_period
#print axioms pair_period
#print axioms affine
#print axioms mean_expansion
end
end PrimeGap37.Helmert.Period

end

section


/-! target168_helmcert_audit.md §§7.4 and 8. The actual principal
diagonal and the error over the active pairs of arithmetic roots. -/
open Finset PrimeGap186
open scoped Classical
namespace PrimeGap37.Helmert.Period
noncomputable section
open Box (Owner)
open Bridge (Tables rho)
open Harmonic (independent BR Bx Pscale G erased ownerRoot)
open Local (Config Index principal actualKernel overlapError)
open Mass (fullMass Q)
variable {t : Tables} {x W : ℕ} {i : Owner}

def variation (a b : Config x W i) : ℝ := |actualKernel a b - principal a b|

theorem active_part (t : Tables) (i : Owner) (W : ℕ) (hx : 1 < x) :
    (∑ u : Leg t x W i, ∑ v : Leg t x W i, variation (encode u) (encode v)) ≤
      ∑ a : Config x W i, ∑ b, variation a b := by
  have hi := encoded_injective t W i hx
  refine sum_le_sum_of_injOn encode hi.injOn (subset_univ _) (fun u _ => ?_) (fun a _ _ => ?_)
  · exact sum_le_sum_of_injOn encode hi.injOn (subset_univ _) (fun _ _ => le_rfl)
      (fun _ _ _ => abs_nonneg _)
  · exact sum_nonneg fun _ _ => abs_nonneg _

theorem weighted_error (t : Tables) (i : Owner) (hx : 1 < x)
    (hp : ∀ p : Index x W, 168 < p.val)
    {A : ℝ} (ha : 0 ≤ A) (h : ∀ u : Leg t x W i, |weight u| ≤ A) :
    |mean t x W i - independent t x W i| ≤
      A^2 * ((fullMass x W)^37 * overlapError x W) := by
  rw [mean_expansion,←diagonal_sum t W i hx]
  simp_rw [←sum_sub_distrib,←mul_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((active_part t i W hx).trans (Local.tensor i hp)) (sq_nonneg A))
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul,abs_mul,pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h u) (h v) (abs_nonneg _) ha) (abs_nonneg _)

theorem mass_eq (x W : ℕ) :
    fullMass x W = ∑ a ∈ Q x W, (a.totient:ℝ)⁻¹ := by
  unfold Q fullMass harmonicFragmentMass fragmentPrimes
  rw [Mass.pow_cap (Nat.cast_nonneg _),Real.rpow_one]

theorem value_bound (t : Tables) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, |RealCell.lifted t q| ≤ C := by
  obtain ⟨C,hC,h⟩ := (Mass.F_bounded t).exists_pos_norm_le
  refine ⟨C,hC.le,fun q => ?_⟩
  rw [←Real.norm_eq_abs]
  exact h _ ⟨fun i _ => q i,rfl⟩

theorem erased_bound (t : Tables) (i : Owner) (hx : 1 < x) (hw : 0 < W)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ q, |RealCell.lifted t q| ≤ C)
    (s : Harmonic.Ret i x) :
    |erased t W i s| ≤ C*(fullMass x W / Bx x W)/rho := by
  let f := fun a : Harmonic.Axis x => Harmonic.value t W (Harmonic.restore i a s)
  let S := univ.filter (fun a => f a ≠ 0)
  have hS : S.image ownerRoot ⊆ Q x W := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    simpa only [Harmonic.restore_value] using
      Mass.permitted_Q hx _ (Mass.value_permitted t _ (mem_filter.mp ha).2) i
  have hm : (∑ a : Harmonic.Axis x, |f a / (ownerRoot a).totient|) ≤ C*fullMass x W := by
    rw [mass_eq,mul_sum,←sum_subset (filter_subset (fun a => f a ≠ 0) univ)
      (fun a _ ha => by
        have he : f a = 0 := by simpa using ha
        rw [he,zero_div,abs_zero])]
    refine sum_le_sum_of_injOn ownerRoot (Mass.owner_inj x).injOn hS
      (fun a ha => ?_) (fun _ _ _ => by positivity)
    have he : |f a| ≤ C := by
      have hv := Mass.value_permitted t _ (mem_filter.mp ha).2
      change |Harmonic.value t W (Harmonic.restore i a s)| ≤ C
      rw [Harmonic.value,ite_eq_left hv]
      exact hf _
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (ownerRoot a).totient : (0:ℝ) ≤ (ownerRoot a).totient),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  rw [erased,abs_mul,abs_of_pos (inv_pos.mpr (Harmonic.BR_pos hx hw))]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hm)
    (inv_pos.mpr (Harmonic.BR_pos hx hw)).le).trans ?_
  rw [BR]
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev];ring)

theorem weight_bound (t : Tables) (i : Owner) (hx : 1 < x) (hw : 0 < W)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ q, |RealCell.lifted t q| ≤ C)
    (u : Leg t x W i) :
    |weight u| ≤ (BR x W)⁻¹^36 * (C*(fullMass x W/Bx x W)/rho/G x W) := by
  have hb := Harmonic.BR_pos hx hw
  rw [weight,abs_mul,abs_of_nonneg (by positivity),abs_div,abs_of_pos (Harmonic.G_pos hx W)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (erased_bound t i hx hw hc hf _)
    (Harmonic.G_pos hx W).le) (by positivity)

#print axioms active_part
#print axioms weighted_error
#print axioms mass_eq
#print axioms value_bound
#print axioms erased_bound
#print axioms weight_bound
end
end PrimeGap37.Helmert.Period

end

section


/-! target168_helmcert_audit.md §8. Vanishing at the same prime scale
after exact affine period averaging, with no interval estimate assumed. -/
open Finset PrimeGap186 Filter
open scoped Topology
namespace PrimeGap37.Helmert.Period
noncomputable section
open Box (Owner)
open Bridge (Tables rho)
open Harmonic (independent BR Bx Pscale G)
open Local (Index overlapError)
open Mass (fullMass normalizedError W)
variable {x w : ℕ}

theorem eventually_large (H : Finset ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ p : Index x (W H x), 168 < p.val := by
  have h : ∀ᶠ x : ℕ in atTop, ∀ p ∈ Nat.primesLE 168, p ∣ W H x := by
    refine (eventually_all_finset _).mpr ?_
    exact fun _ hp => (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_prime_dvd_presieving H (Nat.prime_of_mem_primesLE hp))
  filter_upwards [h] with x hx
  intro p
  by_contra! he
  exact Local.not_dvd p (hx p.val (Nat.mem_primesLE.mpr ⟨he,Local.is_prime p⟩))

theorem normalization (hx : 1 < x) (hw : 0 < w) (C : ℝ) :
    (x:ℝ)/w * (((BR x w)⁻¹^36 * (C*(fullMass x w/Bx x w)/rho/G x w))^2 *
      ((fullMass x w)^37 * overlapError x w)) / Pscale x w =
    normalizedError x w C := by
  rw [normalizedError,←Harmonic.tensor_prime_factor hx hw]
  have hb := (Harmonic.Bx_pos hx hw).ne'
  simp only [div_eq_mul_inv]
  field_simp

theorem compare (t : Tables) (i : Owner) (hx : 1 < x) (hw : 0 < w)
    (hp : ∀ p : Index x w, 168 < p.val)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ q, |RealCell.lifted t q| ≤ C) :
    (x:ℝ)/w * |mean t x w i - independent t x w i| / Pscale x w ≤
      normalizedError x w C := by
  have hB := Harmonic.Bx_pos hx hw
  have hR := Harmonic.BR_pos hx hw
  have hG := Harmonic.G_pos hx w
  have hρ := Mass.rho_positive
  have hf₀ : 0 < fullMass x w := harmonic_fragment_mass_pos _ _ _
  rw [←normalization hx hw]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (weighted_error t i hx hp (by positivity) (weight_bound t i hx hw hc hf))
    (by positivity)) (Harmonic.Pscale_pos hx hw).le

theorem compare_limit (t : Tables) (i : Owner) (H : Finset ℕ) :
    Tendsto (fun x : ℕ => (x:ℝ)/(W H x) *
      |mean t x (W H x) i - independent t x (W H x) i| / Pscale x (W H x))
      atTop (𝓝 0) := by
  obtain ⟨C,hc,hf⟩ := value_bound t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Mass.normalized_zero H C) ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_nonneg (by positivity) (Harmonic.Pscale_pos hx (Mass.W_positive H x)).le
  · filter_upwards [eventually_gt_atTop 1,eventually_large H] with x hx hp
    exact compare t i hx (Mass.W_positive H x) hp hc hf

theorem mean_zero (t : Tables) (i : Owner) (H : Finset ℕ) :
    Tendsto (fun x : ℕ => (x:ℝ)/(W H x) * mean t x (W H x) i / Pscale x (W H x))
      atTop (𝓝 0) := by
  have h := (Mass.independent_zero t H i).add (compare_limit t i H)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    have hm : 0 ≤ mean t x (W H x) i :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    exact div_nonneg (by positivity) (Harmonic.Pscale_pos hx (Mass.W_positive H x)).le
  · filter_upwards [eventually_gt_atTop 1] with x hx
    rw [←add_div,←mul_add]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (Harmonic.Pscale_pos hx (Mass.W_positive H x)).le
    linarith only [le_abs_self (mean t x (W H x) i - independent t x (W H x) i)]

#print axioms eventually_large
#print axioms normalization
#print axioms compare
#print axioms compare_limit
#print axioms mean_zero
end
end PrimeGap37.Helmert.Period

end
