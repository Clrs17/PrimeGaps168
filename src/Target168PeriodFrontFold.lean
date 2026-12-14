import Target168PeriodFrontPeeling
import Target168PeriodFrontEnergy

/-! target168_periodfront_window.md §§10–11. Actual determinant labels after
extracting T = E j. Preserve the signs of the two frequencies and of k. -/
noncomputable section
open Finset PrimeGap182Audit
namespace PrimeGap37.PeriodFront.Window

def marked (a b T H : ℕ) (t : Triple) : Prop :=
  -(H:ℤ)≤t.1.1 ∧ t.1.1≤H ∧ (T:ℤ)∣det b a t

def fibre (a b T : ℕ) (F : Finset Triple) (n : ℤ) :=
  F.filter (fun t => value b a T t=n)

theorem signed_divisors (n : ℤ) : n.divisors.card ≤ n.natAbs.divisors.card * 2 := by
  let f (k : ℤ) := (k.natAbs,decide (0 ≤ k))
  rw [← Fintype.card_bool,← card_univ,← card_product]
  refine card_le_card_of_injOn f ?_ ?_
  · intro k hk
    exact mem_product.mpr ⟨Int.mem_divisors_iff_natAbs_mem_divisors_natAbs.mp hk,mem_univ _⟩
  intro k _ l _ he
  simp only [f,Prod.mk.injEq] at he
  have hs : 0 ≤ k ↔ 0 ≤ l := by simpa using he.2
  omega

theorem determinant_count {a b T H : ℕ} (hc : a.Coprime b) (hb : 0<b)
    (F : Finset Triple) (hf : ∀ t ∈ F, marked a b T H t) {n : ℤ} (hn : n≠0) :
    (fibre a b T F n).card ≤ n.natAbs.divisors.card * (2*(2*H/b+1)) := by
  have hp : (0:ℤ)<b := by exact_mod_cast hb
  have hi := product_multiplicity (H:=(H:ℤ)) (E:=(T:ℤ)) hp hc.symm.isCoprime hn hf
  rw [Int.card_Icc,show (2:ℤ)*H=((2*H:ℕ):ℤ) by simp,← Int.natCast_ediv,
    sub_zero,← Int.natCast_succ,Int.toNat_natCast] at hi
  rw [← mul_assoc]
  exact hi.trans (Nat.mul_le_mul_right _ (signed_divisors n))

theorem signed_support {j : ℕ} (hj : 0<j) {X : ℝ} (hx : 0<X)
    (S : Finset ℤ) (hs : ∀ n ∈ S, n≠0 ∧ |(j:ℝ)*n|≤X) :
    (S.card:ℝ)≤2*(X/j) := by
  have hp : (0:ℝ)<j := by exact_mod_cast hj
  let f (n : ℤ) := (decide (0≤n),n.natAbs)
  have hi : S.card ≤ ((univ : Finset Bool) ×ˢ Icc 1 ⌊X/j⌋₊).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro n hn
      obtain ⟨hn,hu⟩ := hs n hn
      rw [abs_mul,abs_of_pos hp] at hu
      refine mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨by dsimp [f];omega, Nat.le_floor ?_⟩⟩
      have hh : |(n:ℝ)|≤X/j := (le_div_iff₀ hp).mpr (by linarith)
      simpa [f] using hh
    intro n _ m _ he
    simp only [f,Prod.mk.injEq] at he
    have hc : 0≤n ↔ 0 ≤ m := by simpa using he.1
    omega
  rw [card_product,card_univ,Fintype.card_bool,Nat.card_Icc,Nat.add_sub_cancel] at hi
  have hh : (S.card:ℝ)≤2*(⌊X/j⌋₊:ℝ) := by exact_mod_cast hi
  exact hh.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))

def weight (a b T : ℕ) (F : Finset Triple) (c : Triple → ℂ) (n : ℤ) := ∑ t ∈ fibre a b T F n, c t

theorem weight_norm {a b T H : ℕ} (hc : a.Coprime b) (hb : 0<b)
    (F : Finset Triple) (hf : ∀ t ∈ F, marked a b T H t)
    (c : Triple → ℂ) {C R : ℝ} (hC : 0≤C) (hw : ∀ t ∈ F, ‖c t‖≤C)
    {n : ℤ} (hn : n≠0) (hr : (n.natAbs.divisors.card:ℝ)≤R) :
    ‖weight a b T F c n‖ ≤ 2*R*C*((2*H/b+1:ℕ):ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (determinant_count hc hb F hf hn)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hi
  calc
    _ ≤ ∑ _ ∈ fibre a b T F n, C := sum_le_sum fun t ht => hw t (mem_filter.mp ht).1
    _ = ((fibre a b T F n).card:ℝ)*C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ R*(2*((2*H/b+1:ℕ):ℝ))*C := by
      exact mul_le_mul_of_nonneg_right
        (hi.trans (mul_le_mul_of_nonneg_right hr (by positivity))) hC
    _ = _ := by ring


theorem weight_energy {a b T H j : ℕ} (hc : a.Coprime b) (hb : 0<b)
    (F : Finset Triple) (hf : ∀ t ∈ F, marked a b T H t)
    (c : Triple → ℂ) {C R X : ℝ} (hC : 0≤C) (hw : ∀ t ∈ F, ‖c t‖≤C)
    (hj : 0<j) (hx : 0<X)
    (hs : ∀ n ∈ F.image (value b a T), n≠0 ∧ |(j:ℝ)*n|≤X)
    (hr : ∀ n ∈ F.image (value b a T), (n.natAbs.divisors.card:ℝ)≤R) :
    (∑ n ∈ F.image (value b a T), ‖weight a b T F c n‖^2) ≤
      (4*R*C*((2*H/b+1:ℕ):ℝ))^2 * X/j := by
  let S := F.image (value b a T)
  let V := ((2*H/b+1:ℕ):ℝ)
  have hp : (0:ℝ)<j := by exact_mod_cast hj
  calc
    _ ≤ ∑ _ ∈ S, (2*R*C*V)^2 := by
      exact sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _)
        (weight_norm hc hb F hf c hC hw (hs n hn).1 (hr n hn)) _
    _ = (S.card:ℝ)*(2*R*C*V)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 2*(X/j)*(2*R*C*V)^2 :=
      mul_le_mul_of_nonneg_right (signed_support hj hx S hs) (sq_nonneg _)
    _ ≤ _ := by
      have hh : 0≤(2*R*C*V)^2*(X/j) := by positivity
      change _ ≤ (4*R*C*V)^2*X/j
      rw [mul_div_assoc]
      linarith only [hh]

#print axioms weight_energy


theorem value_scale {a b E j : ℕ} (hE : 0<E) (t : Triple)
    (ht : ((E*j:ℕ):ℤ)∣det b a t) :
    (j:ℤ)*value b a (E*j:ℕ) t = value b a E t := by
  have hp : (E:ℤ)≠0 := by exact_mod_cast hE.ne'
  have h : (E:ℤ)∣det b a t := dvd_trans (by rw [Nat.cast_mul];exact dvd_mul_right _ _) ht
  unfold value
  rw [← mul_assoc]
  congr 1
  apply mul_left_cancel₀ hp
  rw [← mul_assoc,← Nat.cast_mul,Int.mul_ediv_cancel' ht,Int.mul_ediv_cancel' h]

def triple_row (M : ℕ) (η : ∀ p, ZMod p) (j d : ℕ) (θ : ∀ p, ZMod p)
    (a b E : ℕ) (F : Finset Triple) (c : Triple → ℂ) (m : ZMod (j*d) → ℂ) :=
  ∑ t ∈ F, m (value b a E t) * local_sum (j*d) θ 1 (value b a E t) *
    (c t * local_sum M η (j*d) (value b a E t))

theorem folded_row (M : ℕ) (η : ∀ p, ZMod p) (j d : ℕ) (θ : ∀ p, ZMod p)
    (a b E : ℕ) (hE : 0<E) (F : Finset Triple) (c : Triple → ℂ) (m : ZMod (j*d) → ℂ)
    (ht : ∀ t ∈ F, ((E*j:ℕ):ℤ)∣det b a t) :
    triple_row M η j d θ a b E F c m =
      pulled_row M η j d θ (F.image (value b a (E*j:ℕ))) (weight a b (E*j) F c) m := by
  have hmap : ∀ t ∈ F, value b a (E*j:ℕ) t ∈ F.image (value b a (E*j:ℕ)) :=
    fun _ => mem_image_of_mem _
  unfold triple_row pulled_row
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun n _ => ?_
  simp only [weight,fibre,sum_mul,mul_sum]
  refine sum_congr rfl fun t ht' => ?_
  obtain ⟨hh,he⟩ := mem_filter.mp ht'
  rw [← he,value_scale hE t (ht t hh)]

#print axioms value_scale
#print axioms folded_row


/-- Before the determinant frequencies and k are folded. All dependencies on j,d
and the original (a h₁ − b h₂)/E k are retained. -/
theorem triple_window (hK : AllIncidenceRankFourBounds) (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ M : ℕ, ∀ [NeZero M], Squarefree M →
      ∀ η : (∀ p, ZMod p), (∀ p ∈ M.primeFactors, IsUnit (η p)) →
      ∀ D X : ℝ, 0<D → 0<X → 2*X<M →
      ∀ j : ℕ, Squarefree j → j.Coprime M →
      ∀ U : Finset ℕ, (∀ d ∈ U, d.Coprime M ∧ Squarefree (j*d) ∧ D≤j*(d:ℝ) ∧ j*(d:ℝ)≤2*D) →
      ∀ θ : (ℕ → ∀ p, ZMod p), (∀ d ∈ U, ∀ p ∈ (j*d).primeFactors, IsUnit (θ (j*d) p)) →
      ∀ a b E H : ℕ, a.Coprime b → 0<b → 0<E →
      ∀ F : Finset Triple, (∀ t ∈ F, marked a b (E*j) H t) →
      (∀ t ∈ F, value b a E t≠0 ∧ |(value b a E t:ℝ)|≤X) →
      ∀ c : Triple → ℂ, ∀ C : ℝ, 0≤C → (∀ t ∈ F, ‖c t‖≤C) →
      ∀ B : ℝ, ∀ m : (∀ d, ZMod d → ℂ), (∀ d ∈ U, ∀ t, ‖m (j*d) t‖≤B) →
      ‖∑ d ∈ U, triple_row M η j d (θ (j*d)) a b E F c (m (j*d))‖^2 ≤
        K * (M:ℝ)^ε * D^2 * B^2 * (D+X*Real.sqrt M/D+Real.sqrt M) *
          ((C*((2*H/b+1:ℕ):ℝ))^2*X) / j^4 := by
  have hδ : 0<ε/3 := by positivity
  obtain ⟨K,hk,h⟩ := pulled_window hK _ hδ
  obtain ⟨L,hl,hL⟩ := PrimeGap186.exists_card_divisors_bound hδ
  refine ⟨16*K*L^2,by positivity,?_⟩
  intro M _ hM η hη D X hd hx hq j hj hc U hu θ hθ a b E H hab hb hE F hf hs c C hC hw B m hm
  let S := F.image (value b a (E*j:ℕ))
  have hp : 0<j := Nat.pos_of_ne_zero hj.ne_zero
  have h1 : (1:ℝ)≤j := by exact_mod_cast hp
  have ht : ∀ n ∈ S, n≠0 ∧ |(j:ℝ)*n|≤X := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    have he := value_scale hE t (hf t ht).2.2
    have hi := hs t ht
    rw [← he] at hi
    exact ⟨right_ne_zero_of_mul hi.1,by simpa using hi.2⟩
  have hr : ∀ n ∈ S, (n.natAbs.divisors.card:ℝ)≤ L*(M:ℝ)^(ε/3) := by
    intro n hn
    obtain ⟨hz,hn⟩ := ht n hn
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<j)] at hn
    have hh : (n.natAbs:ℝ)≤M := by
      have he := mul_le_mul_of_nonneg_right h1 (abs_nonneg (n:ℝ))
      have hb : |(n:ℝ)|≤M := by linarith
      simpa using hb
    exact (hL _ (Int.natAbs_ne_zero.mpr hz)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hh hδ.le) hl.le)
  have hW := weight_energy hab hb F hf c hC hw hp hx ht hr
  have hbound := h M hM η hη D X hd hx hq j hj hc U hu θ hθ S (fun n hn => (ht n hn).2)
    _ _ hW B m hm
  have heq : (∑ d ∈ U, triple_row M η j d (θ (j*d)) a b E F c (m (j*d))) =
      ∑ d ∈ U, pulled_row M η j d (θ (j*d)) S (weight a b (E*j) F c) (m (j*d)) := by
    exact sum_congr rfl fun d _ => folded_row _ _ _ _ _ _ _ _ hE _ _ _ (fun t ht => (hf t ht).2.2)
  rw [heq]
  refine hbound.trans (le_of_eq ?_)
  have hm' : (0:ℝ)<M := by linarith
  have hpow : (M:ℝ)^ε=(M:ℝ)^(ε/3)*(M:ℝ)^(ε/3)*(M:ℝ)^(ε/3) := by
    rw [← Real.rpow_add hm',← Real.rpow_add hm',show ε/3+ε/3+ε/3=ε by ring]
  rw [hpow]
  ring

#print axioms PrimeGap186.exists_card_divisors_bound
#print axioms PrimeGap37.PeriodFront.product_multiplicity
#print axioms triple_window

#print axioms signed_divisors
#print axioms determinant_count
#print axioms signed_support
#print axioms weight_norm
end PrimeGap37.PeriodFront.Window




