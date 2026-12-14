import Target168ExtFLocal

 

open Finset
open scoped Classical

namespace PrimeGap37.ExtF

open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Others)
open Local (Index)
open Mass (fullMass)
open GateAuditCenter (Hits support modulus Word Key amp weight free pos Item key
  key_injective mem_support)

noncomputable section

/-- The per-prime local factor of a colouring at one hit pattern. -/
def localFactor (p : ℕ) (i : Owner) (k : Others i) (a b : Key i) (t : Bool × Bool) : ℝ :=
  (if ((t.1 = true → a = some k) ∧ (t.2 = true → b = some k)) then (1 : ℝ) else 0) *
    |weight p a t.1| * |weight p b t.2|

theorem localSum_eq (p : ℕ) (i : Owner) (k : Others i) (t : Bool × Bool) :
    localSum p i k t = ∑ a : Key i, ∑ b : Key i, localFactor p i k a b t := rfl

theorem localFactor_nonneg (p : ℕ) (i : Owner) (k : Others i) (a b : Key i) (t : Bool × Bool) :
    0 ≤ localFactor p i k a b t := by
  unfold localFactor
  exact mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (abs_nonneg _)) (abs_nonneg _)

theorem localSum_nonneg (p : ℕ) (i : Owner) (k : Others i) (t : Bool × Bool) :
    0 ≤ localSum p i k t := by
  rw [localSum_eq]
  exact sum_nonneg fun a _ => sum_nonneg fun b _ => localFactor_nonneg p i k a b t

theorem abs_amp {x w : ℕ} {i : Owner} (a b : Word x w i) (e : Hits x w) :
    |amp a b e| = ∏ p : Index x w,
      |weight p.val (a p) (e p).1| * |weight p.val (b p) (e p).2| := by
  rw [amp, Finset.abs_prod]
  refine prod_congr rfl fun p _ => abs_mul _ _

/-- The assignment indicator is the product of the per-prime indicators. -/
theorem assigned_indicator {x w : ℕ} {i : Owner} (ω : Colour x w i) (a b : Word x w i)
    (e : Hits x w) :
    (if assigned ω a b e then (1 : ℝ) else 0) =
      ∏ p : Index x w,
        if ((e p).1 = true → a p = some (ω p)) ∧ ((e p).2 = true → b p = some (ω p))
          then (1 : ℝ) else 0 := by
  by_cases h : assigned ω a b e
  · rw [ite_eq_left h]
    exact (prod_eq_one fun p _ => ite_eq_left (h p)).symm
  · rw [ite_eq_right h]
    obtain ⟨p, hp⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ p) (ite_eq_right hp)).symm

theorem assigned_abs_amp {x w : ℕ} {i : Owner} (ω : Colour x w i) (a b : Word x w i)
    (e : Hits x w) :
    (if assigned ω a b e then (1 : ℝ) else 0) * |amp a b e| =
      ∏ p : Index x w, localFactor p.val i (ω p) (a p) (b p) (e p) := by
  rw [assigned_indicator, abs_amp, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  unfold localFactor
  ring

/-- The per-prime factor of the fibre of a fixed support. -/
def fibreFactor (x w : ℕ) (i : Owner) (ω : Colour x w i) (S : Finset (Index x w))
    (p : Index x w) (a b : Key i) : ℝ :=
  if p ∈ S then
    localFactor p.val i (ω p) a b (true, false) + localFactor p.val i (ω p) a b (false, true) +
      localFactor p.val i (ω p) a b (true, true)
  else localFactor p.val i (ω p) a b (false, false)

theorem fibreFactor_nonneg (x w : ℕ) (i : Owner) (ω : Colour x w i) (S : Finset (Index x w))
    (p : Index x w) (a b : Key i) : 0 ≤ fibreFactor x w i ω S p a b := by
  unfold fibreFactor
  split_ifs
  · linarith [localFactor_nonneg p.val i (ω p) a b (true, false),
      localFactor_nonneg p.val i (ω p) a b (false, true),
      localFactor_nonneg p.val i (ω p) a b (true, true)]
  · exact localFactor_nonneg p.val i (ω p) a b (false, false)

theorem localScale_one_le (p : ℕ) (hp : 1 < (p : ℝ)) : 1 ≤ Local.localScale p := by
  unfold Local.localScale
  linarith [show 0 ≤ 1 / ((p : ℝ) - 1) by positivity]

/-- `F_p^2 ≤ L_p^72`. -/
theorem Fmass_sq_le (p : ℕ) (hp : 1 < (p : ℝ)) :
    (Fmass p) ^ 2 ≤ (Local.localScale p) ^ 72 := by
  have hF : 0 ≤ Fmass p := by unfold Fmass; positivity
  calc (Fmass p) ^ 2 ≤ ((Local.localScale p) ^ 36) ^ 2 := pow_le_pow_left₀ hF (Fmass_le hp) 2
    _ = (Local.localScale p) ^ 72 := by ring

/-- `2 L_p F_p + L_p^2 ≤ 3 L_p^72`. -/
theorem hit_cost_le (p : ℕ) (hp : 1 < (p : ℝ)) :
    2 * Local.localScale p * Fmass p + (Local.localScale p) ^ 2 ≤
      3 * (Local.localScale p) ^ 72 := by
  have hF := Fmass_le hp
  have h1 : 1 ≤ Local.localScale p := localScale_one_le p hp
  have h0 : 0 ≤ Local.localScale p := by linarith
  have hm : Local.localScale p * Fmass p ≤ (Local.localScale p) ^ 37 := by
    calc Local.localScale p * Fmass p ≤ Local.localScale p * (Local.localScale p) ^ 36 :=
          mul_le_mul_of_nonneg_left hF h0
      _ = (Local.localScale p) ^ 37 := by ring
  have h37 : (Local.localScale p) ^ 37 ≤ (Local.localScale p) ^ 72 :=
    pow_le_pow_right₀ h1 (by norm_num)
  have h2 : (Local.localScale p) ^ 2 ≤ (Local.localScale p) ^ 72 :=
    pow_le_pow_right₀ h1 (by norm_num)
  linarith

/-- Pointwise comparison of products of nonnegative real factors. -/
theorem prod_le_prod_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (h0 : ∀ p ∈ s, 0 ≤ f p) (h1 : ∀ p ∈ s, f p ≤ g p) :
    ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp, prod_insert hp]
    have hfp : 0 ≤ f p := h0 p (mem_insert_self p s)
    have hgp : 0 ≤ g p := le_trans hfp (h1 p (mem_insert_self p s))
    have hfs : 0 ≤ ∏ q ∈ s, f q := prod_nonneg fun q hq => h0 q (mem_insert_of_mem hq)
    have hle : ∏ q ∈ s, f q ≤ ∏ q ∈ s, g q :=
      ih (fun q hq => h0 q (mem_insert_of_mem hq)) (fun q hq => h1 q (mem_insert_of_mem hq))
    exact mul_le_mul (h1 p (mem_insert_self p s)) hle hfs hgp

/-- The fibre bound for a fixed support: `36^{|S|} · 3^{|S|} · M^72 = 108^{|S|} M^72`. -/
theorem fibre_bound {x w : ℕ} {i : Owner} (ω : Colour x w i) (S : Finset (Index x w))
    (hp : ∀ p : Index x w, 1 < (p.val : ℝ)) :
    (∑ u : Item i x w, ∑ v : Item i x w, ∑ e : Hits x w,
      if support e = S then
        (36 : ℝ) ^ S.card * (if assigned ω (key u) (key v) e then (1 : ℝ) else 0) *
          |amp (key u) (key v) e|
      else 0) ≤ (108 : ℝ) ^ S.card * (fullMass x w) ^ 72 := by
  have hinner : ∀ u v : Item i x w,
      (∑ e : Hits x w, if support e = S then
        (36 : ℝ) ^ S.card * (if assigned ω (key u) (key v) e then (1 : ℝ) else 0) *
          |amp (key u) (key v) e| else 0) =
      (36 : ℝ) ^ S.card * ∏ p : Index x w, fibreFactor x w i ω S p (key u p) (key v p) := by
    intro u v
    have h1 : (∑ e : Hits x w, if support e = S then
        (36 : ℝ) ^ S.card * (if assigned ω (key u) (key v) e then (1 : ℝ) else 0) *
          |amp (key u) (key v) e| else 0) =
      (36 : ℝ) ^ S.card * ∑ e : Hits x w, if support e = S then
        ∏ p : Index x w, localFactor p.val i (ω p) (key u p) (key v p) (e p) else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : support e = S
      · rw [ite_eq_left he, ite_eq_left he, ← assigned_abs_amp ω (key u) (key v) e]
        ring
      · rw [ite_eq_right he, ite_eq_right he, mul_zero]
    rw [h1, sum_support_prod S (fun p t => localFactor p.val i (ω p) (key u p) (key v p) t)]
    have hprod : (∏ p ∈ univ \ S, localFactor p.val i (ω p) (key u p) (key v p) (false, false)) *
        (∏ p ∈ S, (localFactor p.val i (ω p) (key u p) (key v p) (true, false) +
          localFactor p.val i (ω p) (key u p) (key v p) (false, true) +
          localFactor p.val i (ω p) (key u p) (key v p) (true, true))) =
        ∏ p : Index x w, fibreFactor x w i ω S p (key u p) (key v p) := by
      rw [← prod_sdiff (subset_univ S)]
      refine congrArg₂ (HMul.hMul : ℝ → ℝ → ℝ) ?_ ?_
      · refine prod_congr rfl fun p hp => ?_
        rw [fibreFactor, ite_eq_right (mem_sdiff.mp hp).2]
      · refine prod_congr rfl fun p hp => ?_
        rw [fibreFactor, ite_eq_left hp]
    rw [hprod]
  have hsum : ∀ p : Index x w,
      (∑ a : Key i, ∑ b : Key i, fibreFactor x w i ω S p a b) =
        if p ∈ S then localSum p.val i (ω p) (true, false) + localSum p.val i (ω p) (false, true) +
            localSum p.val i (ω p) (true, true)
        else localSum p.val i (ω p) (false, false) := by
    intro p
    by_cases hpS : p ∈ S
    · simp only [fibreFactor, hpS, ite_true]
      simp only [sum_add_distrib]
      rfl
    · simp only [fibreFactor, hpS, ite_false]
      rfl
  have hM : (∏ p : Index x w, (Local.localScale p.val) ^ 72) = (fullMass x w) ^ 72 := by
    simp only [Finset.prod_pow]
    rw [Local.scale_product x w]
    rfl
  have h3 : (∏ p : Index x w, if p ∈ S then (3 : ℝ) else 1) = 3 ^ S.card := by
    rw [← prod_sdiff (subset_univ S)]
    have ha : (∏ p ∈ univ \ S, if p ∈ S then (3 : ℝ) else 1) = 1 :=
      prod_eq_one fun p hp => ite_eq_right (mem_sdiff.mp hp).2
    have hb : (∏ p ∈ S, if p ∈ S then (3 : ℝ) else 1) = 3 ^ S.card := by
      rw [prod_congr rfl fun p hp => ite_eq_left hp, prod_const]
    rw [ha, hb, one_mul]
  calc (∑ u : Item i x w, ∑ v : Item i x w, ∑ e : Hits x w,
        if support e = S then
          (36 : ℝ) ^ S.card * (if assigned ω (key u) (key v) e then (1 : ℝ) else 0) *
            |amp (key u) (key v) e|
        else 0)
      = ∑ u : Item i x w, ∑ v : Item i x w,
          (36 : ℝ) ^ S.card * ∏ p : Index x w, fibreFactor x w i ω S p (key u p) (key v p) :=
        sum_congr rfl fun u _ => sum_congr rfl fun v _ => hinner u v
    _ = (36 : ℝ) ^ S.card * ∑ u : Item i x w, ∑ v : Item i x w,
          ∏ p : Index x w, fibreFactor x w i ω S p (key u p) (key v p) := by
        simp only [Finset.mul_sum]
    _ ≤ (36 : ℝ) ^ S.card * ∏ p : Index x w, ∑ a : Key i, ∑ b : Key i,
          fibreFactor x w i ω S p a b :=
        mul_le_mul_of_nonneg_left (tensor_bound (fibreFactor x w i ω S)
          (fibreFactor_nonneg x w i ω S)) (by positivity)
    _ = (36 : ℝ) ^ S.card * ∏ p : Index x w,
          (if p ∈ S then localSum p.val i (ω p) (true, false) + localSum p.val i (ω p) (false, true) +
              localSum p.val i (ω p) (true, true)
           else localSum p.val i (ω p) (false, false)) :=
        congrArg _ (prod_congr rfl fun p _ => hsum p)
    _ ≤ (36 : ℝ) ^ S.card * ∏ p : Index x w,
          (if p ∈ S then (3 : ℝ) * (Local.localScale p.val) ^ 72
           else (Local.localScale p.val) ^ 72) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine prod_le_prod_nonneg univ _ _ (fun p _ => ?_) (fun p _ => ?_)
        · by_cases hpS : p ∈ S
          · rw [ite_eq_left hpS]
            linarith [localSum_nonneg p.val i (ω p) (true, false),
              localSum_nonneg p.val i (ω p) (false, true),
              localSum_nonneg p.val i (ω p) (true, true)]
          · rw [ite_eq_right hpS]
            exact localSum_nonneg p.val i (ω p) (false, false)
        · by_cases hpS : p ∈ S
          · rw [ite_eq_left hpS, ite_eq_left hpS, localSum_left p (ω p) (hp p),
              localSum_right p (ω p) (hp p), localSum_both p (ω p) (hp p)]
            have hc := hit_cost_le p.val (hp p)
            linarith
          · rw [ite_eq_right hpS, ite_eq_right hpS, localSum_none p (ω p) (hp p)]
            exact Fmass_sq_le p.val (hp p)
    _ = (36 : ℝ) ^ S.card * ((∏ p : Index x w, (Local.localScale p.val) ^ 72) *
          (∏ p : Index x w, if p ∈ S then (3 : ℝ) else 1)) := by
        congr 1
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun p _ => ?_
        by_cases hpS : p ∈ S
        · rw [ite_eq_left hpS, ite_eq_left hpS]
          ring
        · rw [ite_eq_right hpS, ite_eq_right hpS, mul_one]
    _ = (108 : ℝ) ^ S.card * (fullMass x w) ^ 72 := by
        rw [hM, h3]
        have h36 : (36 : ℝ) ^ S.card * (3 : ℝ) ^ S.card = (108 : ℝ) ^ S.card := by
          rw [← mul_pow]
          norm_num
        calc (36 : ℝ) ^ S.card * ((fullMass x w) ^ 72 * 3 ^ S.card)
            = (36 : ℝ) ^ S.card * 3 ^ S.card * (fullMass x w) ^ 72 := by ring
          _ = (108 : ℝ) ^ S.card * (fullMass x w) ^ 72 := by rw [h36]

#print axioms localFactor
#print axioms abs_amp
#print axioms assigned_indicator
#print axioms assigned_abs_amp
#print axioms fibreFactor
#print axioms Fmass_sq_le
#print axioms hit_cost_le
#print axioms fibre_bound

end
end PrimeGap37.ExtF
