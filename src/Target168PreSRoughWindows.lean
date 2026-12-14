import Target168PreUXMarkSW
import Target168PreUXTriGrid

/-! Full rough colours in the three first-crossing terms.
Each integer in strongSlab has a unique largest prime p. Its quotient u
may still be divisible by p. The original two slabs constrain the same
prime at once, before any progression or auxiliary mask is chosen.
Use 186:120994–121108 via PreU.all_windows. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreRough
open PreUX
open PreU (primeInterval HasWindows)
open PeriodFront.Outer (supported shortSW)
open RoughInner (wt)
variable {A x j d u v n p q R b : ℕ} {l N : ℝ} {i : ℕ × ℕ}

def candidates (A x j : ℕ) (l : ℝ) (u : ℕ) :=
  (Icc 1 (2*x)).filter fun p => u*p ∈ strongSlab A x j ∧ l ≤ wt x p ∧
    ∀ q ∈ u.primeFactors, l ≤ wt x q ∧ q ≤ p

theorem connected (hx : 1 < x) :
    Set.OrdConnected (candidates A x j l u : Set ℕ) := by
  constructor
  intro p hp q hq r hr
  obtain ⟨hp0,hp1,hp2,hp3⟩ := mem_filter.mp hp
  obtain ⟨hq0,hq1,_⟩ := mem_filter.mp hq
  have h1 := Nat.mul_le_mul_left u hr.1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp0).1.trans hr.1,
    hr.2.trans (mem_Icc.mp hq0).2⟩,mem_filter.mpr ⟨slab_between (mem_filter.mp hp1).1
      (mem_filter.mp hq1).1 h1 (Nat.mul_le_mul_left u hr.2),
      (mem_filter.mp hp1).2.trans_le h1⟩,
    hp2.trans (wt_mono hx (mem_Icc.mp hp0).1 hr.1),
    fun t ht => ⟨(hp3 t ht).1,(hp3 t ht).2.trans hr.1⟩⟩

theorem choose_factor (hn : n ∈ strongSlab A x j)
    (h : ∀ t ∈ n.primeFactors, l ≤ wt x t) :
    ∃ u ∈ Icc 1 (2*x), ∃ p ∈ candidates A x j l u, p.Prime ∧ u*p = n := by
  obtain ⟨hs,h0⟩ := mem_filter.mp hn
  obtain ⟨hn0,hn1⟩ := mem_Icc.mp (mem_filter.mp hs).1
  obtain ⟨p,hp,he⟩ := exists_max_image n.primeFactors id (Nat.nonempty_primeFactors.mpr h0)
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨n/p,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hd) hpr.pos,
    (Nat.div_le_self n p).trans hn1⟩,p,?_,hpr,Nat.div_mul_cancel hd⟩
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,(Nat.le_of_dvd hn0 hd).trans hn1⟩,
    (Nat.div_mul_cancel hd).symm ▸ hn,h p hp,?_⟩
  intro q hq
  have h' := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (Nat.ne_of_gt hn0) hq
  exact ⟨h q h',he q h'⟩

theorem chosen_valid (hc : p ∈ candidates A x j l u) (hp : p.Prime) :
    u*p ∈ strongSlab A x j ∧
      ∀ q ∈ (u*p).primeFactors, l ≤ wt x q ∧ q ≤ p := by
  obtain ⟨_,hs,hl,ht⟩ := mem_filter.mp hc
  refine ⟨hs,?_⟩
  intro q hq
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
  rcases hpr.dvd_mul.mp hd with h|h
  · have hu : u ≠ 0 := by
      intro he
      have hh := (mem_filter.mp hs).2
      simp [he] at hh
    exact ht q (hpr.mem_primeFactors h hu)
  rw [(Nat.prime_dvd_prime_iff_eq hpr hp).mp h]
  exact ⟨hl,le_rfl⟩

theorem chosen_unique (hc : p ∈ candidates A x j l u) (hp : p.Prime)
    (hc' : q ∈ candidates A x j l v) (hq : q.Prime) (he : u*p = v*q) :
    u=v ∧ p=q := by
  have h := chosen_valid hc hp
  have g := chosen_valid hc' hq
  have hz : 0 < u*p := zero_lt_one.trans (mem_filter.mp h.1).2
  have hz' : 0 < v*q := zero_lt_one.trans (mem_filter.mp g.1).2
  have h1 := (g.2 p (hp.mem_primeFactors (he ▸ dvd_mul_left p u) hz'.ne')).2
  have h2 := (h.2 q (hq.mem_primeFactors (he.symm ▸ dvd_mul_left q v) hz.ne')).2
  have hh := le_antisymm h1 h2
  subst q
  exact ⟨Nat.eq_of_mul_eq_mul_right hp.pos he,rfl⟩

def pieces (A x j : ℕ) (l : ℝ) (R b : ℕ) (i : ℕ × ℕ) :=
  portion (candidates A x j l i.2) x R b (i.1*i.2)

def live (A x j : ℕ) (l : ℝ) (R b : ℕ) :=
  ((Icc 1 (2*x)) ×ˢ (Icc 1 (2*x))).filter fun i => (pieces A x j l R b i).Nonempty

theorem live_spec (h : i ∈ live A x j l R b) :
    i.1*i.2 ∈ portions (candidates A x j l i.2) x R b := by
  obtain ⟨hm,hn⟩ := mem_filter.mp h
  obtain ⟨hp,hp'⟩ := mem_product.mp hm
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hp).1 (mem_Icc.mp hp').1,?_⟩,hn⟩
  obtain ⟨p,hp⟩ := hn
  have hh := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).2).1
  exact (Nat.le_of_dvd hh.1 (dvd_mul_right _ _)).trans hh.2

#print axioms connected
#print axioms choose_factor
#print axioms chosen_valid
#print axioms chosen_unique
#print axioms live_spec

theorem fixed_d (hd : 0 < d) (w : ℂ) (A x j : ℕ) (l : ℝ) (R b n : ℕ) :
    (∑ u ∈ Icc 1 (2*x), ∑ p ∈ pieces A x j l R b (d,u),
      if d*u*p=n then if p.Prime then w else 0 else 0) =
    if n ∈ slab R x b ∧ d ∣ n ∧ n/d ∈ strongSlab A x j ∧
       ∀ t ∈ (n/d).primeFactors, l ≤ wt x t then w else 0 := by
  have hquot (u p : ℕ) (he : d*u*p=n) : n/d=u*p := by
    rw [←he,mul_assoc,Nat.mul_div_cancel_left _ hd]
  by_cases h : n ∈ slab R x b ∧ d ∣ n ∧ n/d ∈ strongSlab A x j ∧
       ∀ t ∈ (n/d).primeFactors, l ≤ wt x t
  · rw [ite_eq_left h]
    obtain ⟨hs,hd',hu,ht⟩ := h
    obtain ⟨u,hu',p,hp,hpr,he⟩ := choose_factor hu ht
    have he' : d*u*p=n := by rw [mul_assoc,he,Nat.mul_div_cancel' hd']
    have hp' : p ∈ pieces A x j l R b (d,u) := mem_filter.mpr ⟨hp,he'.symm ▸ hs⟩
    rw [sum_eq_single_of_mem _ hu']
    · rw [sum_eq_single_of_mem _ hp']
      · simp only [he',hpr,↓reduceIte]
      intro q hq hh
      split
      next heq =>
        split
        next hpr' => exact (hh (chosen_unique (mem_filter.mp hq).1 hpr' hp hpr
          ((hquot u q heq).symm.trans he.symm)).2).elim
        rfl
      rfl
    intro v _ hv
    refine sum_eq_zero fun q hq => ?_
    split
    next heq =>
      split
      next hpr' => exact (hv (chosen_unique (mem_filter.mp hq).1 hpr' hp hpr
        ((hquot v q heq).symm.trans he.symm)).1).elim
      rfl
    rfl
  rw [ite_eq_right h]
  refine sum_eq_zero fun u _ => sum_eq_zero fun p hp => ?_
  split
  next he =>
    split
    next hpr =>
      obtain ⟨hc,hs⟩ := mem_filter.mp hp
      have hh := chosen_valid hc hpr
      apply (h ?_).elim
      refine ⟨he ▸ hs,⟨u*p,by rw [←mul_assoc,he]⟩,?_⟩
      rw [hquot u p he]
      exact ⟨hh.1,fun t ht => (hh.2 t ht).1⟩
    rfl
  rfl

theorem sum_exact (hx : 1 < x) (A j : ℕ) (l : ℝ) (R b : ℕ) (g : ℕ → ℝ) :
    side (conv g (fun u => if u ∈ strongSlab A x j then finePhi x l u else 0)) R x b =
      ∑ i ∈ live A x j l R b, primeInterval (i.1*i.2)
        (lo (pieces A x j l R b i)) (hi (pieces A x j l R b i)) (g i.1) := by
  have hr :
      (∑ i ∈ live A x j l R b, primeInterval (i.1*i.2)
        (lo (pieces A x j l R b i)) (hi (pieces A x j l R b i)) (g i.1)) =
      ∑ i ∈ (Icc 1 (2*x)) ×ˢ (Icc 1 (2*x)), ∑ p ∈ pieces A x j l R b i,
        Finsupp.single (i.1*i.2*p) (if p.Prime then (g i.1:ℂ) else 0) := by
    rw [live,sum_filter]
    refine sum_congr rfl fun i hi' => ?_
    split
    next he =>
      have hh : i ∈ live A x j l R b := mem_filter.mpr ⟨hi',he⟩
      rw [primeInterval,pieces,(portion_ends (connected hx) (live_spec hh)).2.2]
    next he => rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
  rw [hr,sum_product]
  ext n
  simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,side_val,axis]
  have hf (d : ℕ) (hd : d ∈ Icc 1 (2*x)) := fixed_d (mem_Icc.mp hd).1
    (g d:ℂ) A x j l R b n
  rw [sum_congr rfl hf]
  by_cases h : n ∈ slab R x b
  swap
  · simp [h]
  obtain ⟨hn,hn'⟩ := mem_Icc.mp (mem_filter.mp h).1
  have hd : n.divisors ⊆ Icc 1 (2*x) := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd' hn,(Nat.le_of_dvd hn hd').trans hn'⟩
  rw [ite_eq_left h,conv,Complex.ofReal_sum]
  symm
  refine Eq.trans (sum_subset hd ?_).symm ?_
  · intro d _ hg
    have hh : ¬ d ∣ n := fun h' => hg (Nat.mem_divisors.mpr ⟨h',Nat.ne_of_gt hn⟩)
    simp [hh]
  refine sum_congr rfl fun d hd => ?_
  simp only [h,(Nat.mem_divisors.mp hd).1,true_and,finePhi]
  by_cases hh : n/d ∈ strongSlab A x j
  · simp only [hh,true_and,↓reduceIte]
    split <;> simp
  simp [hh]
#print axioms fixed_d
#print axioms sum_exact

theorem harmonic (k x : ℕ) (hL : 1 ≤ Real.log x) :
    (∑ d ∈ Icc 1 (2*x), PreUX.tau d^k / (d:ℝ)) ≤ (3*Real.log x)^(2^k) := by
  have hx0 : (x:ℝ) ≠ 0 := by intro hh; rw [hh,Real.log_zero] at hL; linarith
  refine (sum_card_divisors_pow_div_le_log_pow k (2*x)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hx0]
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  exact pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1 + (Real.log 2 + Real.log x))
    (by linarith : 1 + (Real.log 2 + Real.log x) ≤ 3*Real.log x) _

theorem fee (k : ℕ) (hL : 1 ≤ Real.log x) (g : ℕ → ℝ)
    (hg : ∀ n, 0 < n → |g n| ≤ PreUX.tau n^k * (Real.log x)^k) :
    (∑ i ∈ live A x j l R b, ‖(g i.1:ℂ)‖ / (↑(i.1*i.2:ℕ):ℝ)) ≤
      (3:ℝ)^(2^k+1) * (Real.log x)^((k+2^k+1:ℕ):ℝ) := by
  have ht : 0 ≤ Real.log x := zero_le_one.trans hL
  have hu : (∑ u ∈ Icc 1 (2*x), (1:ℝ) / u) ≤ 3 * Real.log x := by
    simpa using harmonic 0 x hL
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show live A x j l R b ⊆ (Icc 1 (2*x)) ×ˢ (Icc 1 (2*x)) from
      filter_subset _ _) (fun _ _ _ => by positivity)) ?_
  rw [sum_product,Real.rpow_natCast]
  have hd := harmonic k x hL
  calc
    _ ≤ ((∑ d ∈ Icc 1 (2*x), PreUX.tau d^k / (d:ℝ)) * (Real.log x)^k) *
         (∑ u ∈ Icc 1 (2*x), (1:ℝ)/u) := by
      rw [sum_mul,sum_mul]
      refine sum_le_sum fun d hd => ?_
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      rw [Complex.norm_real,Real.norm_eq_abs,Nat.cast_mul]
      refine (div_le_div_of_nonneg_right (hg d (mem_Icc.mp hd).1) (by positivity)).trans_eq ?_
      ring
    _ ≤ ((3*Real.log x)^(2^k) * (Real.log x)^k) * (3 * Real.log x) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hd (by positivity)) hu (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,pow_succ,pow_succ,pow_add]; ring

theorem windows (hx : 1 < x) (hL : 200 ≤ Real.log x) (hl : 0.089 ≤ l) (k : ℕ)
    (g : ℕ → ℝ) (hg : ∀ n, 0 < n → |g n| ≤ PreUX.tau n^k * (Real.log x)^k)
    (h : ∀ n ∈ slab R x b, (n:ℝ) ≤ 4*N) :
    HasWindows (ℕ × ℕ) x N 4 ((k+2^k+1:ℕ):ℝ) ((3:ℝ)^(2^k+1))
      (side (conv g (fun u => if u ∈ strongSlab A x j then finePhi x l u else 0)) R x b) := by
  let L (i : ℕ × ℕ) := lo (pieces A x j l R b i)
  let U (i : ℕ × ℕ) := hi (pieces A x j l R b i)
  have hall (i) (hi' : i ∈ live A x j l R b) := live_spec hi'
  have hd (i) (hi' : i ∈ live A x j l R b) : 0 < i.1*i.2 :=
    (mem_Icc.mp (mem_filter.mp (hall i hi')).1).1
  refine ⟨live A x j l R b,fun i => i.1*i.2,fun i => g i.1,L,U,U,hd,?_,?_,
    fun _ _ => le_rfl,fee k (by linarith) g hg,sum_exact hx A j l R b g⟩
  · intro i hi'
    have hc := (mem_filter.mp (portion_ends (connected hx) (hall i hi')).2.1).1
    exact rough_above hx hL (mem_Icc.mp (mem_filter.mp hc).1).1
      (hl.trans (mem_filter.mp hc).2.2.1)
  intro i hi'
  have hp : (0:ℝ) < ↑(i.1*i.2:ℕ) := by exact_mod_cast hd i hi'
  rw [le_div_iff₀ hp,mul_comm]
  simpa only [Nat.cast_mul,U,pieces] using h _ (mem_filter.mp
    (portion_ends (connected hx) (hall i hi')).2.1).2

theorem rough_sw (k r : ℕ) (W B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop,
    ∀ (N : ℝ), (x:ℝ)^((1:ℝ)/8) ≤ N → N ≤ (x:ℝ)^2 →
    ∀ (A j R b : ℕ) (l : ℝ) (g : ℕ → ℝ), 0.089 ≤ l →
    (∀ n, 0 < n → |g n| ≤ PreUX.tau n^k * (Real.log x)^k) →
    supported x N (1/2) 4 W r
      (side (conv g (fun u => if u ∈ strongSlab A x j then finePhi x l u else 0)) R x b) →
    (∀ n ∈ slab R x b, (n:ℝ) ≤ 4*N) →
    shortSW x N B K 1
      (side (conv g (fun u => if u ∈ strongSlab A x j then finePhi x l u else 0)) R x b) := by
  obtain ⟨K,hK,hf⟩ := PreU.all_windows (ℕ × ℕ) (1/2) 4 W
    ((k+2^k+1:ℕ):ℝ) ((3:ℝ)^(2^k+1)) B r (by norm_num) (by norm_num) (by positivity) hB
  refine ⟨K,hK,?_⟩
  filter_upwards [hf,eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 200)]
    with x hr hx hL
  intro N hn hu A j R b l g hl hg hs h
  exact hr N _ hn hu hs (windows hx hL hl k g hg h)

#print axioms harmonic
#print axioms fee
#print axioms windows
#print axioms rough_sw

end PrimeGap37.PreRough
end

