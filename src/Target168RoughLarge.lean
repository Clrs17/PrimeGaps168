import Target168RoughInput

/-! target168_rough_colouring.md §3. The original .4 gap and a prime above
    .6. Remove that prime exactly from the frozen step labels and from both
    physical inclusion-exclusion kernels before making any interval partition. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.RoughLarge
open RoughInner (wt mass gap wt_pos one_large)
open RoughLabel (a zeta lam small removable minimalThree mark admissible colour
  three inversion full support A)
open GateAuditOrdinary (Arm radius)
open GateAuditSel (model kernels)
open GateAuditCenter (label)
variable {k x m p q : ℕ} {D : Finset ℕ}

def remaining (k x : ℕ) (S : Finset ℕ) : ℝ :=
  if S = ∅ then 1 else if 1 ≤ k ∧ (∀ q ∈ S, lam k ≤ wt x q) then
    ∑ D ∈ S.powerset, inversion k x D else 0
def reduced (b : Arm) (x : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ D ∈ S.powerset, (-1:ℝ)^D.card * max (1-mass x D/radius b) 0
def residual (x : ℕ) (S : Finset ℕ) :=
  kernels (reduced .wide x S, reduced .terminal x S)

theorem limits (hk : k < 18) :
    0.4 ≤ a k ∧ a k < 0.6 ∧ zeta k < 0.6 ∧ lam k < 0.6 := by
  obtain ⟨_,_,h1,h2,_,_,_,_,h3,_⟩ := RoughLabel.index_valid hk
  unfold zeta lam
  change 0.4 ≤ a k at h1
  change a k ≤ 0.44858 at h2
  change 1-a k-RoughLabel.I k-0.00002 < 2*(1-2*a k) at h3
  exact ⟨h1,by linarith,by linarith,by linarith⟩

theorem above (hx : 1 < (x:ℝ)) (hd : D ⊆ m.primeFactors)
    (hp : p ∈ D) (hb : 0.6 < wt x p) : 0.6 < mass x D := by
  have hh : mass x {p} ≤ mass x D :=
    sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hp)
      (fun _ h _ => (wt_pos hx (hd h)).le)
  rw [mass,sum_singleton] at hh
  exact hb.trans_le hh

theorem outside (hk : k < 18) (hx : 1 < (x:ℝ)) (hd : D ⊆ m.primeFactors)
    (hp : p ∈ D) (hb : 0.6 < wt x p) : ¬small k x D :=
  not_lt.mpr ((limits hk).2.1.trans (above hx hd hp hb)).le

theorem no_mark (hk : k < 18) (hx : 1 < (x:ℝ)) (hd : D ⊆ m.primeFactors)
    (hp : p ∈ D) (hb : 0.6 < wt x p) : mark k x D = 0 := by
  have hu : ∀ q ∈ D, p ≠ q → ¬small k x (D.erase q) :=
    fun q _ h => outside hk hx ((erase_subset _ _).trans hd) (mem_erase.mpr ⟨h,hp⟩) hb
  have h3 : ¬minimalThree k x D := by
    rintro ⟨h1,h2⟩
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (D.erase p).card by
      rw [card_erase_of_mem hp,h1]; decide)
    obtain ⟨hne,hq'⟩ := mem_erase.mp hq
    exact hu q hq' hne.symm (h2 q hq')
  have hr : ¬removable k x D := by
    rintro ⟨q,hq,hz,hs⟩
    apply hu q hq _ hs
    rintro rfl
    exact (not_lt.mpr hb.le) (hz.trans (limits hk).2.2.1)
  simp [mark,h3,hr]

theorem no_colour (hk : k < 18) (hx : 1 < (x:ℝ))
    (hp : p ∈ m.primeFactors) (hb : 0.6 < wt x p) : three k x m.primeFactors = 0 := by
  refine sum_eq_zero fun U hU => sum_eq_zero fun V hV => ?_
  have hh : ¬admissible k x U V ((m.primeFactors \ U) \ V) := by
    rintro ⟨_,_,_,hu,hv,hz,_⟩
    by_cases hu' : p ∈ U
    · exact outside hk hx (mem_powerset.mp hU) hu' hb hu
    have hp' := mem_sdiff.mpr ⟨hp,hu'⟩
    by_cases hv' : p ∈ V
    · exact outside hk hx ((mem_powerset.mp hV).trans sdiff_subset) hv' hb hv
    exact outside hk hx (sdiff_subset.trans sdiff_subset) (mem_sdiff.mpr ⟨hp',hv'⟩) hb hz
  exact ite_eq_right hh

theorem sub_without (hd : D ⊆ m.primeFactors) (hp : p ∉ D) :
    D ⊆ m.primeFactors.erase p := by
  intro q hq
  exact mem_erase.mpr ⟨by rintro rfl; exact hp hq,hd hq⟩

theorem below (hk : k < 18) (hx : 1 < (x:ℝ))
    (hs : mass x (m.primeFactors.erase p) < 0.4)
    (hd : D ⊆ m.primeFactors.erase p) : small k x D := by
  have hl : mass x D ≤ mass x (m.primeFactors.erase p) :=
    sum_le_sum_of_subset_of_nonneg hd (fun _ h _ => (wt_pos hx (mem_erase.mp h).2).le)
  exact hl.trans_lt (hs.trans_le (limits hk).1)

theorem delete_full (hk : k < 18) (hx : 1 < (x:ℝ))
    (hp : p ∈ m.primeFactors) (hb : 0.6 < wt x p)
    (hs : mass x (m.primeFactors.erase p) < 0.4) :
    full k x m.primeFactors =
      ∑ D ∈ (m.primeFactors.erase p).powerset, inversion k x D := by
  rw [full,no_colour hk hx hp hb,add_zero]
  symm
  have hu := powerset_mono.mpr (erase_subset p m.primeFactors)
  refine Eq.trans ?_ (sum_subset hu ?_)
  · exact sum_congr rfl fun D hD => (ite_eq_left (below hk hx hs (mem_powerset.mp hD))).symm
  intro D hD hn
  have hd := mem_powerset.mp hD
  have hp' : p ∈ D := by
    by_contra he
    exact hn (mem_powerset.mpr (sub_without hd he))
  rw [ite_eq_right (outside hk hx hd hp' hb),no_mark hk hx hd hp' hb]

theorem delete_support (hk : k < 18) (hx : 1 < (x:ℝ)) (hf : Squarefree m)
    (hb : 0.6 < wt x p) (hs : mass x (m.primeFactors.erase p) < 0.4) :
    support k x m ↔ ∀ q ∈ m.primeFactors.erase p, lam k ≤ wt x q := by
  refine ⟨fun h _ hq => h.2.1 _ (mem_erase.mp hq).2,fun hr => ⟨hf,?_,?_⟩⟩
  · intro q hq
    by_cases h : q = p
    · rw [h]
      exact ((limits hk).2.2.2.trans hb).le
    exact hr q (mem_erase.mpr ⟨h,hq⟩)
  intro D hd
  by_cases h : p ∈ D
  · exact Or.inr (lt_of_le_of_lt (by linarith [(limits hk).1]) (above hx hd h hb))
  exact Or.inl (below hk hx hs (sub_without hd h))

theorem empty_iff (hf : Squarefree m) (hp : p ∈ m.primeFactors) :
    m.primeFactors.erase p = ∅ ↔ m.Prime := by
  constructor
  · intro he
    have ht := Nat.prod_primeFactors_of_squarefree hf
    rw [←insert_erase hp,he,insert_empty_eq,prod_singleton] at ht
    exact ht ▸ Nat.prime_of_mem_primeFactors hp
  intro h
  rw [Nat.Prime.primeFactors h] at hp ⊢
  rw [mem_singleton.mp hp,erase_singleton]

theorem delete_A (hk : k < 18) (hx : 1 < (x:ℝ)) (hf : Squarefree m)
    (hp : p ∈ m.primeFactors) (hb : 0.6 < wt x p)
    (hs : mass x (m.primeFactors.erase p) < 0.4) :
    A k x m = remaining k x (m.primeFactors.erase p) := by
  simp only [A,remaining,empty_iff hf hp,hk,true_and,
    delete_support hk hx hf hb hs,delete_full hk hx hp hb hs]

theorem delete_profile (b : Arm) (hx : 1 < (x:ℝ)) (m : ℕ) (hb : 0.6 < wt x p) :
    GateAuditSel.profile b x m = reduced b x (m.primeFactors.erase p) := by
  change reduced b x m.primeFactors = _
  symm
  refine sum_subset (powerset_mono.mpr (erase_subset p m.primeFactors)) ?_
  intro D hD hn
  have hd := mem_powerset.mp hD
  have hp' : p ∈ D := by
    by_contra he
    exact hn (mem_powerset.mpr (sub_without hd he))
  have hl : radius b ≤ mass x D :=
    le_trans (by cases b <;> norm_num [radius]) (above hx hd hp' hb).le
  have he : 1 ≤ mass x D/radius b :=
    (one_le_div (by cases b <;> norm_num [radius])).mpr hl
  rw [max_eq_right (sub_nonpos.mpr he),mul_zero]

theorem actual_labels (hj : k < 18) (hd : q < 18) (hx : 1 < (x:ℝ))
    (hf : Squarefree m) (hg : gap x m) (hu : mass x m.primeFactors < 1.2)
    (hp : p ∈ m.primeFactors) (hb : 0.6 < wt x p) :
    let S := m.primeFactors.erase p
    label (.inner k q) x m = remaining k x S * remaining q x S * (residual x S).1 ∧
    label (.last k) x m = remaining k x S * (residual x S).2 := by
  have hs := (one_large hx hg hu hp hb).1
  simp only [label,model,delete_A hj hx hf hp hb hs,delete_A hd hx hf hp hb hs,
    delete_profile .wide hx m hb,delete_profile .terminal hx m hb,residual,and_self]

#print axioms limits
#print axioms above
#print axioms outside
#print axioms no_mark
#print axioms no_colour
#print axioms sub_without
#print axioms below
#print axioms delete_full
#print axioms delete_support
#print axioms empty_iff
#print axioms delete_A
#print axioms delete_profile
#print axioms actual_labels
end PrimeGap37.RoughLarge
end
