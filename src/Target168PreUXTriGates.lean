import Target168PreUXTriLabel
import Target168PreUXTriBasic

/-! Compare the three actual colour inequalities without assuming
that the tested integer had already passed any of them. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open RoughLabel (a lam)
open GateAuditCenter (Test)
open ExtP (Three labelProd Original)
variable {x R m n j k : ℕ} {T : Test} {z w : TripleTag}

theorem tri_dvd (h : z ∈ triDomain x m) (b : Fin 3) :
    labelProd z.1 * z.2 b ∣ m := by
  rw [←(tri_domain h).2.1]
  exact mul_dvd_mul_left _ (dvd_prod_of_mem _ (mem_univ _))

theorem tri_unit (h : z ∈ triDomain x m) (b : Fin 3) : 1 < z.2 b :=
  (mem_Icc.mp ((tri_domain h).2.2 b)).1

theorem tri_pos (h : z ∈ triDomain x m) (b : Fin 3) : 0 < z.2 b :=
  zero_lt_one.trans (tri_unit h b)

theorem tri_match {p q p' q' : ℕ} {t : ℝ} (hx : 1 < x) (hR : 44 ≤ R)
    (hg : ¬onGate x R m) (hd : p*q ∣ m)
    (hp : bin R p = bin R p') (hq : bin R q = bin R q')
    (ha : 0 < p*q) (hb : 0 < p'*q') (ht : t ∈ faces) :
    wt x (p*q) < t ↔ wt x (p'*q') < t := by
  have hh {u v y z : ℕ} (hu : bin R u = bin R y) (hv : bin R v = bin R z) :
      ((u*v:ℕ):ℝ) ≤ (1+44/(R:ℝ))*((y*z:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    have h1 := (bin_rel (by omega) hu).2
    have h2 := (bin_rel (by omega) hv).2
    refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
    rw [mul_mul_mul_comm,←sq]
    exact mul_le_mul_of_nonneg_right (power_budget hR (by decide : 2 ≤ 11)) (by positivity)
  have hf : ¬ |((p*q:ℕ):ℝ)-(x:ℝ)^t| ≤ 44/(R:ℝ)*(x:ℝ)^t :=
    fun h => hg ⟨t,ht,_,hd,h⟩
  have h1 : (1:ℝ) < x := by exact_mod_cast hx
  exact (Real.logb_lt_iff_lt_rpow h1 (by positivity : (0:ℝ) < ((p*q:ℕ):ℝ))).trans
    ((gate_two_sides (by positivity) (by positivity) (hh hp hq) (hh hp.symm hq.symm) hf).1.trans
      (Real.logb_lt_iff_lt_rpow h1 (by positivity : (0:ℝ) < ((p'*q':ℕ):ℝ))).symm)

theorem tri_wt_gate {t : ℝ} (hx : 1 < x) (hR : 44 ≤ R)
    (hg : ¬onGate x R m) (hz : z ∈ triDomain x m) (hw : w ∈ triDomain x n)
    (he : triKey R z = triKey R w) (b : Fin 3) (ht : t ∈ faces) :
    wt x (z.2 b) < t ↔ wt x (w.2 b) < t := by
  have he' : bin R (z.2 b) = bin R (w.2 b) := congrFun (congrArg Prod.snd he) b
  have hd : 1 * z.2 b ∣ m := by
    rw [one_mul]
    exact dvd_trans (dvd_mul_left _ _) (tri_dvd hz b)
  simpa only [one_mul] using tri_match hx hR hg hd (p':=1) rfl he'
    (Nat.mul_pos Nat.one_pos (tri_pos hz b)) (Nat.mul_pos Nat.one_pos (tri_pos hw b)) ht

theorem mass_pair (h : z ∈ triDomain x m) (b : Fin 3) :
    wt x (z.2 b) + mass x z.1 = wt x (labelProd z.1 * z.2 b) := by
  obtain ⟨h1,_,_⟩ := tri_domain h
  have hp : ∀ p ∈ z.1, 0 < p := fun _ g => (Nat.prime_of_mem_primeFactors (h1.1 g)).pos
  have hu := tri_pos h b
  have hb := ExtP.labelProd_pos h1.1
  rw [mass_physical hp,Real.logb,wt,wt,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),add_div,add_comm]
  rfl

theorem tri_pair_gate (hx : 1 < x) (hR : 44 ≤ R)
    (hg : ¬onGate x R m) (hz : z ∈ triDomain x m) (hw : w ∈ triDomain x n)
    (he : triKey R z = triKey R w) (b : Fin 3) :
    wt x (z.2 b) + mass x z.1 < 0.4 ↔ wt x (w.2 b) + mass x w.1 < 0.4 := by
  have h1 : bin R (labelProd z.1) = bin R (labelProd w.1) :=
    congrArg (fun s : TriKey => s.1.2) he
  have h2 : bin R (z.2 b) = bin R (w.2 b) := congrFun (congrArg Prod.snd he) b
  rw [mass_pair hz b,mass_pair hw b]
  exact tri_match hx hR hg (tri_dvd hz b) h1 h2
    (Nat.mul_pos (ExtP.labelProd_pos (tri_domain hz).1.1) (tri_pos hz b))
    (Nat.mul_pos (ExtP.labelProd_pos (tri_domain hw).1.1) (tri_pos hw b)) (by simp [faces])

theorem q_same (hk : k < 18) (hx : 1 < x) (hR : 44 ≤ R)
    (hg : ¬onGate x R m) (hz : z ∈ triDomain x m) (hw : w ∈ triDomain x n)
    (he : triKey R z = triKey R w) : qTriValue k x z = qTriValue k x w := by
  have h1 : z.1.card = w.1.card := congrArg (fun s : TriKey => s.1.1.1) he
  have hh : z.1 = ∅ ↔ w.1 = ∅ := by rw [←card_eq_zero,←card_eq_zero,h1]
  have ha (b : Fin 3) := tri_wt_gate hx hR hg hz hw he b (face_row hk).1
  have hu (b : Fin 3) := tri_wt_gate hx hR hg hz hw he b (face_row hk).2.2.1
  simp only [qTriValue,qColour,hh,tri_unit hz,tri_unit hw,true_and,min_lt_iff,ha,hu]

theorem p_original (hh : height T = 0.4) (hz : z ∈ triDomain x m)
    (hp : triPhi T x z.2 ≠ 0) (hs : ∀ b, wt x (z.2 b)+mass x z.1 < 0.4) :
    Original x m z.1 z.2 := by
  obtain ⟨h1,h2,_⟩ := tri_domain hz
  refine ⟨h1,h2,fun b => ⟨tri_unit hz b,?_,hs b⟩⟩
  simpa only [ExtP.Phi,hh,show (1:ℝ)-2*0.4 = 0.2 by norm_num] using triple_phi_test (z:=z) hp b

#print axioms tri_match
#print axioms tri_pair_gate
#print axioms q_same
#print axioms p_original
end PrimeGap37.PreUX

end

/-! On the original P support the three rough integers are still
prime. Transport their unordered image while retaining the three
distinct subtraction terms and their original denominator. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open GateAuditCenter (Test)
open ExtP (Three labelProd Original)
variable {x R m n j k : ℕ} {T : Test} {z w : TripleTag}

def colours (X : Three) := [X 0,X 1,X 2]

theorem colour_run (R : ℕ) (hx : 1 < x) (hm : Squarefree m) (hu : m ≤ 2*x)
    (hz : z ∈ triDomain x m) (ho : Original x m z.1 z.2) :
    normRun x R ((colours z.2).map (bin R)) (m/labelProd z.1) ≠ 0 := by
  have h1 (b : Fin 3) : z.2 b ∈ letters x R (bin R (z.2 b)) := by
    have hp := ho.prime hx hm b
    have hh := (ho.2.2 b).2.1 _ (by rw [hp.primeFactors]; exact mem_singleton_self _)
    have hcap := (mem_Icc.mp ((tri_domain hz).2.2 b)).2.trans hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hcap⟩,rfl⟩,
      lt_of_lt_of_le (by norm_num : (0.089:ℝ) < 0.2) hh⟩,hp⟩
  have he : m/labelProd z.1 = (colours z.2).prod := by
    rw [←ho.2.1,Nat.mul_div_cancel_left _ (ExtP.labelProd_pos ho.1.1)]
    simp [Fin.prod_univ_three,colours,mul_assoc]
  rw [he]
  apply words_nonzero
  intro p hp
  simp only [colours,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;> exact h1 _

theorem tri_product_slot (hm : Squarefree m) (hz : z ∈ triDomain x m) :
    labelProd z.1 ∈ m.divisors :=
  Nat.mem_divisors.mpr ⟨ExtQ.factorProduct_dvd hm (tri_domain hz).1.1,hm.ne_zero⟩

theorem tri_embedding (hx : 1 < x) (hm : Squarefree m) (hn : Squarefree n)
    (hu : m ≤ 2*x) (hv : n ≤ 2*x) (hz : z ∈ triDomain x m) (hw : w ∈ triDomain x n)
    (ho : Original x m z.1 z.2) (ht : Original x n w.1 w.2)
    (he : triKey R z = triKey R w) :
    ∃ e : ℕ ↪ ℕ, z.1.map e = w.1 ∧
      m.primeFactors.map e = n.primeFactors ∧ ∀ p ∈ m.primeFactors, bin R (e p) = bin R p := by
  have h1 : fineWord R z.1 = fineWord R w.1 := congrArg (fun t : TriKey => t.1.1.2) he
  have h2 (b : Fin 3) : bin R (z.2 b) = bin R (w.2 b) := congrFun (congrArg Prod.snd he) b
  have h3 : (colours z.2).map (bin R) = (colours w.2).map (bin R) := by simp [colours,h2]
  have hf := fine_run R hu hz
  have hg := colour_run R hx hm hu hz ho
  rw [h1] at hf
  rw [h3] at hg
  obtain ⟨e,hD,_,hM,hb⟩ := joint_words hm hn (tri_product_slot hm hz) (tri_product_slot hn hw)
    hf (fine_run R hv hw) hg (colour_run R hx hn hv hw ht)
  rw [ExtP.labelProd_factors ho.1.1,ExtP.labelProd_factors ht.1.1] at hD
  exact ⟨e,hD,hM,hb⟩

def triPCap (T : Test) := jointCap fullCap T + 2*|(2:ℝ)| *jointCap remCap T +
  11*jointCap remCap T

theorem p_slot_near (hl : ExtY.Legal T j k) (hx : 1 < x) (hR : 44 ≤ R)
    (hg : ¬onGate x R m) (hm : Squarefree m) (hn : Squarefree n)
    (hu : m ≤ 2*x) (hv : n ≤ 2*x) (hc : m.primeFactors.card ≤ 11) (hL : 1 ≤ Real.log x)
    (hz : z ∈ triDomain x m) (hw : w ∈ triDomain x n)
    (ho : Original x m z.1 z.2) (ht : Original x n w.1 w.2)
    (he : triKey R z = triKey R w) :
    Near (2/(R:ℝ)) (triPCap T) (pSlot T x z.1 z.2) (pSlot T x w.1 w.2) := by
  obtain ⟨e,hD,hM,hb⟩ := tri_embedding hx hm hn hu hv hz hw ho ht he
  have hf : SameFaces x (2/(R:ℝ)) e m.primeFactors := by
    apply gate_match hx hL hR hg hc (ExtQ.factorProduct_dvd hm Subset.rfl)
    intro p hp
    exact ⟨prime_range hu hp,prime_range hv (hM ▸ mem_map.mpr ⟨p,hp,rfl⟩),hb p hp⟩
  have hz' : univ.image z.2 = m.primeFactors \ z.1 := by
    rw [(ho.factors hx hm).2,(ho.factors hx hm).1]
    rfl
  have hw' : univ.image w.2 = n.primeFactors \ w.1 := by
    rw [(ht.factors hx hn).2,(ht.factors hx hn).1]
    rfl
  have hslot := hf.slot hl
  have hweight := (hf.restrict ho.1.1).weight hl
  rw [hM] at hslot
  rw [hD] at hweight
  have hzsum : (∑ b, ExtP.weight T x (insert (z.2 b) z.1)) =
      ∑ p ∈ m.primeFactors \ z.1, ExtP.weight T x (insert p z.1) := by
    rw [←hz',sum_image (ho.injective hm).injOn]
  have hwsum : (∑ b, ExtP.weight T x (insert (w.2 b) w.1)) =
      ∑ p ∈ n.primeFactors \ w.1, ExtP.weight T x (insert p w.1) := by
    rw [←hw',sum_image (ht.injective hn).injOn]
  rw [pSlot,pSlot,hzsum,hwsum,hz',hw',union_sdiff_of_subset ho.1.1,
    union_sdiff_of_subset ht.1.1]
  refine (hslot.add ((Near.const 2 hf.pos).mul hweight)).sub ?_
  have hdiff : n.primeFactors \ w.1 = (m.primeFactors \ z.1).map e := by
    rw [Finset.map_sdiff,hM,hD]
  rw [hdiff,sum_map]
  refine Near.total hf.pos (joint_pos remCap_pos T) ?_ ?_
  · intro p hp
    have hh := (hf.restrict (insert_subset (mem_sdiff.mp hp).1 ho.1.1)).weight hl
    rwa [Finset.map_insert,hD] at hh
  exact_mod_cast (card_le_card sdiff_subset).trans hc

#print axioms colour_run
#print axioms tri_embedding
#print axioms p_slot_near
end PrimeGap37.PreUX

end
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open GateAuditCenter (Test)
open ExtP (Three labelProd Original)
variable {x R m n j k : ℕ} {T : Test} {z w : TripleTag}

def triQCap (k : ℕ) := |(if k ≤ 5 then 2 else RoughLabel.coeff k 4)/6|
def triCap (T : Test) := 1 + 2*triPCap T*|((Nat.factorial 3:ℝ))⁻¹| +
  match T with
  | .single k => triQCap k
  | _ => 0

theorem triPCap_pos (T : Test) : 0 ≤ triPCap T := by
  have hr := joint_pos remCap_pos T
  have hf := joint_pos fullCap_pos T
  unfold triPCap
  positivity

theorem triCap_p (T : Test) : 2*triPCap T*|((Nat.factorial 3:ℝ))⁻¹| ≤ triCap T := by
  unfold triCap
  refine le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right ?_)
  cases T <;> first | exact le_rfl | exact abs_nonneg _

theorem triCap_pos (T : Test) : 0 < triCap T := by
  have h := triPCap_pos T
  unfold triCap
  refine add_pos_of_pos_of_nonneg (by positivity) ?_
  cases T <;> first | exact le_rfl | exact abs_nonneg _

theorem q_tri_cap (k x : ℕ) (z : TripleTag) : |qTriValue k x z| ≤ triCap (.single k) := by
  refine le_trans (b:=triQCap k) ?_ (le_add_of_nonneg_left ?_)
  · rw [qTriValue,qColour]
    unfold triQCap
    split_ifs <;> first | exact le_rfl | rw [abs_zero]; exact abs_nonneg _
  have ht := triPCap_pos (.single k)
  positivity

theorem tri_near (hl : ExtY.Legal T j k) (hx : 1 < x) (hR : 44 ≤ R)
    (hg : ¬onGate x R m) (hm : Squarefree m) (hn : Squarefree n)
    (hu : m ≤ 2*x) (hv : n ≤ 2*x) (hc : m.primeFactors.card ≤ 11) (hL : 1 ≤ Real.log x)
    (hz : z ∈ triDomain x m) (hw : w ∈ triDomain x n)
    (h1 : triPhi T x z.2 ≠ 0) (h2 : triPhi T x w.2 ≠ 0)
    (he : triKey R z = triKey R w) :
    Near (2/(R:ℝ)) (triCap T) (triValue T x z) (triValue T x w) := by
  have hδ : 0 ≤ 2/(R:ℝ) := by positivity
  have hP (hh : height T = 0.4) :
      Near (2/(R:ℝ)) (triCap T) (pTriValue T x z) (pTriValue T x w) := by
    have htest := forall_congr' (tri_pair_gate hx hR hg hz hw he)
    refine Near.branch hδ (triCap_pos _).le htest fun h => ?_
    exact ((p_slot_near hl hx hR hg hm hn hu hv hc hL hz hw
      (p_original hh hz h1 h) (p_original hh hw h2 (htest.mp h)) he).div_const _
        hδ).weaken hδ (triCap_p _)
  cases T with
  | inner | last => exact hP rfl
  | single b =>
    cases b with
    | zero => exact hP rfl
    | succ b =>
      have hq := q_same (k:=b+1) hl.2.2.2.1 hx hR hg hz hw he
      simp only [triValue,hq]
      exact (Near.const _ hδ).weaken hδ (q_tri_cap _ _ _)

theorem tri_cap (hl : ExtY.Legal T j k) (hx : 1 < x) (hm : Squarefree m)
    (hu : m ≤ 2*x) (hc : m.primeFactors.card ≤ 11)
    (hz : z ∈ triDomain x m) (h1 : triPhi T x z.2 ≠ 0) :
    |triValue T x z| ≤ triCap T := by
  have hs : SameFaces x 0 (Function.Embedding.refl ℕ) m.primeFactors := by
    refine ⟨le_rfl,hc,?_,?_,?_⟩
    · intro p hp
      exact (Near.const _ le_rfl).weaken le_rfl (wt_range hx (prime_range hu hp))
    · intro D hD y hy; simp
    intro D hD y hy; simp
  have hp (hh : height T = 0.4) : |pTriValue T x z| ≤ triCap T := by
    rw [pTriValue]
    split
    next h =>
      have ho := p_original hh hz h1 h
      have hZ : z.1 ∪ univ.image z.2 = m.primeFactors := by
        rw [(ho.factors hx hm).1,(ho.factors hx hm).2,ExtP.fine_union_coarse]
      have hs1 := (hs.slot hl).left
      have hs2 := ((hs.restrict ho.1.1).weight hl).left
      have hs3 : |∑ b, ExtP.weight T x (insert (z.2 b) z.1)| ≤ 11*jointCap remCap T := by
        refine (bound_by_card _ _ (M:=jointCap remCap T) ?_).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (joint_pos remCap_pos T))
        intro b _
        have hb : z.2 b ∈ m.primeFactors := hZ ▸ mem_union.mpr
          (Or.inr (mem_image_of_mem _ (mem_univ b)))
        exact ((hs.restrict (insert_subset hb ho.1.1)).weight hl).left
      have hz' : |pSlot T x z.1 z.2| ≤ triPCap T := by
        unfold pSlot triPCap
        rw [hZ]
        refine (abs_sub _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add hs1 ?_)) hs3)
        rw [abs_mul]
        have hR := joint_pos remCap_pos T
        exact (mul_le_mul_of_nonneg_left hs2 (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (by norm_num) hR)
      rw [div_eq_mul_inv,abs_mul]
      refine le_trans ?_ (triCap_p T)
      exact mul_le_mul_of_nonneg_right (hz'.trans (le_mul_of_one_le_left
        (triPCap_pos _) (by norm_num))) (abs_nonneg _)
    rw [abs_zero]
    exact (triCap_pos T).le
  cases T with
  | inner | last => exact hp rfl
  | single b => cases b with
    | zero => exact hp rfl
    | succ b => exact q_tri_cap _ _ _

#print axioms triCap_pos
#print axioms q_tri_cap
#print axioms tri_near
#print axioms tri_cap
end PrimeGap37.PreUX

end

/-! The first, coarse partition is taken before expanding Φ.
The representative is an actual squarefree tuple from the shifted
window. All copies with the same S-labels and three original bins
use its scalar; an empty class has scalar zero. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open ExtP (Three labelProd)
open Helmert.Box (Owner)
open RoughInner (wt mass)
variable {x R m n j k : ℕ} {T : Test} {z w : TripleTag} {i : Owner} {s : TriKey}

def originalAt (T : Test) (i : Owner) (x m : ℕ) (z : TripleTag) :=
  m ∈ ExtY.interval i x ∧ Squarefree m ∧ z ∈ triDomain x m ∧ triPhi T x z.2 ≠ 0

def occupied (T : Test) (i : Owner) (x R : ℕ) (s : TriKey) :=
  ∃ z m, originalAt T i x m z ∧ triKey R z = s ∧ triValue T x z ≠ 0 ∧ ¬onGate x R m

def activeTriples (T : Test) (i : Owner) (x R : ℕ) := (triKeys x R).filter (occupied T i x R)

def triCoeff (T : Test) (i : Owner) (x R : ℕ) (s : TriKey) :=
  if h : occupied T i x R s then triValue T x h.choose else 0

def coarseTriple (T : Test) (i : Owner) (x R m : ℕ) :=
  ∑ z ∈ triDomain x m, triPhi T x z.2 * triCoeff T i x R (triKey R z)

theorem occupied_witness (h : occupied T i x R s) :
    ∃ z m, originalAt T i x m z ∧ triKey R z = s ∧ triValue T x z ≠ 0 ∧ ¬onGate x R m ∧
      triCoeff T i x R s = triValue T x z := by
  obtain ⟨m,h0,h1,h2,hg⟩ := h.choose_spec
  exact ⟨h.choose,m,h0,h1,h2,hg,by rw [triCoeff,dite_eq_left h]⟩

theorem original_card (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ m z, originalAt T i x m z → m.primeFactors.card ≤ 11 := by
  filter_upwards [GateAuditSel.card_eventually,eventually_ge_atTop 168] with x hc hx
  rintro m z ⟨hm,hs,hz,hp⟩
  exact hc m ⟨Nat.pos_of_ne_zero hs.ne_zero,(window_bounds hm hx).2.trans (by omega),
    (ExtP.strict_rough_iff (by omega)).mpr
      (tri_rough (by linarith [(height_range hl).2]) hz hp)⟩

theorem occupied_keys (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ R : ℕ, ∀ s, occupied T i x R s → s ∈ activeTriples T i x R := by
  filter_upwards [original_card hl i,eventually_ge_atTop 168] with x hc hx
  intro R s hs
  obtain ⟨z,m,h0,rfl,_⟩ := occupied_witness hs
  exact mem_filter.mpr ⟨tri_key _ (hc _ _ h0) (Nat.pos_of_ne_zero h0.2.1.ne_zero)
    (window_bounds h0.1 hx).2 h0.2.2.1,hs⟩

theorem tri_count (T : Test) (i : Owner) (x R : ℕ) :
    (activeTriples T i x R).card ≤ 12*(cap R x)^15 :=
  (card_le_card (filter_subset _ _)).trans (tri_keys_count x R)

theorem domain_count (x : ℕ) (hm : 0 < m) : ((triDomain x m).card:ℝ) ≤ tau m^4 := by
  let f (z : TripleTag) := (labelProd z.1,z.2)
  have h : (triDomain x m).card ≤
      (m.divisors ×ˢ Fintype.piFinset (fun _ : Fin 3 => m.divisors)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro z hz
      have hd : labelProd z.1 ∣ m := (tri_domain hz).2.1 ▸ dvd_mul_right _ _
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩,?_⟩
      exact Fintype.mem_piFinset.mpr fun b => Nat.mem_divisors.mpr
        ⟨dvd_of_mul_left_dvd (tri_dvd hz b),hm.ne'⟩
    intro z hz w hw he
    refine Prod.ext ?_ (congrArg (fun t : ℕ × Three => t.2) he)
    have hh : labelProd z.1 = labelProd w.1 := congrArg Prod.fst he
    exact (ExtP.labelProd_factors (tri_domain hz).1.1).symm.trans
      ((congrArg Nat.primeFactors hh).trans (ExtP.labelProd_factors (tri_domain hw).1.1))
  rw [card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] at h
  unfold tau
  exact_mod_cast (h.trans_eq (by ring : m.divisors.card * m.divisors.card^3 = m.divisors.card^4))

theorem triCoeff_bound (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ R s, |triCoeff T i x R s| ≤ triCap T := by
  filter_upwards [original_card hl i,eventually_ge_atTop 168] with x hc hx
  intro R s
  rw [triCoeff]
  split
  next h =>
    obtain ⟨m,h0,_⟩ := h.choose_spec
    exact tri_cap hl (by omega) h0.2.1 (window_bounds h0.1 hx).2 (hc _ _ h0)
      h0.2.2.1 h0.2.2.2
  rw [abs_zero]
  exact (triCap_pos T).le

theorem coarse_point (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ R : ℕ, 44 ≤ R → ∀ m ∈ ExtY.interval i x, Squarefree m →
      |triSource T x m - coarseTriple T i x R m|
        ≤ tau m^4*(triCap T*(if onGate x R m then 2 else 2/(R:ℝ))) := by
  filter_upwards [original_card hl i,triCoeff_bound hl i,eventually_ge_atTop 168,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with x hc hb hx hL
  intro R hR m hm hs
  have h0 := Nat.pos_of_ne_zero hs.ne_zero
  have hu := (window_bounds hm hx).2
  have hC : 0 ≤ triCap T*(if onGate x R m then 2 else 2/(R:ℝ)) :=
    mul_nonneg (triCap_pos _).le (by split <;> positivity)
  rw [triSource,coarseTriple,←sum_sub_distrib]
  refine (bound_by_card _ _ ?_).trans (mul_le_mul_of_nonneg_right (domain_count x h0) hC)
  intro z hz
  rcases triPhi_indicator T x z.2 with hp|hp
  · rw [hp,zero_mul,zero_mul,sub_zero,abs_zero]; exact hC
  rw [hp,one_mul,one_mul]
  have hp' : triPhi T x z.2 ≠ 0 := hp ▸ one_ne_zero
  have hcc := hc m z ⟨hm,hs,hz,hp'⟩
  by_cases hg : onGate x R m
  · rw [ite_eq_left hg,mul_two]
    exact (abs_sub _ _).trans (add_le_add
      (tri_cap hl (by omega) hs hu hcc hz hp') (hb R _))
  rw [ite_eq_right hg]
  by_cases ho : occupied T i x R (triKey R z)
  · obtain ⟨w,n,⟨hn,ht,hw,hp''⟩,he,_,_,hval⟩ := occupied_witness ho
    rw [hval]
    exact (tri_near hl (by omega) hR hg hs ht hu (window_bounds hn hx).2 hcc hL
      hz hw hp' hp'' he.symm).diff
  have hzero : triValue T x z = 0 := Classical.byContradiction fun hh =>
    ho ⟨z,m,⟨hm,hs,hz,hp'⟩,rfl,hh,hg⟩
  rw [hzero,triCoeff,dite_eq_right ho,sub_zero,abs_zero]
  exact mul_nonneg (triCap_pos _).le (by positivity)

#print axioms occupied_keys
#print axioms tri_count
#print axioms domain_count
#print axioms triCoeff_bound
#print axioms coarse_point
end PrimeGap37.PreUX
