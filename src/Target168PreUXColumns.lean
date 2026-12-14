import Target168PreUXPaid

/-! Restore all four signed columns and isolate the pieces not expanded
by single-quotient stopping. The whole expression remains on the original
window. It is also exact for nonsquarefree integers. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open RoughInner (wt)
open RoughLabel (a lam)
open PreX (column)
variable {x m d k j : ℕ} {T : Test}

def head : Test → ℕ → ℕ → ℝ
  | .single (k+1) => qInv (k+1)
  | T => pHead T

def height : Test → ℝ
  | .single (k+1) => a (k+1)
  | _ => 0.4

def cutoff (T : Test) (x : ℕ) := (x:ℝ)^(1-2*height T)
def target (T : Test) (x : ℕ) := (x:ℝ)^height T
def singleSum (T : Test) (x m : ℕ) := stopped (head T x) (cutoff T x) (target T x) m

def others (T : Test) (x m : ℕ) : ℝ :=
  match T with
  | .single (k+1) =>
    if Squarefree m then
       conv (qMark (k+1) x) (ExtQ.phi (k+1) x) m -
       ExtQ.middleAverage (k+1) x m * qMain (k+1) x m + ExtQ.threeNet (k+1) x m
    else 0
  | _ => ExtP.r3R T x m + ExtP.middleR T x m

def repeated (T : Test) (x m : ℕ) : ℝ := if Squarefree m then 0 else singleSum T x m

theorem p_single (T : Test) (hT : ExtP.SupportedTest T) (hx : 1 < x) :
    singleSum T x m = pMain T x m := by
  rw [p_stop T hx,singleSum,cutoff,target]
  cases T with
  | inner | last =>
    simp only [height,head,show (1:ℝ)-2*0.4=0.2 by norm_num]
  | single k =>
    change k=0 at hT
    subst k
    simp only [height,head,show (1:ℝ)-2*0.4=0.2 by norm_num]

theorem q_single (k : ℕ) (hx : 1 < x) :
    singleSum (.single (k+1)) x m = conv (qInv (k+1) x) (ExtQ.phi (k+1) x) m := by
  have h := q_stop (k+1) hx m
  unfold qMain at h
  exact (add_right_cancel h).symm

theorem restore_p (T : Test) (hT : ExtP.SupportedTest T) (hx : 1 < x) :
    ExtP.u1R T x m + ExtP.u2R T x m + ExtP.r3R T x m + ExtP.middleR T x m =
      singleSum T x m + (ExtP.r3R T x m + ExtP.middleR T x m) - repeated T x m := by
  unfold repeated
  by_cases hs : Squarefree m
  · rw [ite_eq_left hs,p_columns T hx hs,p_single T hT hx]
    ring
  have h : ¬ExtP.admissible x m := fun h => hs h.1
  rw [ite_eq_right hs,ExtP.u1R,ExtP.u2R,ite_eq_right h,ite_eq_right h]
  ring

theorem columns_restore (hl : ExtY.Legal T j k) (hx : 32768 ≤ x)
    (h1 : x ≤ m) (h2 : m ≤ 2*x) :
    (∑ z, column T x z m) = singleSum T x m + others T x m - repeated T x m := by
  have hx' : 1 < x := by omega
  rw [Fin.sum_univ_four]
  cases T with
  | inner b c => exact restore_p (.inner b c) ⟨hl.2.2.1,hl.2.2.2.1⟩ hx'
  | last b => exact restore_p (.last b) hl.2.2.2 hx'
  | single b =>
    cases b with
    | zero => exact restore_p (.single 0) rfl hx'
    | succ b =>
      change ExtQ.inversionNet (b+1) x m + ExtQ.markNet (b+1) x m +
        ExtQ.threeNet (b+1) x m + 0 = _
      unfold repeated
      rw [others]
      by_cases hs : Squarefree m
      · rw [q_columns (Nat.succ_pos b) hl.2.2.2.1 hx h1 (by exact_mod_cast h2) hs,
          ite_eq_left hs,ite_eq_left hs,q_single b hx',qMain]
        ring
      have hp : ¬m.Prime := fun h => hs h.squarefree
      simp [ExtQ.inversionNet,ExtQ.markNet,ExtQ.threeNet,hp,hs]

theorem pHead_rough (T : Test) (h : pHead T x d ≠ 0) :
    ∀ p ∈ d.primeFactors, (0.089:ℝ) < wt x p := by
  intro p hp
  by_contra! he
  apply h
  have h1 : ¬fineOnly x d.primeFactors := fun h => he.not_gt (h p hp).1
  rw [pHead,pOne,ite_eq_right (fun h => h1 h.2.1),zero_add,pTwo]
  split
  · apply sum_eq_zero
    intro q _
    apply ite_eq_right
    intro hq
    by_cases hh : p=q
    · subst q
      linarith [hq.2.1]
    exact he.not_gt (hq.1 p (mem_erase.mpr ⟨hh,hp⟩)).1
  rfl

theorem rough_dvd {F G : ℕ → ℝ} (hm : 0 < m) (h : conv F G m ≠ 0)
    (hf : ∀ d, F d ≠ 0 → ∀ p ∈ d.primeFactors, (0.089:ℝ) < wt x p)
    (hg : ∀ d, G d ≠ 0 → ∀ p ∈ d.primeFactors, (0.089:ℝ) < wt x p) :
    ∀ p ∈ m.primeFactors, (0.089:ℝ) < wt x p := by
  unfold conv at h
  obtain ⟨d,hd,he⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp he
  intro p hp
  obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp hp
  have hd' := Nat.mem_divisors.mp hd
  have hm' := Nat.mul_div_cancel' hd'.1
  rw [←hm'] at hp'
  rcases hp.dvd_mul.mp hp' with hh|hh
  · exact hf d h1 p (Nat.mem_primeFactors.mpr ⟨hp,hh,(Nat.pos_of_mem_divisors hd).ne'⟩)
  exact hg _ h2 p (Nat.mem_primeFactors.mpr ⟨hp,hh,
    (Nat.div_pos (Nat.le_of_dvd hm hd'.1) (Nat.pos_of_mem_divisors hd)).ne'⟩)

theorem p_sum_rough (T : Test) (hm : 0 < m) (h : pMain T x m ≠ 0) :
    ∀ p ∈ m.primeFactors, (0.089:ℝ) < wt x p := by
  rw [pMain,←conv_add] at h
  apply rough_dvd hm h (fun _ hn => pHead_rough T hn)
  intro e he p hp
  unfold pPhi at he
  split at he
  next hh => exact lt_of_lt_of_le (by norm_num : (0.089:ℝ) < 0.2) (hh p hp)
  exact (he rfl).elim

theorem single_rough (hl : ExtY.Legal T j k) (hx : 1 < x) (hm : 0 < m)
    (h : singleSum T x m ≠ 0) :
    ∀ p ∈ m.primeFactors, (0.089:ℝ) < wt x p := by
  cases T with
  | inner b c =>
    rw [p_single (.inner b c) ⟨hl.2.2.1,hl.2.2.2.1⟩ hx] at h
    exact p_sum_rough _ hm h
  | last b =>
    rw [p_single (.last b) hl.2.2.2 hx] at h
    exact p_sum_rough _ hm h
  | single b =>
    cases b with
    | zero =>
      rw [p_single (.single 0) rfl hx] at h
      exact p_sum_rough _ hm h
    | succ b =>
      have hh := RoughLabel.lambda_large (k:=b+1) hl.2.2.2.1
      rw [q_single b hx] at h
      apply rough_dvd hm h
      · intro e he p hp
        unfold qInv at he
        split at he
        next h' => exact hh.trans_le (h'.2.1 p hp)
        exact (he rfl).elim
      intro e he p hp
      unfold ExtQ.phi at he
      split at he
      next h' => exact hh.trans_le (h' p hp)
      exact (he rfl).elim

theorem repeated_support (hl : ExtY.Legal T j k) (hx : 1 < x) (hm : 0 < m)
    (h : repeated T x m ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ p*p ∣ m ∧ (x:ℝ)^(0.089:ℝ) < p := by
  unfold repeated at h
  split at h
  · exact (h rfl).elim
  next hs =>
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hd⟩ := hs
    have hp' : p ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,dvd_of_mul_right_dvd hd,hm.ne'⟩
    have hwt := single_rough hl hx hm h p hp'
    exact ⟨p,hp,hd,(Real.lt_logb_iff_rpow_lt (by exact_mod_cast hx)
      (by exact_mod_cast hp.pos)).mp hwt⟩

#print axioms columns_restore
#print axioms repeated_support
end PrimeGap37.PreUX
