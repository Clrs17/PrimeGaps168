import Target168PreUXLetters

/-! Ordered slots contribute exactly s! on each squarefree integer
with s prime factors. The two axes are counted independently. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt)
variable {x m d R r : ℕ}

theorem rough_divides (hr : allRough x m) (hm : 0 < m) (hd : d ∣ m) :
    allRough x d := by
  intro p hp
  obtain ⟨hp,hd',_⟩ := Nat.mem_primeFactors.mp hp
  exact hr p (Nat.mem_primeFactors.mpr ⟨hp,dvd_trans hd' hd,hm.ne'⟩)

theorem word_exact (R r : ℕ) (hs : Squarefree m) (hu : m ≤ 2*x) (hr : allRough x m) :
    wordSum x R r m (fun _ => 1) =
      if m.primeFactors.card = r then (Nat.factorial r:ℝ) else 0 := by
  induction r generalizing m with
  | zero =>
    simp [wordSum,words,rundown,Nat.primeFactors_eq_empty,hs.ne_zero]
  | succ r ih =>
    have hm := Nat.pos_of_ne_zero hs.ne_zero
    rw [word_step R r _ hm hu hr]
    have hh (p : ℕ) (hp : p ∈ m.primeFactors) :
        wordSum x R r (m/p) (fun _ => 1) =
          if m.primeFactors.card = r + 1 then (Nat.factorial r:ℝ) else 0 := by
      have hd := Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hp).2.1
      have hc := card_pos.mpr (show m.primeFactors.Nonempty from ⟨p,hp⟩)
      rw [ih (sq_div hs hd) ((Nat.div_le_self _ _).trans hu) (rough_divides hr hm hd),
        erase_prime hs hp,card_erase_of_mem hp]
      simp only [show (m.primeFactors.card - 1 = r) ↔ (m.primeFactors.card = r+1) by omega]
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]
    split
    next h => rw [h,Nat.factorial_succ,Nat.cast_mul]
    rw [mul_zero]

def wordMass (x R m : ℕ) : ℝ :=
  ∑ r ∈ range 12, wordSum x R r m (fun _ => 1) / (Nat.factorial r:ℝ)

theorem word_mass (R : ℕ) (hs : Squarefree m) (hu : m ≤ 2*x) (hr : allRough x m)
    (hc : m.primeFactors.card ≤ 11) : wordMass x R m = 1 := by
  have hh : m.primeFactors.card ∈ range 12 := mem_range.mpr (by omega)
  rw [wordMass,sum_eq_single_of_mem _ hh]
  · rw [word_exact _ _ hs hu hr,ite_eq_left rfl,div_self]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  intro r _ hn
  rw [word_exact _ _ hs hu hr,ite_eq_right (Ne.symm hn),zero_div]

theorem sub_card (hm : 0 < m) (hd : d ∣ m) : d.primeFactors.card ≤ m.primeFactors.card := by
  refine card_le_card fun p hp => ?_
  obtain ⟨hp,hd',_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp,dvd_trans hd' hd,hm.ne'⟩

theorem middle_multiplicity {T : GateAuditCenter.Test} {j k : ℕ} (hl : ExtY.Legal T j k)
    (i : Helmert.Box.Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ m ∈ ExtY.interval i x, Squarefree m →
      ∀ R d, d ∈ m.divisors →
      wordMass x R d * wordMass x R (m/d) * middleEntry T x d (m/d) =
        middleEntry T x d (m/d) := by
  filter_upwards [middle_scale hl i,eventually_ge_atTop 32768] with x h hx
  intro m hm hs R d hd
  by_cases he : middleEntry T x d (m/d) = 0
  · rw [he,mul_zero]
  obtain ⟨hc,_,_,_,_⟩ := h m hm d hd he
  have hr : allRough x m := middleK_rough hl (by
    unfold middleEntry middleSlot at he
    simp only [complement_set hd] at he
    intro h0
    simp [h0] at he)
  have h1 := Nat.pos_of_ne_zero hs.ne_zero
  have h2 := (window_bounds hm (by omega)).2
  have hw (n : ℕ) (hn : n ∣ m) : wordMass x R n = 1 :=
    word_mass R (sq_div hs hn) ((Nat.le_of_dvd h1 hn).trans h2)
      (rough_divides hr h1 hn) ((sub_card h1 hn).trans hc)
  have hd' := (Nat.mem_divisors.mp hd).1
  rw [hw _ hd',hw _ (Nat.div_dvd_of_dvd hd'),one_mul,one_mul]

#print axioms rough_divides
#print axioms word_exact
#print axioms word_mass
#print axioms middle_multiplicity
end PrimeGap37.PreUX
