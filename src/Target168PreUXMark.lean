import Target168PreUXHead

/-! Section 3 of target168_rough_inverse.md.
The distinct marked prime p stays out of the first-crossing anchor.
Use ExtQ's eligible averaging for both low and high rows. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open RoughLabel (a lam zeta)
variable {x m k d p : ℕ}

def markJ (k x p d : ℕ) : ℝ :=
  if p ∈ ExtQ.eligible k x (d*p).primeFactors then
    ((ExtQ.eligible k x (d*p).primeFactors).card:ℝ)⁻¹ * qMark k x (d*p) else 0

def marks (k x : ℕ) : Finset ℕ :=
  (Icc 1 (2*x)).filter fun p => p.Prime ∧ lam k ≤ wt x p ∧ wt x p < zeta k

theorem mark_available (hk : 1 ≤ k) (h : qMark k x d ≠ 0) :
    (ExtQ.eligible k x d.primeFactors).Nonempty := by
  apply ExtQ.removable_iff_eligible.mp
  unfold qMark at h
  split at h
  next =>
    by_cases h5 : k ≤ 5
    · exact ExtQ.low_mark_removable hk h5 h
    rw [ExtQ.high_mark_exact (by omega : 6 ≤ k)] at h
    split at h
    next he => exact he.2.2
    exact (h rfl).elim
  exact (h rfl).elim

theorem mark_j_range (hx : 1 < x) (h : markJ k x p d ≠ 0) :
    p.Prime ∧ lam k ≤ wt x p ∧ wt x p < zeta k ∧
    Squarefree d ∧ mass x d.primeFactors < a k ∧ (d:ℝ) < (x:ℝ)^a k := by
  unfold markJ at h
  split at h
  next hp =>
    obtain ⟨hp,hz,ha⟩ := mem_filter.mp hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hm := (mul_ne_zero_iff.mp h).2
    unfold qMark at hm
    split at hm
    next hh =>
      have hs := sq_div hh.1 (dvd_mul_right d p)
      have he : d.primeFactors = (d*p).primeFactors.erase p := by
        have hc := ExtQ.cofactor_primeFactors hh.1 (singleton_subset_iff.mpr hp)
        rw [ExtQ.cofactor,ExtQ.factorProduct_singleton,Nat.mul_div_cancel _ hp'.pos,
          sdiff_singleton_eq_erase] at hc
        exact hc
      have hl : mass x d.primeFactors < a k := he.symm ▸ ha
      exact ⟨hp',hh.2.1 _ hp,hz,hs,hl,mass_lt hx hs hl⟩
    exact (hm rfl).elim
  exact (h rfl).elim

theorem mark_pieces (hk : 1 ≤ k) (hd : d ≤ 2*x) :
    qMark k x d = ∑ p ∈ marks k x, if p ∣ d then markJ k x p (d/p) else 0 := by
  by_cases h : qMark k x d = 0
  · rw [h]
    symm
    apply sum_eq_zero
    intro p _
    split
    next hp => simp [markJ,Nat.div_mul_cancel hp,h]
    rfl
  have hr : ExtQ.rough k x d := by
    unfold qMark at h
    split at h
    next hh => exact hh.2.1
    exact (h rfl).elim
  have he := mark_available hk h
  have hs : ExtQ.eligible k x d.primeFactors ⊆ marks k x := by
    intro p hp
    obtain ⟨hp,hz,_⟩ := mem_filter.mp hp
    obtain ⟨hp',hd',hn⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.pos,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd').trans hd⟩,hp',hr _ hp,hz⟩
  rw [←sum_subset hs (fun p _ hh => by
    split
    next hp => simp [markJ,Nat.div_mul_cancel hp,hh]
    rfl)]
  calc
    _ = ExtQ.eligibleAverage k x d.primeFactors * qMark k x d := by
      rw [ExtQ.eligibleAverage_eq,ite_eq_left he,one_mul]
    _ = _ := by
      rw [ExtQ.eligibleAverage,sum_mul]
      refine sum_congr rfl fun p hp => ?_
      have hpd := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1
      rw [ite_eq_left hpd,markJ,Nat.div_mul_cancel hpd,ite_eq_left hp]

theorem lifted_conv (A G : ℕ → ℝ) (hp : 0 < p) (hm : 0 < m) :
    (∑ y ∈ m.divisors, if p ∣ y then A (y/p)*G (m/y) else 0) =
      if p ∣ m then conv A G (m/p) else 0 := by
  rw [←lift_index hp (fun d w => A d * G w)]
  by_cases hd : p ∣ m
  · rw [ite_eq_left hd,←sum_filter,conv]
    have he : (m.divisors.filter fun d => p ∣ m/d) = (m/p).divisors := by
      ext d
      rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h,_⟩,hp'⟩
        exact ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr ((mul_comm d p) ▸
          (Nat.dvd_div_iff_mul_dvd h).mp hp'),
          (Nat.div_pos (Nat.le_of_dvd hm hd) hp).ne'⟩
      rintro ⟨h,_⟩
      have h' := dvd_trans h (Nat.div_dvd_of_dvd hd)
      exact ⟨⟨h',hm.ne'⟩,(Nat.dvd_div_iff_mul_dvd h').mpr ((mul_comm p d) ▸
        (Nat.dvd_div_iff_mul_dvd hd).mp h)⟩
    rw [he]
    exact sum_congr rfl fun d _ => by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm d p]
  rw [ite_eq_right hd]
  exact sum_eq_zero fun d h => ite_eq_right (fun hh => hd
    (dvd_trans hh (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp h).1)))

theorem mark_stop (hk : 1 ≤ k) (hx : 1 < x) (hm : 0 < m) (hu : m ≤ 2*x) :
    conv (qMark k x) (ExtQ.phi k x) m =
    ∑ p ∈ marks k x, if p ∣ m then
      stopped (markJ k x p) ((x:ℝ)^lam k) ((x:ℝ)^a k) (m/p) else 0 := by
  rw [conv]
  have hr (y : ℕ) (hy : y ∈ m.divisors) := mark_pieces (d:=y) hk
    ((Nat.le_of_dvd hm (Nat.mem_divisors.mp hy).1).trans hu)
  calc
    _ = ∑ y ∈ m.divisors, ∑ p ∈ marks k x,
        if p ∣ y then markJ k x p (y/p)*ExtQ.phi k x (m/y) else 0 := by
      refine sum_congr rfl fun y hy => ?_
      rw [hr y hy,sum_mul]
      exact sum_congr rfl fun p _ => by split <;> simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [lifted_conv _ _ (mem_filter.mp hp).2.1.pos hm]
      split
      · exact (quotient_conv _ x hx (lam k) _).trans
          (collect _ (fun _ h => (mark_j_range hx h).2.2.2.2.2) _)
      rfl

#print axioms mark_j_range
#print axioms mark_pieces
#print axioms lifted_conv
#print axioms mark_stop
end PrimeGap37.PreUX
