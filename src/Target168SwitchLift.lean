import Target168SwitchBuckets

/-! target168_switch_divisor.md §5.
Reindex the finite integer bilinear form by the three genuine quotient
labels. The shared local coefficients need only the entrywise bound,
not a second trace estimate.
-/
noncomputable section
open Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace PrimeGap37.SwitchLocal

theorem bound_entries {e : ℕ} [NeZero e] {J : ℝ} {D : ZMod e → ZMod e → ℂ}
    (hD : ∀ i j, ‖D i j‖ ≤ J) : Acts D (e * J) := by
  let A : Matrix (ZMod e) (ZMod e) ℂ := Matrix.of D
  have hh : ‖A‖^2 ≤ ((e:ℝ) * J)^2 := by
    refine (op_sq_of_columns A).trans ?_
    calc
      _ ≤ ∑ _j : ZMod e, ∑ _i : ZMod e, J^2 := by
        refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (hD i j) 2
      _ = _ := by simp [ZMod.card]; ring
  intro v
  exact (acts_op A v).trans (mul_le_mul_of_nonneg_right hh (by positivity))

variable {a e N : ℕ} [NeZero a] [NeZero e] [NeZero N]

def packet (D : ZMod a → ZMod e → ZMod e → ℂ) (A : ZMod N → ZMod N → ℂ)
    (i j : Label a e N) : ℂ :=
  if i.1 = j.1 then D i.1 i.2.1 j.2.1 * A i.2.2 j.2.2 else 0

theorem packet_acts {J B : ℝ} {D : ZMod a → ZMod e → ZMod e → ℂ}
    (hD : ∀ r i j, ‖D r i j‖ ≤ J)
    {A : ZMod N → ZMod N → ℂ} (ha : Acts A B) :
    Acts (packet D A) ((e*J)*B) := by
  intro f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type
    (fun j : Label a e N => ‖f j‖^2),mul_sum]
  refine sum_le_sum fun r _ => ?_
  have h := ((bound_entries (hD r)).tensor ha) (fun ij => f (r, ij))
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, sum_eq_single r]
  · simp only [packet,ite_true]
  · intro b _ hb
    simp [packet,Ne.symm hb]
  · simp

/-- Exact double reindexing, before taking the norm. -/
theorem bucket_bilinear (S : Finset ℤ) (f g : ℤ → ℂ)
    (A : Label a e N → Label a e N → ℂ) :
    (∑ n ∈ S, conj (f n) * ∑ m ∈ S, A (addr a e N n) (addr a e N m) * g m) =
      ∑ i, conj (foldRow S f i) * ∑ j, A i j * foldRow S g j := by
  have hf (u : ℤ → ℂ) (F : Label a e N → ℂ) :
      (∑ n ∈ S, F (addr a e N n) * u n) = ∑ i, F i * foldRow S u i := by
    rw [←sum_fiberwise S (addr a e N)]
    refine sum_congr rfl fun i _ => ?_
    rw [foldRow,mul_sum]
    exact sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
  simp_rw [hf g (A _)]
  rw [←sum_fiberwise S (addr a e N)]
  refine sum_congr rfl fun i _ => ?_
  rw [foldRow,map_sum,sum_mul]
  exact sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]

theorem lift_packet {J B : ℝ} {D : ZMod a → ZMod e → ZMod e → ℂ}
    (hD : ∀ r i j, ‖D r i j‖ ≤ J)
    {A : ZMod N → ZMod N → ℂ} (ha : Acts A B)
    (hc : Nat.Coprime (a*e) N) {S : Finset ℤ} {X : ℕ}
    (hS : ∀ n ∈ S, -(X:ℤ) ≤ n ∧ n ≤ X) (f : ℤ → ℂ) :
    ‖∑ n ∈ S, conj (f n) * ∑ m ∈ S,
      packet D A (addr a e N n) (addr a e N m) * f m‖ ^ 2 ≤
       ((e*J)*B * ((1 + 2*(X:ℝ)/↑(a*e*N)) * ∑ n ∈ S, ‖f n‖^2))^2 := by
  rw [bucket_bilinear]
  refine ((packet_acts hD ha).bilinear _ _).trans ?_
  rw [mul_pow ((e:ℝ)*J*B) _ 2,mul_left_comm,←sq]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (fold_energy hc hS f) 2) (by positivity)

#print axioms bound_entries
#print axioms packet_acts
#print axioms bucket_bilinear
#print axioms lift_packet
end PrimeGap37.SwitchLocal
