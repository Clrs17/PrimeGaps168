import Target168SwitchPair

/-! The actual three residue labels from target168_switch_divisor.md §5.
There is no unit restriction on the coefficient index. -/
noncomputable section
open Finset
namespace PrimeGap37.SwitchLocal

abbrev Label (a e N : ℕ) := ZMod a × ZMod e × ZMod N

def addr (a e N : ℕ) (n : ℤ) : Label a e N :=
  ((n:ZMod a), ((n/(a:ℤ):ℤ):ZMod e), (n:ZMod N))

def bucket {a e N : ℕ} (S : Finset ℤ) (i : Label a e N) : Finset ℤ :=
  S.filter (fun n => addr a e N n = i)

def foldRow {a e N : ℕ} (S : Finset ℤ) (f : ℤ → ℂ) (i : Label a e N) : ℂ :=
  ∑ n ∈ bucket S i, f n

theorem pair_dvd {a e : ℕ} {n m : ℤ}
    (h : (n:ZMod a) = (m:ZMod a))
    (ht : ((n/(a:ℤ):ℤ):ZMod e) = ((m/(a:ℤ):ℤ):ZMod e)) :
    ((↑(a*e):ℤ)) ∣ m-n := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at ht
  rw [Nat.cast_mul]
  have he : m-n = a * (m/(a:ℤ)-n/(a:ℤ)) := by
    linear_combination Int.emod_add_mul_ediv n a - Int.emod_add_mul_ediv m a - h
  rw [he]
  exact mul_dvd_mul_left _ ht

theorem addr_dvd {a e N : ℕ} {n m : ℤ} (hc : Nat.Coprime (a*e) N)
    (h : addr a e N n = addr a e N m) :
    (↑(a*e*N):ℤ) ∣ m-n := by
  simp only [addr, Prod.mk.injEq] at h
  have h1 := pair_dvd h.1 h.2.1
  have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.2.2
  exact Int.natCast_dvd.mpr (hc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h1)
    (Int.natCast_dvd.mp h2))

theorem addr_coprime {M : ℕ} (hM : Squarefree M) {z : ℤ} (hz : z ≠ 0) :
    Nat.Coprime (z.natAbs * M.gcd z.natAbs) (M / M.gcd z.natAbs) := by
  have hc := (Nat.coprime_div_gcd_of_squarefree hM (Int.natAbs_ne_zero.mpr hz)).symm
  exact hc.mul_left (hc.of_dvd_left (Nat.gcd_dvd_right _ _))

theorem bucket_count {a e N : ℕ} (hc : Nat.Coprime (a*e) N) (hD : 0 < a*e*N)
    {S : Finset ℤ} {X : ℕ} (hS : ∀ n ∈ S, -(X:ℤ) ≤ n ∧ n ≤ X)
    (i : Label a e N) :
    (bucket S i).card ≤ 2*X/(a*e*N) + 1 := by
  let D := a*e*N
  have hp : 0 < (D:ℤ) := by exact_mod_cast hD
  let b (n : ℤ) := (n+X)/(D:ℤ)
  have hi : (bucket S i).card ≤ (Icc (0:ℤ) ((↑(2*X):ℤ)/D)).card := by
    refine card_le_card_of_injOn b ?_ ?_
    · intro n hn
      obtain ⟨hl,hu⟩ := hS n (mem_filter.mp hn).1
      exact mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hp.le, Int.ediv_le_ediv hp (by omega)⟩
    · intro n hn m hm h
      have eq : addr a e N n = addr a e N m :=
        (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
      have hd : (D:ℤ) ∣ (m+X)-(n+X) := by
        rw [add_sub_add_right_eq_sub]
        exact addr_dvd hc eq
      have hr := (ZMod.intCast_eq_intCast_iff' _ _ _).mp
        ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hd)
      have hb := Int.emod_add_mul_ediv (n+X) D
      unfold b at h
      rw [h,hr,Int.emod_add_mul_ediv] at hb
      omega
  rw [Int.card_Icc, ← Int.natCast_ediv, sub_zero] at hi
  change _ ≤ 2*X/D + 1
  rw [← Int.natCast_succ,Int.toNat_natCast] at hi
  exact hi

theorem norm_sum_sq (S : Finset ℤ) (f : ℤ → ℂ) :
    ‖∑ n ∈ S, f n‖ ^ 2 ≤ S.card * ∑ n ∈ S, ‖f n‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun n => ‖f n‖)

theorem fold_energy {a e N : ℕ} [NeZero a] [NeZero e] [NeZero N]
    (hc : Nat.Coprime (a*e) N) {S : Finset ℤ} {X : ℕ}
    (hS : ∀ n ∈ S, -(X:ℤ) ≤ n ∧ n ≤ X) (f : ℤ → ℂ) :
    ∑ i : Label a e N, ‖foldRow S f i‖ ^ 2 ≤
      (1 + 2 * (X:ℝ) / ↑(a*e*N)) * ∑ n ∈ S, ‖f n‖ ^ 2 := by
  have hD : 0 < a*e*N := Nat.mul_pos (Nat.mul_pos (NeZero.pos a) (NeZero.pos e)) (NeZero.pos N)
  let L := 1 + 2 * (X:ℝ) / ↑(a*e*N)
  calc
    _ ≤ ∑ i : Label a e N, L * ∑ n ∈ bucket S i, ‖f n‖ ^ 2 := by
      refine sum_le_sum fun i _ => (norm_sum_sq _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hv := Nat.cast_le (α:=ℝ) |>.mpr (bucket_count hc hD hS i)
      refine hv.trans ?_
      rw [Nat.cast_add,Nat.cast_one,add_comm]
      apply add_le_add le_rfl
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        (Nat.cast_div_le (α:=ℝ) (m:=2*X) (n:=a*e*N))
    _ = _ := by
      rw [← mul_sum]
      exact congrArg (L * ·) (sum_fiberwise S (addr a e N) (fun n => ‖f n‖^2))

#print axioms pair_dvd
#print axioms addr_dvd
#print axioms addr_coprime
#print axioms bucket_count
#print axioms norm_sum_sq
#print axioms fold_energy
end PrimeGap37.SwitchLocal
