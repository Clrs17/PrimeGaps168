import Target168PreMerge
/-! target168_last_solution §5 (5). A marker d is fixed before all
moduli. For the unit mean keep every reduced residue instead of estimating
φ(q) from below. No +1 per cell, just one per marker and modulus. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreX
open UnifiedError
set_option maxHeartbeats 1500000
variable {q a d : ℕ} {Y : ℝ}

theorem mark_inj (hd : d ∣ a) {b : ℕ} (hb : d ∣ b) (ha : a.Coprime q)
    (he : Nat.ModEq q a b) (hh : a/d/q = b/d/q) : a = b := by
  have hc : Nat.Coprime q d := (ha.coprime_dvd_left hd).symm
  have hm : Nat.ModEq q (a/d) (b/d) := by
    apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    rw [Nat.mul_div_cancel' hd,Nat.mul_div_cancel' hb]
    exact he
  have h1 := Nat.div_add_mod (a/d) q
  rw [hh,show a/d%q=b/d%q from hm,Nat.div_add_mod] at h1
  have h2 := congrArg (fun t => d*t) h1
  rwa [Nat.mul_div_cancel' hd,Nat.mul_div_cancel' hb,eq_comm] at h2

theorem mark_range (hq : 0 < q) (hd : 0 < d) {n : ℕ} (hn : (n:ℝ) ≤ Y) :
    n/d/q ∈ range (⌊Y/d/q⌋₊ + 1) := by
  refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
  rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  have h := le_trans (Nat.mul_le_mul_right d (Nat.div_mul_le_self (n/d) q))
    (Nat.div_mul_le_self n d)
  exact le_trans (by exact_mod_cast h :
    ((n/d/q:ℕ):ℝ)*q*d ≤ (n:ℝ)) hn

def mark (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

theorem true_mark (hq : 0 < q) (hd : 0 < d) (ha : a.Coprime q)
    (S : Finset ℕ) (hy : 0 ≤ Y) (hs : ∀ n ∈ S, (n:ℝ) ≤ Y) :
    residueSum S (mark d) q a ≤ Y/d/q+1 := by
  let T := (S.filter (fun n => Nat.ModEq q n a)).filter fun n => d ∣ n
  have hc : T.card ≤ (range (⌊Y/d/q⌋₊ + 1)).card := by
    apply card_le_card_of_injOn (fun n => n/d/q)
    · exact fun n hn => mark_range hq hd (hs n (mem_filter.mp (mem_filter.mp hn).1).1)
    · intro n hn m hm he
      obtain ⟨hn,hdn⟩ := mem_filter.mp hn
      obtain ⟨hm,hdm⟩ := mem_filter.mp hm
      have h1 := (mem_filter.mp hn).2
      have h2 := (mem_filter.mp hm).2
      exact mark_inj hdn hdm (by rw [Nat.coprime_iff_gcd_eq_one,h1.gcd_eq]; exact ha.gcd_eq_one)
        (h1.trans h2.symm) he
  rw [card_range] at hc
  rw [residueSum,show mark d = fun n => if d ∣ n then (1:ℝ) else 0 from rfl,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (by positivity)) _

def residueUnit (q n : ℕ) : (ZMod q)ˣ :=
  if h : n.Coprime q then ZMod.unitOfCoprime n h else 1

theorem unit_mark (hq : 0 < q) (hd : 0 < d)
    (S : Finset ℕ) (hy : 0 ≤ Y) (hs : ∀ n ∈ S, (n:ℝ) ≤ Y) :
    unitMean S (mark d) q ≤ Y/d/q+1 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let T := (S.filter (fun n => n.Coprime q)).filter fun n => d ∣ n
  have hc : T.card ≤ (range (⌊Y/d/q⌋₊ + 1) ×ˢ (univ : Finset (ZMod q)ˣ)).card := by
    apply card_le_card_of_injOn (fun n => (n/d/q,residueUnit q n))
    · exact fun n hn => mem_product.mpr ⟨mark_range hq hd
        (hs n (mem_filter.mp (mem_filter.mp hn).1).1),mem_univ _⟩
    · intro n hn m hm he
      obtain ⟨hn,hdn⟩ := mem_filter.mp hn
      obtain ⟨hm,hdm⟩ := mem_filter.mp hm
      have h1 := (mem_filter.mp hn).2
      have h2 := (mem_filter.mp hm).2
      apply mark_inj hdn hdm h1 _ (congrArg Prod.fst he)
      have hz : residueUnit q n = residueUnit q m := congrArg Prod.snd he
      rw [residueUnit,residueUnit,dite_eq_left h1,dite_eq_left h2] at hz
      rw [← ZMod.natCast_eq_natCast_iff,← ZMod.coe_unitOfCoprime n h1,
        ← ZMod.coe_unitOfCoprime m h2,hz]
  rw [card_product,card_range,card_univ,ZMod.card_units_eq_totient] at hc
  rw [unitMean,show mark d = fun n => if d ∣ n then (1:ℝ) else 0 from rfl,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))]
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le (by positivity)) _) (by positivity)

#print axioms mark_inj
#print axioms true_mark
#print axioms unit_mark
end PrimeGap37.PreX
end
