import Target168PreRowsWBound
/-! 182 companion (crt), shared local arithmetic at a physical sample.
Here w/p occurs both in the cubic root and the additive argument. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreShared
open PreW PreRows
variable {g e p w q : ℕ}
set_option maxHeartbeats 2300000

def frequency (a : Sample g e) (p : ℕ) :=
  (e:ZMod p) * (a.c₀:ZMod p) *
    ((atUnit p a.u.val * atUnit p a.v.val * atUnit p (a.s.val*g/p))⁻¹).val

def original (a : Sample g e) (j : Coherent) (m n p : ℕ) : ℂ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    let w' := atUnit p (a.s.val*g/p)
    raw (j p / (atUnit p m * (atUnit p a.u.val * w')^3))
      (j p / (atUnit p n * (atUnit p a.v.val * w')^3)) (frequency a p)
  else 0

theorem inverse_unit (a : Sample g e) (hd : p ∣ a.s.val*g) :
    Nat.Coprime a.u.val p ∧ Nat.Coprime a.v.val p ∧ Nat.Coprime (a.s.val*g/p) p := by
  have hsq : Squarefree ((a.s.val*g/p)*p) := by rw [Nat.div_mul_cancel hd]; exact a.sq
  exact ⟨a.coprimeU.coprime_dvd_right hd,a.coprimeV.coprime_dvd_right hd,
    Nat.coprime_of_squarefree_mul hsq⟩

theorem key_read {k n : ℕ} (hk : Nat.Coprime k w) (hn : Nat.Coprime n w)
    (hp : p ∣ q) (hq : q ∣ w) :
    down hp (atUnit q ((k*n)%w)) = atUnit p k * atUnit p n := by
  have hprod := (hk.mul_left hn).coprime_dvd_right hq
  have hmod : Nat.ModEq q ((k*n)%w) (k*n) :=
    Nat.ModEq.of_dvd hq (by rw [Nat.ModEq,Nat.mod_mod])
  have heq : atUnit q ((k*n)%w) = atUnit q (k*n) := by
    apply at_eq
    rw [at_val hprod]
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr hmod
  rw [heq,down_at hp hprod]
  apply Units.ext
  rw [at_val (hprod.coprime_dvd_right hp),Nat.cast_mul,Units.val_mul,
    at_val (hk.coprime_dvd_right (hp.trans hq)),at_val (hn.coprime_dvd_right (hp.trans hq))]

theorem k_read (a : Sample g e) (hg : 0 < g) (he : 0 < e) (hp : p ∣ a.s.val*g/e) :
    (atUnit p (k a)).val = (a.c₀:ZMod p) := by
  let r := a.s.val*g/e
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos a.s.property hg) a.edvd) he
  let _ : NeZero r := ⟨hr.ne'⟩
  have hh : (k a:ZMod r) = (a.c₀:ZMod r) := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ r).mpr (k_spec a).1]
    exact ZMod.natCast_zmod_val _
  rw [at_val ((PreHit.k_unit a hg he).coprime_dvd_right
    (hp.trans (Nat.div_dvd_of_dvd a.edvd)))]
  have h := congrArg (ZMod.castHom hp (ZMod p)) hh
  simpa only [map_natCast,map_intCast] using h

theorem frequency_unit (a : Sample g e) (hg : 0 < g) (he : 0 < e)
    (hp : p ∣ a.s.val*g/e) :
    frequency a p = (atUnit p e * atUnit p (k a) /
      (atUnit p a.u.val * atUnit p a.v.val * atUnit p (a.s.val*g/p))).val := by
  have hc : Nat.Coprime e p := (split_coprime a).symm.coprime_dvd_right hp
  rw [frequency,div_eq_mul_inv,Units.val_mul,Units.val_mul,at_val hc,k_read a hg he hp]

theorem frequency_zero (a : Sample g e) (hp : p ∣ e) : frequency a p = 0 := by
  rw [frequency,(ZMod.natCast_eq_zero_iff e p).mpr hp,zero_mul,zero_mul]

theorem original_active (a : Sample g e) (j : Coherent) (m n : ℕ)
    (hg : 0 < g) (he : 0 < e) (hp : p ∈ (a.s.val*g/e).primeFactors) :
    original a j m n p =
    primeEntry (scale j (a.s.val*g) e)
      (atUnit (a.s.val*g/e) (group a).2.1) (atUnit (a.s.val*g/e) (group a).2.2) m n p := by
  have hh := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hh⟩
  have hk := PreHit.k_unit a hg he
  have hr := Nat.div_dvd_of_dvd a.edvd
  rw [original,dite_eq_left hh,primeEntry,dite_eq_left (And.intro hh hd)]
  simp only [group,scale,ExtSixthMean.physMap,frequency_unit a hg he hd,
    key_read hk a.coprimeU hd hr,key_read hk a.coprimeV hd hr]
  exact active _ _ _ _ _ _ _ _

theorem original_inactive (a : Sample g e) (j : Coherent) (m n : ℕ)
    (hg : 0 < g) (he : 0 < e) (hp : p ∈ e.primeFactors)
    (hm : Nat.Coprime m (a.s.val*g)) (hn : Nat.Coprime n (a.s.val*g)) :
    original a j m n p = factor (atUnit e m) (atUnit e n)
      (atUnit e (group a).2.1 / atUnit e (group a).2.2) p := by
  have hh := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hh⟩
  have hk := PreHit.k_unit a hg he
  rw [original,dite_eq_left hh,factor,dite_eq_left hd,down_at hd (hm.coprime_dvd_right a.edvd),
    down_at hd (hn.coprime_dvd_right a.edvd),map_div]
  simp only [group,frequency_zero a hd,key_read hk a.coprimeU hd a.edvd,
    key_read hk a.coprimeV hd a.edvd,mul_div_mul_left_eq_div]
  exact inactive _ _ _ _ _ _

end PrimeGap37.PreShared
end

