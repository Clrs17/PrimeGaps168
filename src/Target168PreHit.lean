import Target168PreRowsGroups
/-! rows §3: z = 0, on the actual CRT keys of rows §2. The indexed
sample family may not be replaced by the image of its exponents. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreRows
variable {g e : ℕ}

theorem rigid {u v a b : ℕ} (hu : 0 < u) (_ha : 0 < a) (hc : u.Coprime v)
    (hd : a.Coprime b) (he : a*v = u*b) : u=a ∧ v=b := by
  have h1 : u ∣ a := hc.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right _ _)
  have h2 : a ∣ u := hd.dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _)
  obtain rfl := Nat.dvd_antisymm h1 h2
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hu he⟩

def sameSlope (a b : Sample g e) : Prop :=
  b.u.val * a.v.val = a.u.val * b.v.val

theorem hit_key (a b : Sample g e) (h : group a = group b) (hz : sameSlope a b) :
    a.s=b.s ∧ a.u=b.u ∧ a.v=b.v ∧
    Nat.ModEq (a.s.val*g/e) (a.c₀ : ZMod (a.s.val*g/e)).val (b.c₀ : ZMod (a.s.val*g/e)).val := by
  have hs := congrArg Prod.fst h
  change a.s.val = b.s.val at hs
  obtain ⟨hu,hv⟩ := rigid a.u.property b.u.property a.coprimeUV b.coprimeUV hz
  refine ⟨Subtype.ext hs,Subtype.ext hu,Subtype.ext hv,?_⟩
  have he := congrArg (fun t : Key => t.2.1) h
  change (k a*a.u.val) % (a.s.val*g) = (k b*b.u.val) % (b.s.val*g) at he
  have hu' : a.u=b.u := Subtype.ext hu
  rw [← hs,← hu'] at he
  have hk : Nat.ModEq (a.s.val*g) (k a) (k b) :=
    Nat.ModEq.cancel_right_of_coprime a.coprimeU.symm.gcd_eq_one he
  have hb := (k_spec b).1
  rw [← hs] at hb
  exact (k_spec a).1.symm.trans
    ((hk.of_dvd (Nat.div_dvd_of_dvd a.edvd)).trans hb)

theorem hit_signed (a b : Sample g e) (hg : 0 < g) (he : 0 < e)
    (h : group a = group b) (hz : sameSlope a b) :
    Int.ModEq (a.s.val*g/e : ℕ) a.c₀ b.c₀ := by
  have hp : 0 < a.s.val*g := Nat.mul_pos a.s.property hg
  let _ : NeZero (a.s.val*g/e) :=
    ⟨(Nat.div_pos (Nat.le_of_dvd hp a.edvd) he).ne'⟩
  have hu := (hit_key a b h hz).2.2.2
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu

theorem sample_ext {a b : Sample g e} (hs : a.s=b.s) (hu : a.u=b.u)
    (hv : a.v=b.v) (hc : a.c₀=b.c₀) : a=b := by
  cases a
  cases b
  simp only at hs hu hv hc
  subst_vars
  rfl

theorem hit_count (a : Sample g e) (hg : 0 < g) (he : 0 < e)
    (J : Finset (Sample g e)) (H : ℕ) (h : ∀ b ∈ J,
      group a = group b ∧ sameSlope a b ∧ b.c₀.natAbs ≤ H) :
    J.card ≤ 2 * (H / (a.s.val*g/e) + 1) := by
  let d := a.s.val*g/e
  let f := fun b : Sample g e => (decide (0 < b.c₀), b.c₀.natAbs / d)
  have hinj : Set.InjOn f J := by
    intro b hb c hc hbc
    obtain ⟨hb1,hb2,_⟩ := h b hb
    obtain ⟨hc1,hc2,_⟩ := h c hc
    obtain ⟨hbs,hbu,hbv,_⟩ := hit_key a b hb1 hb2
    obtain ⟨hcs,hcu,hcv,_⟩ := hit_key a c hc1 hc2
    refine sample_ext (hbs.symm.trans hcs) (hbu.symm.trans hcu) (hbv.symm.trans hcv) ?_
    have hk : Int.ModEq (d:ℤ) b.c₀ c.c₀ :=
      (hit_signed a b hg he hb1 hb2).symm.trans (hit_signed a c hg he hc1 hc2)
    have hs : 0 < b.c₀ ↔ 0 < c.c₀ := by
      simpa only [f,decide_eq_decide] using congrArg Prod.fst hbc
    have hd : b.c₀.natAbs / d = c.c₀.natAbs / d := congrArg Prod.snd hbc
    have hm : Nat.ModEq d b.c₀.natAbs c.c₀.natAbs := by
      rw [← Int.natCast_modEq_iff,Int.natCast_natAbs,Int.natCast_natAbs]
      by_cases hh : 0 < b.c₀
      · rw [abs_of_pos hh, abs_of_pos (hs.mp hh)]
        exact hk
      · rw [abs_of_nonpos (le_of_not_gt hh),abs_of_nonpos (le_of_not_gt (mt hs.mpr hh))]
        exact hk.neg
    have h1 := Nat.div_add_mod b.c₀.natAbs d
    rw [hd,show b.c₀.natAbs % d = c.c₀.natAbs % d from hm,Nat.div_add_mod] at h1
    omega
  have hcard : J.card ≤ ((univ : Finset Bool) ×ˢ range (H / d + 1)).card := by
    refine card_le_card_of_injOn f ?_ hinj
    exact fun b hb => mem_product.mpr ⟨mem_univ _,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (h b hb).2.2))⟩
  simpa [d] using hcard

#print axioms rigid
#print axioms hit_key
#print axioms hit_signed
#print axioms hit_count
end PrimeGap37.PreHit
end
