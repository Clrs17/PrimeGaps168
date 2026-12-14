import Target168PreRowsLabels
import Target168PreHighMin
/-! Actual pairs after the first square and nonzero c after Poisson.
r,r' are the two original outer moduli. No quotienting by signs. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT PreDiv
variable {H u s l m : ℝ} {X g e : ℕ} {t : PreDiv.Triple}
  {S : Finset ℕ} {R : ℕ → Finset ℕ}
set_option maxHeartbeats 2800000

structure Raw where
  s : ℕ
  r : ℕ
  r' : ℕ
  c : ℤ

def within (S : Finset ℕ) (R : ℕ → Finset ℕ) (d : Raw) :=
  d.s ∈ S ∧ d.r ∈ R d.s ∧ d.r' ∈ R d.s ∧ d.c ≠ 0

def pair (d : Raw) := (d.r.gcd d.r', d.c.natAbs.gcd (d.s*d.r.gcd d.r'))

structure Reads (d : Raw) (a : Sample g e) : Prop where
  s : a.s.val = d.s
  u : g*a.u.val = d.r
  v : g*a.v.val = d.r'
  c : (e:ℤ)*a.c₀ = d.c

theorem Reads.inj {d d' : Raw} (a : Sample g e) (h : Reads d a) (h' : Reads d' a) :
    d = d' := by
  cases d; cases d'
  simp only [Raw.mk.injEq]
  exact ⟨h.s.symm.trans h'.s,h.u.symm.trans h'.u,h.v.symm.trans h'.v,h.c.symm.trans h'.c⟩

theorem leg_squarefree {v r w : ℕ} (h : ExistsLeg X H u s l m t v r) (hh : g*w = r) :
    Squarefree (v*g) ∧ Squarefree w ∧ Nat.Coprime w (v*g) := by
  have h' : Squarefree ((v*g)*w) := by
    rw [mul_assoc,hh]
    exact h.facts.2.2.1.squarefree_of_dvd (by rw [mul_assoc]; exact dvd_mul_left _ _)
  exact ⟨h'.squarefree_of_dvd (dvd_mul_right _ _),h'.squarefree_of_dvd (dvd_mul_left _ _),
    (Nat.coprime_of_squarefree_mul h').symm⟩

theorem sample_of_pair (F : Linked X H u s l m t S R) {d : Raw} (h : within S R d)
    (hk : pair d = (g,e)) :
    ∃ a : Sample g e, Reads d a ∧ Squarefree a.u.val ∧ Squarefree a.v.val := by
  have hr := F.witness _ h.1 _ h.2.1
  have hr' := F.witness _ h.1 _ h.2.2.1
  have hg : d.r.gcd d.r' = g := congrArg Prod.fst hk
  have he : d.c.natAbs.gcd (d.s*g) = e := by rw [← hg]; exact congrArg Prod.snd hk
  have hd : g ∣ d.r := hg ▸ Nat.gcd_dvd_left _ _
  have hd' : g ∣ d.r' := hg ▸ Nat.gcd_dvd_right _ _
  have hv := hr.facts.1
  have hp : 0 < g := hg ▸ Nat.gcd_pos_of_pos_left _ hr.facts.2.1
  have hc := Int.natAbs_pos.mpr h.2.2.2
  have he' : 0 < e := he ▸ Nat.gcd_pos_of_pos_left _ hc
  have hce : (e:ℤ) ∣ d.c := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,← he]
    exact Nat.gcd_dvd_left _ _
  have ec := Int.mul_ediv_cancel' hce
  have h₁ := leg_squarefree hr (Nat.mul_div_cancel' hd)
  have h₂ := leg_squarefree hr' (Nat.mul_div_cancel' hd')
  have hw : e ∣ d.s*g := he ▸ Nat.gcd_dvd_right _ _
  have hf : (d.c/e).natAbs = d.c.natAbs/e := by
    rw [← show e*(d.c/e).natAbs = d.c.natAbs by
      simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs ec,
      Nat.mul_div_cancel_left _ he']
  have hu : Nat.Coprime (d.r/g) (d.r'/g) := by
    rw [← hg]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hr.facts.2.1)
  have hc' : Nat.Coprime (d.c/e).natAbs (d.s*g/e) := by
    rw [hf,← he]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hc)
  have hn : d.c/e ≠ 0 := fun h' => h.2.2.2 (by rw [← ec,h',mul_zero])
  refine ⟨⟨⟨d.s,hv⟩,⟨d.r/g,Nat.div_pos (Nat.le_of_dvd hr.facts.2.1 hd) hp⟩,
    ⟨d.r'/g,Nat.div_pos (Nat.le_of_dvd hr'.facts.2.1 hd') hp⟩,d.c/e,hn,h₁.1,hw,hc',
    h₁.2.2,h₂.2.2,hu⟩,⟨rfl,Nat.mul_div_cancel' hd,Nat.mul_div_cancel' hd',ec⟩,
    h₁.2.1,h₂.2.1⟩

end PrimeGap37.PreMoving
end
