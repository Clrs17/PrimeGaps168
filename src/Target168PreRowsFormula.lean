import Target168PreRowsExpansion
/-! Unweighted second Poisson input, one ordered pair and one pair of unit labels.
182 (poisson) and (crt), lines 620–659. For c ≠ 0 expand the two normalized
T legs and the C product prime by prime as in SY 10:1014–1022. No physical
sample, sieve coefficient, shell choice or inequality occurs in the input. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreSecond
open PreDiv PreShared PreMoving PreCenter
set_option maxHeartbeats 3200000

variable {X a v : ℕ} {H u s l M : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}
    {r : ℕ × ℕ} {ψ : ℤ → ℝ} {φ : ℝ → ℂ}

def localT (j : Coherent) (u v w m : ℕ) (c : ℤ) : ℂ :=
  PreRegular.scalar (u.gcd c.natAbs) *
    ∏ p ∈ u.primeFactors, if p ∣ u/(u.gcd c.natAbs) then
      PreFlat.corrAt p (-(j p).val * ((c:ZMod p)*(w:ZMod p)^2*
        ((u/p:ℕ):ZMod p)^2)⁻¹ * (v:ZMod p)) m else 1

def localC (j : Coherent) (u v w m n : ℕ) (c : ℤ) : ℂ :=
  ∏ p ∈ w.primeFactors, if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    let w' := atUnit p (w/p)
    raw (j p / (atUnit p m * (atUnit p u * w')^3))
      (j p / (atUnit p n * (atUnit p v * w')^3))
      ((c:ZMod p) * ((atUnit p u * atUnit p v * w')⁻¹).val)
  else 0

def fourierG (t : Triple) (a v : ℕ) (r p : ℕ × ℕ) (c : ℤ) : ℂ :=
  let U := (reduce r).1
  let V := (reduce r).2
  let W := v*common r
  let J := effective a t
  if c = 0 then kernel0 (a*P t) (b t) U V W p.1 p.2
  else (Real.sqrt ((U:ℝ)*V) : ℂ) * localT J U V W p.1 c *
      star (localT J V U W p.2 (-c)) * localC J U V W p.1 p.2 c

def mode (t : Triple) (a v : ℕ) (r p : ℕ × ℕ) (φ : ℝ → ℂ) (c : ℤ) : ℂ :=
  let C := ((reduce r).1:ℝ)*(reduce r).2*((v:ℝ)*common r)
  φ ((c:ℝ)/C)/(C:ℂ) * fourierG t a v r p c

def Poisson (t : Triple) (a : ℕ) (ψ : ℤ → ℝ) (φ : ℝ → ℂ) : Prop :=
  ∀ (v : ℕ) (r p : ℕ × ℕ), (reduce r).1.Coprime (reduce r).2 →
    InZero (a*P t) (b t) (reduce r).1 (reduce r).2 (v*common r) p.1 p.2 →
    HasSum (mode t a v r p φ) (physical t a v r p ψ)

theorem effective_full {r : ℕ} (hs : Squarefree (b t*v*r))
    (ha : a.Coprime (b t*v*r)) :
    (a*P t).Coprime (v*r) ∧ (b t).Coprime (v*r) := by
  have hu : (a*P t).Coprime (v*r) := by
    apply Nat.coprime_of_dvd
    intro p hp hd he
    exact hp.coprime_iff_not_dvd.mp (effective_units hs ha hp he).1.symm hd
  rw [mul_assoc] at hs
  exact ⟨hu,Nat.coprime_of_squarefree_mul hs⟩

theorem actual_unit {r n U g : ℕ}
    (h : ExistsLeg X H u s l M t v r) (ha : a.Coprime (b t*v*r))
    (hn : n.Coprime (b t*v*r)) (hr : g*U = r) :
    Squarefree (v*g) ∧ Squarefree U ∧
    PreCenter.ok (a*P t) (b t) (v*g) n U ∧ PreCenter.ok (a*P t) (b t) U n (v*g) := by
  obtain ⟨hw,hu,hh⟩ := leg_squarefree h hr
  obtain ⟨hj,hb⟩ := effective_full h.facts.2.2.1 ha
  have hn' := hn.coprime_dvd_right (show v*r ∣ b t*v*r by rw [mul_assoc];exact dvd_mul_left _ _)
  rw [← hr,← mul_assoc,Nat.coprime_mul_iff_right] at hj hb hn'
  exact ⟨hw,hu,⟨hj.2,hb.2,hh.symm,hn'.2⟩,⟨hj.1,hb.1,hh,hn'.1⟩⟩

theorem actual_pair (F : Linked X H u s l M t S R)
    (ha : ∀ v ∈ S, ∀ r ∈ R v, Nat.Coprime a (b t*v*r))
    (hv : v ∈ S) (hr : r ∈ R v ×ˢ R v) {p : ℕ × ℕ}
    (hx : p.1.Coprime (b t*v*r.1)) (hy : p.2.Coprime (b t*v*r.2)) :
    (reduce r).1.Coprime (reduce r).2 ∧
    InZero (a*P t) (b t) (reduce r).1 (reduce r).2 (v*common r) p.1 p.2 := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hr
  have h := F.witness _ hv _ h₁
  obtain ⟨hw,hu,hj,hl⟩ := actual_unit h (ha _ hv _ h₁) hx
    (show common r*(reduce r).1 = r.1 from congrArg Prod.fst (PreCenter.recover r))
  obtain ⟨_,hv',hk,hm⟩ := actual_unit (F.witness _ hv _ h₂) (ha _ hv _ h₂) hy
    (show common r*(reduce r).2 = r.2 from congrArg Prod.snd (PreCenter.recover r))
  exact ⟨Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ h.facts.2.1),
    ⟨hu,hv',hw,hj,hk,hl,hm⟩⟩

end PrimeGap37.PreSecond
end
