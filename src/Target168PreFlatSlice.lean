import Target168PreFlatAnchor
import Target168PreFlatGroup
import Target168PreFlatCost
/-! Complete the positive square on exactly one z fibre of a fixed
pair of prefixes. Duplicated v,v' pairs are ruled out by sample injection. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

variable {ι : Type*}
def obs (σ : ι → Sample g e) (k : Idx ι) := ((σ k.1).v.val,(σ k.2).v.val)
def val (σ : ι → Sample g e) (m : Fin N → ℕ) (ρ : ∀ i, UnitAt (modulus (σ i))) (k : Idx ι) :=
  PreHit.pair (X m (σ k.1) (ρ k.1)) (X m (σ k.2) (ρ k.2))

theorem obs_inj (hg : 0 < g) {I : Finset ι} (σ : ι → Sample g e)
    (hi : Set.InjOn σ I) (S : Finset (Idx ι)) (hs : S ⊆ taken I σ)
    (a b : Sample g e) (hp : ∀ k ∈ S, enc (σ k.1) = enc a ∧ enc (σ k.2) = enc b) :
    Set.InjOn (obs σ) S := by
  intro i h j h' he
  obtain ⟨h1,h2,h3⟩ := enc_eq hg ((hp i h).1.trans (hp j h').1.symm)
  obtain ⟨h4,h5,h6⟩ := enc_eq hg ((hp i h).2.trans (hp j h').2.symm)
  obtain ⟨hi1,hi2,_⟩ := inside (hs h)
  obtain ⟨hj1,hj2,_⟩ := inside (hs h')
  have eq1 := hi hi1 hj1 (sample_ext h1 h2 (Subtype.ext (congrArg Prod.fst he)) h3)
  have eq2 := hi hi2 hj2 (sample_ext h4 h5 (Subtype.ext (congrArg Prod.snd he)) h6)
  exact Sigma.ext eq1 (heq_of_eq eq2)

theorem one_z {B : ℝ} (hb : 0 ≤ B) (hw : WeilTwo) (hf : FKM B)
    (a b : Sample g e) (J : Roots) (ρ : UnitAt (modulus a)) (τ : UnitAt (modulus b))
    (ha : Squarefree a.u.val) (hb' : Squarefree b.u.val)
    (hla : leg a (modulus a) J ρ) (hlb : leg b (modulus b) J τ)
    (m : Fin N → ℕ) (hm : Function.Injective m)
    (S : Finset (ℕ × ℕ)) (z : ℤ) (hn : S.Nonempty)
    (hs : ∀ p ∈ S, p.1 ≤ 4*a.u.val ∧
      (A b a:ℤ)*p.1 - (A a b:ℤ)*p.2 = ((a.s.val*g:ℕ):ℤ)*z) :
    (∑ p ∈ S, along a b J m p.1 p.2) ≤
      5 * (price B a b * ∑ i ∈ univ.image m, ∑ j ∈ univ.image m,
        PreHit.cell (gamma a b) z i j) := by
  obtain ⟨⟨r,s⟩,hr⟩ := hn
  have he : (A b a:ℤ)*r - (A a b:ℤ)*s = ((a.s.val*g:ℕ):ℤ)*z := (hs _ hr).2
  refine (extend a b J m S r s (fun p h => ⟨(hs p h).1,(hs p h).2.trans he.symm⟩)).trans ?_
  let R : ℤ := (r%A a b:ℕ)
  let T : ℤ := s - (A b a:ℤ)*(r/A a b:ℕ)
  have he' : (A b a:ℤ)*R - (A a b:ℤ)*T = ((a.s.val*g:ℕ):ℤ)*z := by
    have hh : (r:ℤ) = R + (A a b : ℤ)*(r/A a b:ℕ) := by
      unfold R
      exact_mod_cast (Nat.mod_add_div r (A a b)).symm
    unfold T
    linear_combination he - (A b a:ℤ)*hh
  exact mul_le_mul_of_nonneg_left (complete_price m hm (gamma a b) (run a b J R)
    (run b a J T) z (price B a b) (fun i _ j _ =>
      line_bound hb hw hf a b J ρ τ ha hb' hla hlb R T z i j he')) (by norm_num)
#print axioms obs_inj
#print axioms one_z

end PrimeGap37.PreFlat
end
