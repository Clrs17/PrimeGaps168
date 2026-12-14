import Target168PreHighMin
import Target168PreRowsUniform
/-! The two auxiliary subpower constants for the original matched
square. Both estimates hold before choosing the factors or any labels. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreDiv
open PreTV PreX
set_option maxHeartbeats 1500000

open ExtT PreCenter
variable {X : ℕ} {H u s l m : ℝ} {t : Triple} {S : Finset ℕ} {R : ℕ → Finset ℕ}

theorem delta_size {m n u v : ℕ}
    (hm : m ≤ X^2) (hn : n ≤ X^2) (hu : u ≤ X^2) (hv : v ≤ X^2) :
    D u v m n ≤ X^8 := by
  have h1 : m*u^3 ≤ X^8 := (Nat.mul_le_mul hm (Nat.pow_le_pow_left hu 3)).trans_eq (by ring)
  have h2 : n*v^3 ≤ X^8 := (Nat.mul_le_mul hn (Nat.pow_le_pow_left hv 3)).trans_eq (by ring)
  rw [D,← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul]
  omega

theorem Linked.delta (F : Linked X H u s l m t S R)
    {g : ℕ} {p : Pair} (hp : p ∈ legSet S R g) {i j : ℕ} (hi : i ≤ X^2) (hj : j ≤ X^2) :
    D p.1 p.2 i j ≤ X^8 := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,h⟩ := mem_biUnion.mp (mem_filter.mp hr).1
  exact delta_size hi hj ((Nat.div_le_self _ _).trans (F.r_le hv (mem_product.mp h).1))
    ((Nat.div_le_self _ _).trans (F.r_le hv (mem_product.mp h).2))

theorem Linked.omega (F : Linked X H u s l m t S R) {L : ℝ}
    (hc : PreMoving.omegaCap X 2 0 L) {v r g : ℕ} (hv : v ∈ S) (hr : r ∈ R v) (hg : g ∣ r) :
    (4:ℝ)^(v*g).primeFactors.card ≤ L := by
  have h := F.home _ hv _ hr
  have h' : ((b t*v*r:ℕ):ℝ) ≤ (X:ℝ)^((2:ℝ)) := by
    rw [Real.rpow_two]
    exact_mod_cast h
  have hd : v*g ∣ b t*v*r := Nat.mul_dvd_mul (dvd_mul_left _ _) hg
  exact PreMoving.prime_cost hc (F.witness _ hv _ hr).facts.2.2.1 h' hd
    (by norm_num) (by norm_num [PreMoving.base])

#print axioms delta_size
#print axioms Linked.delta
#print axioms Linked.omega

end PrimeGap37.PreDiv
end

