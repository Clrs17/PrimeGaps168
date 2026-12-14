import Target168PreRowsObserve

/-! The two actual labels refine the complete residue coordinate in 80:1640.
No converse and no cardinality bound on fibres is used in this step. -/
noncomputable section
open Finset
namespace PrimeGap37.PreRegular
open PreRows
open PreHit (A z)
variable {g e p m : ℕ} {n : ℕ+ × ℕ+} {j : ∀ p : ℕ, (ZMod p)ˣ}
set_option maxHeartbeats 2000000

theorem seen_swap (a b : Sample g e) {ρ : Both n} (hs : Seen a b m n j ρ) :
    Seen b a m (n.2,n.1) j (ρ.2,ρ.1) := by
  refine ⟨hs.1.symm,hs.2.1.imp (fun h => h.symm) (fun h => h.symm),
    hs.2.2.1.trans (q_swap a b).symm,?_,hs.2.2.2.2.2,hs.2.2.2.2.1⟩
  rw [mul_comm]
  exact hs.2.2.2.1

theorem seen_left [Fact p.Prime] (a b c d : Sample g e) (hg : 0 < g) (he : 0 < e)
    {ρ : Both n} (ha : Seen a b m n j ρ) (hc : Seen c d m n j ρ)
    (hu : a.u.val = c.u.val) (hv : b.u.val = d.u.val) (ht : t a b = t c d)
    (hsgn : sign a = sign c) (hp : p ∣ m) (hA : p ∣ A a b) :
    ratio a b p = ratio c d p := by
  have heA : A a b = A c d := by simp only [A,PreHit.gamma,hu,hv]
  have heA' : A b a = A d c := by simp only [A,PreHit.gamma,hu,hv]
  obtain ⟨h1,h1'⟩ := physical_left a b hg he ha.1 ha.2.1 ha.2.2.2.1
    (ha.2.2.1 ▸ hp) hA ha.2.2.2.2.1
  obtain ⟨h2,h2'⟩ := physical_left c d hg he hc.1 hc.2.1 hc.2.2.2.1
    (hc.2.2.1 ▸ hp) (heA ▸ hA) hc.2.2.2.2.1
  apply mul_left_cancel₀ (Units.ne_zero (j p))
  rw [h1',h2',hu,heA',ht,hsgn]

theorem seen_dir (a b c d : Sample g e) (hg : 0 < g) (he : 0 < e)
    {ρ : Both n} (ha : Seen a b m n j ρ) (hc : Seen c d m n j ρ)
    (hu : a.u.val = c.u.val) (hv : b.u.val = d.u.val) (ht : t a b = t c d)
    (hsgn : sign a = sign c) (hsgn' : sign b = sign d) :
    readDir a b m = readDir c d m := by
  funext p
  have hp' := Nat.prime_of_mem_primeFactors p.property
  let _ : Fact p.val.Prime := ⟨hp'⟩
  have hp := Nat.dvd_of_mem_primeFactors p.property
  have hq : p.val ∣ A a b * A b a := by
    rw [← D_q a b,← ha.2.2.1]
    exact dvd_mul_of_dvd_right hp _
  change ratio a b p.val = ratio c d p.val
  rcases hp'.dvd_mul.mp hq with hl|hr
  · exact seen_left a b c d hg he ha hc hu hv ht hsgn hp hl
  · rw [← ratio_swap a b hg he ha.1 ha.2.1,← ratio_swap c d hg he hc.1 hc.2.1]
    exact seen_left b a d c hg he (seen_swap a b ha) (seen_swap c d hc) hv hu
      (by rw [show t b a = t a b from Nat.gcd_comm _ _,ht]
          exact Nat.gcd_comm _ _) hsgn' hp hr

instance dirFintype (m : ℕ) : Fintype (Dir m) := by
  letI : ∀ p : {p // p ∈ m.primeFactors}, Fintype (ZMod p.val) := fun p =>
    letI : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
    inferInstance
  unfold Dir
  infer_instance

theorem seen_refine {ι : Type*} (I : Finset ι) (a b : ι → Sample g e)
    (ρ : ι → Both n) (hg : 0 < g) (he : 0 < e)
    (hs : ∀ i ∈ I, Seen (a i) (b i) m n j (ρ i))
    (hfix : ∀ i ∈ I, ∀ k ∈ I,
      (a i).u.val = (a k).u.val ∧ (b i).u.val = (b k).u.val ∧
      t (a i) (b i) = t (a k) (b k) ∧ sign (a i) = sign (a k) ∧ sign (b i) = sign (b k)) :
    norm32 I ρ ≤ norm32 I (fun i => readDir (a i) (b i) m) := by
  apply norm32_refine
  intro i hi k hk hr
  obtain ⟨hu,hv,ht,hsgn,hsgn'⟩ := hfix i hi k hk
  exact seen_dir _ _ _ _ hg he (hs i hi) (hr.symm ▸ hs k hk) hu hv ht hsgn hsgn'

end PrimeGap37.PreRegular
end
