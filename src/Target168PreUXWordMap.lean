import Target168PreUXWordSW
import Target168PreUXDelta

/-! Compare physical squarefree slots by extending a partial
matching through their ordered words. Distinct slots may share a bin. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
variable {x R m n p b d g : ℕ} {l : List ℕ} {U : Finset ℕ}

theorem run_head (h : rundown x R (b::l) m ≠ 0) :
    ∃ p ∈ m.primeFactors, bin R p = b ∧ rundown x R l (m/p) ≠ 0 := by
  have hm := (run_live h).1
  rw [rundown,attachP,←sum_filter] at h
  obtain ⟨p,hp,hp'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨h2,hd,hm.ne'⟩,
    (mem_filter.mp (mem_filter.mp h1).1).2,hp'⟩

theorem remap {A : Finset ℕ} {e f : ℕ ↪ ℕ} (h : ∀ v ∈ A, e v = f v) :
    A.map e = A.map f := by
  rw [map_eq_image,map_eq_image]
  exact image_congr h

theorem extend_run (hs : Squarefree m) (ht : Squarefree n)
    (hm : rundown x R l m ≠ 0) (hn : rundown x R l n ≠ 0)
    (U : Finset ℕ) (f : ℕ ↪ ℕ) (ha : Disjoint U m.primeFactors)
    (hb : Disjoint (U.map f) n.primeFactors) :
    ∃ e : ℕ ↪ ℕ, (∀ v ∈ U, e v = f v) ∧ m.primeFactors.map e = n.primeFactors ∧
      ∀ v ∈ m.primeFactors, bin R (e v) = bin R v := by
  induction l generalizing m n with
  | nil =>
    have he : m = 1 := Classical.byContradiction fun h => hm (by simp [rundown,h])
    have he' : n = 1 := Classical.byContradiction fun h => hn (by simp [rundown,h])
    exact ⟨f,fun _ _ => rfl,by simp [he,he'],by simp [he]⟩
  | cons b l ih =>
    obtain ⟨p,hp,hbp,hm'⟩ := run_head hm
    obtain ⟨q,hq,hbq,hn'⟩ := run_head hn
    have hM := erase_prime hs hp
    have hN := erase_prime ht hq
    obtain ⟨g,hg,hg',hg''⟩ := ih
      (sq_div hs (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hp).2.1))
      (sq_div ht (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hq).2.1))
      hm' hn' (by rw [hM]; exact ha.mono_right (erase_subset _ _))
      (by rw [hN]; exact hb.mono_right (erase_subset _ _))
    rw [hM,hN] at hg'
    rw [hM] at hg''
    let e := g.trans (Equiv.swap (g p) q).toEmbedding
    have hep : e p = q := Equiv.swap_apply_left _ _
    have hfix (v : ℕ) (h1 : v ≠ p) (h2 : g v ≠ q) : e v = g v :=
      Equiv.swap_apply_of_ne_of_ne (fun hh => h1 (g.injective hh)) h2
    have he (v : ℕ) (hv : v ∈ m.primeFactors.erase p) : e v = g v := by
      apply hfix v (mem_erase.mp hv).1
      have he' : g v ∈ n.primeFactors.erase q := hg' ▸ mem_map.mpr ⟨v,hv,rfl⟩
      exact (mem_erase.mp he').1
    refine ⟨e,?_,?_,?_⟩
    · intro v hv
      have h1 : v ≠ p := fun he => disjoint_left.mp ha hv (he.symm ▸ hp)
      have h2 : g v ≠ q := fun he => disjoint_left.mp hb (mem_map.mpr
        ⟨v,hv,(hg v hv).symm.trans he⟩) hq
      exact (hfix _ h1 h2).trans (hg v hv)
    · calc
        _ = (insert p (m.primeFactors.erase p)).map e := by rw [insert_erase hp]
        _ = _ := by rw [Finset.map_insert,hep,remap he,hg',insert_erase hq]
    intro v hv
    by_cases heq : v=p
    · rw [heq,hep,hbq,hbp]
    have hve := mem_erase.mpr ⟨heq,hv⟩
    rw [he v hve]
    exact hg'' _ hve

theorem joint_words {r : List ℕ} (hs : Squarefree m) (ht : Squarefree n)
    (hd : d ∈ m.divisors) (hg : g ∈ n.divisors)
    (ha : normRun x R l d ≠ 0) (hb : normRun x R l g ≠ 0)
    (hc : normRun x R r (m/d) ≠ 0) (he : normRun x R r (n/g) ≠ 0) :
    ∃ e : ℕ ↪ ℕ, d.primeFactors.map e = g.primeFactors ∧
      (m/d).primeFactors.map e = (n/g).primeFactors ∧
      m.primeFactors.map e = n.primeFactors ∧ ∀ v ∈ m.primeFactors, bin R (e v) = bin R v := by
  have hd' := (Nat.mem_divisors.mp hd).1
  have hg' := (Nat.mem_divisors.mp hg).1
  have strip (k : ℕ) (s : List ℕ) (h : normRun x R s k ≠ 0) : rundown x R s k ≠ 0 :=
    fun hz => h (by rw [normRun,hz,zero_div])
  obtain ⟨f,_,hf,hf'⟩ := extend_run (sq_div hs hd') (sq_div ht hg') (strip _ _ ha)
    (strip _ _ hb) ∅ (Function.Embedding.refl ℕ) (by simp) (by simp)
  have h1 : Squarefree (d*(m/d)) := by rwa [Nat.mul_div_cancel' hd']
  have h2 : Squarefree (g*(n/g)) := by rwa [Nat.mul_div_cancel' hg']
  obtain ⟨e,he',hQ,hQ'⟩ := extend_run (sq_div hs (Nat.div_dvd_of_dvd hd'))
    (sq_div ht (Nat.div_dvd_of_dvd hg')) (strip _ _ hc) (strip _ _ he)
    d.primeFactors f (Nat.coprime_of_squarefree_mul h1).disjoint_primeFactors
    (by rw [hf]; exact (Nat.coprime_of_squarefree_mul h2).disjoint_primeFactors)
  have hD := (remap he').trans hf
  refine ⟨e,hD,hQ,?_,?_⟩
  · rw [←complement_set hd,Finset.map_union,hD,hQ,complement_set hg]
  intro v hv
  rw [←complement_set hd,mem_union] at hv
  rcases hv with hv|hv
  · rw [he' v hv]; exact hf' v hv
  exact hQ' v hv

#print axioms run_head
#print axioms extend_run
#print axioms joint_words
end PrimeGap37.PreUX
