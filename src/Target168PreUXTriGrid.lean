import Target168PreUXTriActive

/-! Reconstruct the coarse blocks of the original S and the three
complete colours. The shifted window is tested on their actual product.
A positive S-label must occur on the original coarse key at some point
of the window. No axiom of independence between S and the axes is used. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open ExtP (Three labelProd)
open PreThree (shortSet parts short_pos)
set_option maxHeartbeats 1200000
variable {x A R m n u v w j k : ℕ} {T : Test} {z : TripleTag} {i : Owner} {s : TriKey}
variable {S : Finset ℕ} {X : Three} {b c : Fin 3}

def seedPool (i : Owner) (x A : ℕ) (s : TriKey) :=
  ((ExtY.interval i x).biUnion fun n => coreTags x A n s).image Prod.fst

def rawTriple (S : Finset ℕ) (u v w : ℕ) : TripleTag := (S,![u,v,w])

def strongSlab (A x b : ℕ) := (slab A x b).filter fun n => 1 < n

def tagJoint (A x : ℕ) (s : TriKey) (b c : Fin 3) : ℝ :=
  (lo (slab A x s.1.2):ℝ) * max (lo (slab A x (s.2 b)):ℝ) (lo (slab A x (s.2 c)))

theorem tagJoint_eq (hz : z ∈ coreTags x A m s) (b c : Fin 3) :
    tagJoint A x s b c = anchor A x (labelProd z.1) (z.2 b) (z.2 c) := by
  rw [←(mem_filter.mp hz).2]
  rfl

theorem core_seed (hm : m ∈ ExtY.interval i x) (hz : z ∈ coreTags x A m s) :
    z.1 ∈ seedPool i x A s :=
  mem_image.mpr ⟨z,mem_biUnion.mpr ⟨m,hm,hz⟩,rfl⟩

theorem seed_info (h : S ∈ seedPool i x A s) :
    (∀ p ∈ S, p.Prime) ∧ (S.card, fineWord A S, bin A (labelProd S)) =
      (s.1.1.1,s.1.1.2,s.1.2) ∧
    ∀ m : ℕ, 0 < m → labelProd S ∣ m → ExtP.fineLabels x m S := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨n,_,h⟩ := mem_biUnion.mp hz
  have hf := (tri_domain (mem_filter.mp h).1).1
  refine ⟨fun _ hp => Nat.prime_of_mem_primeFactors (hf.1 hp),?_,
    fun m hm hd => ⟨?_,hf.2⟩⟩
  · rw [←(mem_filter.mp h).2]
    rfl
  rw [←ExtP.labelProd_factors hf.1]
  exact Nat.primeFactors_mono hd hm.ne'

theorem core_strong (hu : m ≤ 2*x) (hz : z ∈ coreTags x A m s) (b : Fin 3) :
    z.2 b ∈ strongSlab A x (s.2 b) := by
  have hd := (mem_filter.mp hz).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨tri_pos hd b,
    (mem_Icc.mp ((tri_domain hd).2.2 b)).2.trans hu⟩,?_⟩,tri_unit hd b⟩
  rw [←(mem_filter.mp hz).2]
  rfl

theorem trip_prod (hz : z ∈ coreTags x A m s) :
    labelProd z.1*(z.2 0*z.2 1*z.2 2) = m := by
  simpa only [Fin.prod_univ_three,mul_assoc] using (tri_domain (mem_filter.mp hz).1).2.1

theorem core_make (hm : 0 < m) (hs : S ∈ seedPool i x A s)
    (hu : u ∈ strongSlab A x (s.2 0)) (hv : v ∈ strongSlab A x (s.2 1))
    (hw : w ∈ strongSlab A x (s.2 2)) (he : labelProd S*(u*v*w) = m) :
    rawTriple S u v w ∈ coreTags x A m s := by
  have hd : labelProd S ∣ m := ⟨_,he.symm⟩
  obtain ⟨_,hh,hf⟩ := seed_info hs
  have hg := hf m hm hd
  have hunit (i : Fin 3) : 1 < (rawTriple S u v w).2 i := by
    fin_cases i
    · exact (mem_filter.mp hu).2
    · exact (mem_filter.mp hv).2
    exact (mem_filter.mp hw).2
  have hprod : labelProd S * (∏ i, (rawTriple S u v w).2 i) = m := by
    simpa [Fin.prod_univ_three,rawTriple,mul_assoc] using he
  have hsize (i : Fin 3) : (rawTriple S u v w).2 i ∈ Icc 2 m := by
    refine mem_Icc.mpr ⟨hunit i,Nat.le_of_dvd hm ?_⟩
    rw [←hprod]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ _)) _
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_powerset.mpr hg.1,Fintype.mem_piFinset.mpr hsize⟩,hg,hprod⟩,Prod.ext ?_ ?_⟩
  · exact congrArg (fun t : ℕ × List ℕ × ℕ => ((⟨t.1,t.2.1⟩ : Σ _ : ℕ, List ℕ),t.2.2)) hh
  funext b
  fin_cases b
  · exact (mem_filter.mp (mem_filter.mp hu).1).2
  · exact (mem_filter.mp (mem_filter.mp hv).1).2
  exact (mem_filter.mp (mem_filter.mp hw).1).2

theorem raw_eta (z : TripleTag) :
    rawTriple z.1 (z.2 0) (z.2 1) (z.2 2) = z := by
  refine Prod.ext rfl ?_
  funext b
  fin_cases b <;> rfl

#print axioms tagJoint_eq
#print axioms seed_info
#print axioms core_strong
#print axioms core_make
#print axioms raw_eta
end PrimeGap37.PreUX

namespace PrimeGap37.PreUX
open Helmert.Box (Owner)
open ExtP (labelProd)
variable {x A m : ℕ} {i : Owner} {s : TriKey}

theorem core_sum (s : TriKey) (A : ℕ) (hx : 168 ≤ x) (hm : m ∈ ExtY.interval i x)
    (f : TripleTag → ℝ) :
    (∑ z ∈ coreTags x A m s, f z) =
    ∑ S ∈ seedPool i x A s, ∑ u ∈ strongSlab A x (s.2 0),
    ∑ v ∈ strongSlab A x (s.2 1), ∑ w ∈ strongSlab A x (s.2 2),
    if labelProd S*(u*v*w) = m then f (rawTriple S u v w) else 0 := by
  have h0 := window_bounds hm hx
  let D := seedPool i x A s ×ˢ strongSlab A x (s.2 0) ×ˢ
    strongSlab A x (s.2 1) ×ˢ strongSlab A x (s.2 2)
  let g (z : Finset ℕ × ℕ × ℕ × ℕ) := rawTriple z.1 z.2.1 z.2.2.1 z.2.2.2
  let J := D.filter fun y => labelProd y.1*(y.2.1*y.2.2.1*y.2.2.2) = m
  have he : ∑ z ∈ coreTags x A m s, f z = ∑ y ∈ J, f (g y) := by
    symm
    refine sum_bij (fun y _ => g y) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨S,u,v,w⟩ h
      simp only [J,D,mem_filter,mem_product] at h
      exact core_make (by omega) h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2
    · rintro ⟨S,u,v,w⟩ _ ⟨S',u',v',w'⟩ _ h
      have hs : S = S' := congrArg Prod.fst h
      have hu : u = u' := congrFun (congrArg Prod.snd h) 0
      have hv : v = v' := congrFun (congrArg Prod.snd h) 1
      have hw : w = w' := congrFun (congrArg Prod.snd h) 2
      rw [hs,hu,hv,hw]
    intro z hz
    refine ⟨(z.1,z.2 0,z.2 1,z.2 2),mem_filter.mpr
      ⟨mem_product.mpr ⟨core_seed hm hz,mem_product.mpr ⟨core_strong h0.2 hz 0,
        mem_product.mpr ⟨core_strong h0.2 hz 1,core_strong h0.2 hz 2⟩⟩⟩,
        trip_prod hz⟩,raw_eta z⟩
  rw [he]
  simp only [J,D,sum_filter,sum_product,g]

#print axioms core_sum
end PrimeGap37.PreUX
