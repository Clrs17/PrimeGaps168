import Target168PreDirection
import Target168ExtSixthMeanInterface
/-! 80:1529 and 1668--1672. Enlarge the set of observed CRT keys in
the positive trace, before opening any row or column label. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreW
open PreHit PreRows
variable {g e N : ℕ} {ι : Type*}
set_option maxHeartbeats 1600000
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

def shared (I : Finset ι) (σ : ι → Sample g e) : Finset ℕ+ := I.image (fun i => (σ i).s)

theorem shared_count {V : ℝ} (I : Finset ι) (σ : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (hv : 0 < V)
    (hs : ∀ i ∈ I, ((σ i).s.val:ℝ) ≤ 2*V) :
    ((shared I σ).card:ℝ) ≤ 2*(V / es e g) := by
  have hd (s : ℕ+) (h : s ∈ shared I σ) : es e g ∣ s.val ∧ (s.val:ℝ) ≤ 2*V := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨es_dvd _ hg,hs i hi⟩
  have hp := es_pos he g
  refine le_trans (Nat.cast_le.mpr ?_) (seg_card (show 0 ≤ V / es e g by positivity))
  apply card_le_card_of_injOn (fun s => s.val / es e g)
  · intro s h
    refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd s.property (hd s h).1) hp,Nat.le_floor ?_⟩
    rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hp)]
    exact (by exact_mod_cast (Nat.div_mul_cancel (hd s h).1).le :
      ((s.val / es e g:ℕ):ℝ) * es e g ≤ (s.val:ℝ)).trans (hd s h).2
  · intro s h t k heq
    have h' := congrArg (fun n => n*es e g) heq
    simp only [Nat.div_mul_cancel (hd s h).1,Nat.div_mul_cancel (hd t k).1] at h'
    exact Subtype.ext h'

variable (G : ℕ+)
abbrev Pairs (s : ℕ+) := (ZMod (s.val*G.val))ˣ × (ZMod (s.val*G.val))ˣ

def code (s : ℕ+) (u : Pairs G s) : Key :=
  (s.val,(u.1 : ZMod (s.val*G.val)).val,(u.2 : ZMod (s.val*G.val)).val)

def allKeys (s : ℕ+) : Finset Key := univ.image (code G s)

theorem included (I : Finset ι) (σ : ι → Sample G.val e) (he : 0 < e) :
    keys I σ ⊆ (shared I σ).biUnion (allKeys G) := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  let a := σ i
  have hk := k_unit a G.property he
  let u := ZMod.unitOfCoprime (k a*a.u.val) (hk.mul_left a.coprimeU)
  let v := ZMod.unitOfCoprime (k a*a.v.val) (hk.mul_left a.coprimeV)
  refine mem_biUnion.mpr ⟨a.s,mem_image_of_mem _ hi,mem_image.mpr ⟨(u,v),mem_univ _,?_⟩⟩
  dsimp only [code,group,u,v]
  simp only [ZMod.coe_unitOfCoprime,ZMod.val_natCast,a]

def tr (L : Key → Mat N) (y : Key) := ExtSixthMean.sixthTrace (L y)
def mass (L : Key → Mat N) (s : ℕ+) : ℝ := ∑ t : Pairs G s, tr L (code G s t)

theorem enlarge (I : Finset ι) (σ : ι → Sample G.val e) (he : 0 < e) (L : Key → Mat N)
    {H V U : ℝ} (hv : 0 < V) (hu : 0 < U) :
    sixth I σ L H V U ≤ H^2/(V*U^2) * ∑ s ∈ shared I σ, mass G L s := by
  have ht (k : Key) : 0 ≤ tr L k := ExtSixthMean.sixthTrace_nonneg _
  have h1 (k : Key) : ExtVRows.sixthTrace (L k) H V U = H^2/(V*U^2) * tr L k := by
    rw [ExtVRows.sixthTrace,tr,ExtSixthMean.sixthTrace_eq_trace,pow_succ (L k * (L k).conjTranspose) 2,
      sq (L k * (L k).conjTranspose)]
  unfold sixth
  simp_rw [h1]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (included G I σ he) (fun k _ _ => ht k))
  have hd : Set.PairwiseDisjoint (↑(shared I σ) : Set ℕ+) (allKeys G) := by
    intro s _ t _ hst
    apply disjoint_left.mpr
    intro z hz ht
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    obtain ⟨v,_,heq⟩ := mem_image.mp ht
    exact hst (Subtype.ext (congrArg Prod.fst heq.symm))
  rw [sum_biUnion hd]
  exact sum_le_sum fun s _ => sum_image_le_of_nonneg (fun k _ => ht k)

#print axioms shared_count
#print axioms included
#print axioms enlarge
end PrimeGap37.PreW
end
