import Target168PreUXTriGates
import Target168PreThreeProduct
/-! The coarse keys have a true original witness off every hard face.
Consequently the full colour gates hold throughout the key, including
after squarefree and all three Phi tests have been expanded away. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open ExtP (Three labelProd)
open RoughInner (wt mass)
open RoughLabel (a)
open PreThree (unhit3)
set_option maxHeartbeats 1200000
variable {x R m n j k : ℕ} {T : Test} {z w : TripleTag} {i : Owner} {s : TriKey}

def coreTags (x R m : ℕ) (s : TriKey) :=
  (triDomain x m).filter fun z => triKey R z = s

def colourGuard (T : Test) (x : ℕ) (z : TripleTag) : Prop :=
  match T with
  | .single (k+1) => z.1 = ∅ ∧ qColour (k+1) x (z.2 0) (z.2 1) (z.2 2) ≠ 0
  | _ => height T = 0.4

theorem core_top (h15 : 15 ≤ k+1) (hk : k+1 < 18) (x m : ℕ) :
    triCore (.single (k+1)) x m = 0 := by
  rw [triCore,tri_source_eq]
  split
  next h =>
    change qThree (k+1) x m = 0
    rw [q_three h,RoughLabel.no_three h15 hk,mul_zero]
  rfl

theorem colour_bound (hl : ExtY.Legal T j k) (hx : 1 < x) (hR : 44 ≤ R)
    (hs : s ∈ activeTriples T i x R) (hz : z ∈ coreTags x R m s) :
    colourGuard T x z ∧ ∀ b : Fin 3, (labelProd z.1:ℝ)*z.2 b < (x:ℝ)^height T := by
  obtain ⟨w,n,⟨_,_,hw,_⟩,he,hn,hg,_⟩ := occupied_witness (mem_filter.mp hs).2
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  have hkey := he.trans hz'.symm
  have hp (A : Test) (hh : pTriValue A x w ≠ 0) (b : Fin 3) :
      (labelProd z.1:ℝ)*z.2 b < (x:ℝ)^(0.4:ℝ) := by
    have ha : ∀ c, wt x (w.2 c)+mass x w.1 < 0.4 :=
      Classical.byContradiction fun h => hh (ite_eq_right h)
    have ht := (tri_pair_gate hx hR hg hw hz hkey b).mp (ha b)
    rw [mass_pair hz] at ht
    rw [←Nat.cast_mul]
    exact (Real.logb_lt_iff_lt_rpow (by exact_mod_cast hx : (1:ℝ) < x)
      (Nat.cast_pos.mpr (Nat.mul_pos (ExtP.labelProd_pos (tri_domain hz).1.1) (tri_pos hz b)))).mp ht
  cases T with
  | inner a b => exact ⟨rfl,hp (.inner a b) hn⟩
  | last a => exact ⟨rfl,hp (.last a) hn⟩
  | single l => cases l with
    | zero => exact ⟨rfl,hp (.single 0) hn⟩
    | succ l =>
      have hh : qTriValue (l+1) x z ≠ 0 := (q_same hl.2.2.2.1 hx hR hg hw hz hkey) ▸
        (show qTriValue (l+1) x w ≠ 0 from hn)
      have h0 : z.1 = ∅ := Classical.byContradiction fun h => hh (ite_eq_right h)
      rw [qTriValue,ite_eq_left h0] at hh
      refine ⟨⟨h0,hh⟩,fun b => ?_⟩
      have hg' : wt x (z.2 b) < a (l+1) := by
        unfold qColour at hh
        split at hh
        next h =>
          fin_cases b
          · exact h.2.2.2.1
          · exact h.2.2.2.2.1
          exact h.2.2.2.2.2.1
        exact (hh rfl).elim
      rw [h0,show labelProd ∅ = 1 by simp [ExtP.labelProd]]
      exact q_gate hx (tri_pos hz b) hg'

theorem active_geometry (hl : ExtY.Legal T j k) (hx : 168 ≤ x) (hR : 44 ≤ R)
    (hs : s ∈ activeTriples T i x R) (hm : m ∈ ExtY.interval i x) (hz : z ∈ coreTags x R m s) :
    labelProd z.1 ∈ Icc 1 (2*x) ∧ (∀ b : Fin 3, z.2 b ∈ Icc 1 (2*x)) ∧
    labelProd z.1 * (z.2 0*z.2 1*z.2 2) = m ∧ x ≤ m ∧ m ≤ 2*x ∧
    colourGuard T x z ∧ ∀ b : Fin 3, (labelProd z.1:ℝ)*z.2 b < (x:ℝ)^height T := by
  have hd := (mem_filter.mp hz).1
  obtain ⟨hF,he,hX⟩ := tri_domain hd
  obtain ⟨h1,h2⟩ := window_bounds hm hx
  have hp : labelProd z.1 ∣ m := he ▸ dvd_mul_right _ _
  refine ⟨mem_Icc.mpr ⟨ExtP.labelProd_pos hF.1,(Nat.le_of_dvd (by omega) hp).trans h2⟩,
    fun b => mem_Icc.mpr ⟨tri_pos hd b,(mem_Icc.mp (hX b)).2.trans h2⟩,?_,h1,h2,
    colour_bound hl (by omega) hR hs hz⟩
  simpa only [Fin.prod_univ_three,mul_assoc] using he

def firstHits (x R P : ℕ) (a l : ℝ) (u v w : ℕ) :=
  let J₁ := anchor R x P v w
  let J₂ := anchor R x P u w
  let J₃ := anchor R x P u v
  crossed x a l J₁ u * finePhi x l v * finePhi x l w +
  unhit x a l J₁ u * crossed x a l J₂ v * finePhi x l w +
  unhit x a l J₁ u * unhit x a l J₂ v * crossed x a l J₃ w

def triLine (f : ℕ → ℕ → ℕ → ℝ → ℝ → ℕ → ℕ → ℕ → ℝ)
    (T : Test) (i : Owner) (x R : ℕ) (s : TriKey) (m : ℕ) :=
  ∑ z ∈ coreTags x R m s, triCoeff T i x R s *
    f x R (labelProd z.1) (height T) (1-2*height T) (z.2 0) (z.2 1) (z.2 2)

def hitColumn := triLine firstHits
def unhitColumn := triLine unhit3

theorem coarse_columns (hl : ExtY.Legal T j k) (i : Owner) :
    ∀ᶠ x : ℕ in atTop, ∀ R : ℕ, 44 ≤ R → ∀ m ∈ ExtY.interval i x,
    coarseTriple T i x R m = (∑ s ∈ activeTriples T i x R, hitColumn T i x R s m) +
      ∑ s ∈ activeTriples T i x R, unhitColumn T i x R s m := by
  filter_upwards [occupied_keys hl i,eventually_ge_atTop 168] with x ho hx
  intro R hR m hm
  let f (z : TripleTag) := triPhi T x z.2 * triCoeff T i x R (triKey R z)
  have hf : ∑ z ∈ triDomain x m, f z = ∑ s ∈ activeTriples T i x R,
      ∑ z ∈ coreTags x R m s, f z := by
    simp only [coreTags,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : triKey R z ∈ activeTriples T i x R
    · simp [h]
    have hn : ¬occupied T i x R (triKey R z) := fun ht => h (ho R _ ht)
    simp [f,triCoeff,hn]
  unfold coarseTriple
  rw [hf,←sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  unfold hitColumn unhitColumn triLine
  rw [←sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hp,hu,_,_,_,_,hg⟩ := active_geometry hl hx hR hs hm hz
  change triPhi T x z.2 * triCoeff T i x R (triKey R z) = _
  rw [triPhi,Fin.prod_univ_three,(mem_filter.mp hz).2,
    opened_exact (by omega : 1 < x) R hp (hu 0) (hu 1) (hu 2) (hg 0) (hg 1) (hg 2),
    mul_comm,←mul_add]
  rfl

#print axioms core_top
#print axioms colour_bound
#print axioms active_geometry
#print axioms coarse_columns
end PrimeGap37.PreUX
