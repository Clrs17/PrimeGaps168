import Target168PreUXRemaining
import Target168PreUXMiddleRange
import Target168PreUXWordMap

/-! Common actual three-colour domain before opening any roughness.
P retains its ordered factorial. Q is exactly S=∅, including P=1.
All three X coordinates are still positive integers. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open RoughInner (wt mass)
open RoughLabel (a lam)
open GateAuditCenter (Test)
open ExtP (Three labelProd fineLabels)
variable {x R m j k d : ℕ} {T : Test}
abbrev TripleTag := Finset ℕ × Three

def triDomain (x m : ℕ) : Finset TripleTag :=
  (m.primeFactors.powerset ×ˢ Fintype.piFinset (fun _ : Fin 3 => Icc 2 m)).filter
    fun z => fineLabels x m z.1 ∧ labelProd z.1 * (∏ j, z.2 j) = m

def triPhi (T : Test) (x : ℕ) (X : Three) :=
  ∏ j, finePhi x (1-2*height T) (X j)

def pTriValue (T : Test) (x : ℕ) (z : TripleTag) :=
  if ∀ j, wt x (z.2 j) + mass x z.1 < 0.4 then
    pSlot T x z.1 z.2 / (Nat.factorial 3:ℝ) else 0

def qTriValue (k x : ℕ) (z : TripleTag) :=
  if z.1 = ∅ then qColour k x (z.2 0) (z.2 1) (z.2 2) else 0

def triValue (T : Test) (x : ℕ) (z : TripleTag) :=
  match T with
  | .single (k+1) => qTriValue (k+1) x z
  | _ => pTriValue T x z

def triSource (T : Test) (x m : ℕ) :=
  ∑ z ∈ triDomain x m, triPhi T x z.2 * triValue T x z

theorem tri_domain {z : TripleTag} (hz : z ∈ triDomain x m) :
    fineLabels x m z.1 ∧ labelProd z.1 * (∏ j, z.2 j) = m ∧
      ∀ j, z.2 j ∈ Icc 2 m := by
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hz
  exact ⟨h2,h3,Fintype.mem_piFinset.mp (mem_product.mp h1).2⟩

theorem domain_p (x m : ℕ) :
    pDomain x m =
      (triDomain x m).filter fun z => ∀ j, wt x (z.2 j) + mass x z.1 < 0.4 := by
  ext z
  rw [mem_filter,pDomain,mem_filter,triDomain,mem_filter]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h1,h2,h3⟩,fun j => (h4 j).2⟩
  rintro ⟨⟨h1,h2,h3⟩,h4⟩
  exact ⟨h1,h2,h3,fun j =>
    ⟨(mem_Icc.mp (Fintype.mem_piFinset.mp (mem_product.mp h1).2 j)).1,h4 j⟩⟩

theorem p_tri_source (T : Test) (x m : ℕ) :
    pThree T x m = ∑ z ∈ triDomain x m, (∏ j, pPhi x (z.2 j))*pTriValue T x z := by
  rw [pThree,domain_p,sum_filter,Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [pTriValue]
  split <;> simp [mul_div_assoc]

def qPairs (m : ℕ) := (m.divisors.sigma fun u => (m/u).divisors).filter
  fun p => 1 < p.1 ∧ 1 < p.2 ∧ 1 < m/p.1/p.2

def qLabel (m : ℕ) (p : Σ _ : ℕ, ℕ) : TripleTag :=
  (∅,![p.1,p.2,m/p.1/p.2])

theorem q_pairs (k x m : ℕ) :
    qThree k x m = ∑ p ∈ qPairs m, ExtQ.phi k x p.1 * ExtQ.phi k x p.2 *
      ExtQ.phi k x (m/p.1/p.2) * qColour k x p.1 p.2 (m/p.1/p.2) := by
  rw [qThree,triple,qPairs,sum_filter,sum_sigma]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : 1 < u ∧ 1 < v ∧ 1 < m/u/v
  · exact (ite_eq_left h).symm
  have hz : qColour k x u v (m/u/v) = 0 :=
    ite_eq_right (fun hh => h ⟨hh.1,hh.2.1,hh.2.2.1⟩)
  simp [hz,h]

theorem q_pair_bij (x m : ℕ) :
    Set.BijOn (qLabel m) (qPairs m : Set (Σ _ : ℕ, ℕ))
      (↑((triDomain x m).filter (fun z => z.1 = ∅)) : Set TripleTag) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨h,h1,h2,h3⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_sigma.mp h
    have hm := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2
    have hu' := (Nat.le_of_dvd hm (Nat.mem_divisors.mp hu).1)
    have hv' := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hv).2)
      (Nat.mem_divisors.mp hv).1).trans (Nat.div_le_self _ _)
    have hw' := (Nat.div_le_self (m/p.1) p.2).trans (Nat.div_le_self m p.1)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨by simp [qLabel],?_⟩,
      by simp [qLabel,fineLabels],?_⟩,rfl⟩
    · exact Fintype.mem_piFinset.mpr fun j => by
        fin_cases j
        · exact mem_Icc.mpr ⟨h1,hu'⟩
        · exact mem_Icc.mpr ⟨h2,hv'⟩
        exact mem_Icc.mpr ⟨h3,hw'⟩
    simpa [qLabel,labelProd,Fin.prod_univ_three] using triple_product hu hv
  · intro p _ q _ h
    have h1 : p.1 = q.1 := congrFun (congrArg Prod.snd h) 0
    have h2 : p.2 = q.2 := congrFun (congrArg Prod.snd h) 1
    exact Sigma.ext h1 (heq_of_eq h2)
  rintro ⟨S,X⟩ h
  obtain ⟨h,hS⟩ := mem_filter.mp h
  change S = ∅ at hS
  subst S
  obtain ⟨_,he,hX⟩ := tri_domain h
  change labelProd ∅ * (∏ j, X j) = m at he
  simp only [labelProd,prod_empty,one_mul,Fin.prod_univ_three] at he
  have h1 : 1 < X 0 := (mem_Icc.mp (hX 0)).1
  have h2 : 1 < X 1 := (mem_Icc.mp (hX 1)).1
  have h3 : 1 < X 2 := (mem_Icc.mp (hX 2)).1
  have h4 : 0 < X 0 := by omega
  have h5 : 0 < X 1 := by omega
  have h6 : 0 < X 2 := by omega
  have hm : m = X 0 * (X 1*X 2) := by rw [←he,mul_assoc]
  have hq : m/X 0 = X 1*X 2 := by rw [hm,Nat.mul_div_cancel_left _ h4]
  have hr : m/X 0/X 1 = X 2 := by rw [hq,Nat.mul_div_cancel_left _ h5]
  refine ⟨⟨X 0,X 1⟩,?_,?_⟩
  · exact mem_filter.mpr ⟨mem_sigma.mpr ⟨Nat.mem_divisors.mpr
      ⟨by rw [hm]; exact dvd_mul_right _ _,by rw [hm]; positivity⟩,
      Nat.mem_divisors.mpr ⟨by rw [hq]; exact dvd_mul_right _ _,by rw [hq]; positivity⟩⟩,
      h1,h2,hr.symm ▸ h3⟩
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  fin_cases j
  · rfl
  · rfl
  exact hr

theorem q_tri_source (k x m : ℕ) :
    qThree k x m =
      ∑ z ∈ triDomain x m, (∏ j, ExtQ.phi k x (z.2 j))*qTriValue k x z := by
  have he : (∑ z ∈ triDomain x m, (∏ j, ExtQ.phi k x (z.2 j))*qTriValue k x z) =
      ∑ z ∈ (triDomain x m).filter (fun z => z.1 = ∅),
        (∏ j, ExtQ.phi k x (z.2 j))*qColour k x (z.2 0) (z.2 1) (z.2 2) := by
    simp only [qTriValue,sum_filter,mul_ite,mul_zero]
  rw [q_pairs,he]
  refine sum_nbij' (qLabel m) (fun z => ⟨z.2 0,z.2 1⟩)
    (fun _ h => (q_pair_bij x m).1 h) ?_ (fun _ _ => rfl) ?_ ?_
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := (q_pair_bij x m).2.2 hz
    exact hp
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := (q_pair_bij x m).2.2 hz
    rfl
  intro p _
  simp [qLabel,Fin.prod_univ_three]

theorem tri_source_eq (T : Test) (x m : ℕ) :
    triSource T x m =
      match T with
      | .single (k+1) => qThree (k+1) x m
      | _ => pThree T x m := by
  have hp (A : Test) (hh : height A = 0.4)
      (ht : ∀ z, triValue A x z = pTriValue A x z) :
      triSource A x m = pThree A x m := by
    rw [p_tri_source,triSource]
    simp only [triPhi,hh,ht,show (1:ℝ)-2*0.4=0.2 by norm_num]
    simp [finePhi,pPhi,ExtP.Phi]
  cases T with
  | inner => exact hp _ rfl (fun _ => rfl)
  | last => exact hp _ rfl (fun _ => rfl)
  | single r =>
    cases r with
    | zero => exact hp _ rfl (fun _ => rfl)
    | succ r => exact (q_tri_source (r+1) x m).symm

#print axioms domain_p
#print axioms p_tri_source
#print axioms q_pairs
#print axioms q_pair_bij
#print axioms q_tri_source
#print axioms tri_source_eq
end PrimeGap37.PreUX
