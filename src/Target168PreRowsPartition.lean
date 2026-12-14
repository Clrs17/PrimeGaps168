import Target168PreRowsXPair
import Target168PreRowsRawNorm

/-! Exact nondegenerate complementary pair set of Target168PreSectors.
The extension of the product of outer moduli adds only empty fibres. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreRegular
open PreRows
variable {g e N : ℕ} {ι : Type*}
set_option maxHeartbeats 2500000

abbrev Ix (ι : Type*) := Σ _ : ι, ι
def regularSet (I : Finset ι) (σ : ι → Sample g e) : Finset (Ix ι) :=
  I.sigma fun i => (PreHit.apart I σ i).filter (fun k => ¬ PreHit.collinear (σ i) (σ k))

theorem mem_regular {I : Finset ι} {σ : ι → Sample g e} {i : Ix ι} :
    i ∈ regularSet I σ ↔ i.1 ∈ I ∧ i.2 ∈ I ∧ group (σ i.1) = group (σ i.2) ∧
      ¬ PreHit.sameSlope (σ i.1) (σ i.2) ∧ ¬ PreHit.collinear (σ i.1) (σ i.2) := by
  simp only [regularSet,mem_sigma,PreHit.apart,mem_filter,fiber]
  constructor
  · rintro ⟨h,⟨⟨h',h''⟩,h'''⟩,h4⟩
    exact ⟨h,h',h''.symm,h''',h4⟩
  · rintro ⟨h,h',h'',h''',h4⟩
    exact ⟨h,⟨⟨h',h''.symm⟩,h'''⟩,h4⟩

theorem inj_regular (I : Finset ι) (σ : ι → Sample g e) (hσ : Set.InjOn σ I) :
    Set.InjOn (fun i : Ix ι => (σ i.1,σ i.2)) (regularSet I σ) := by
  rintro ⟨a,b⟩ hi ⟨c,d⟩ hk he
  have h := mem_regular.mp hi
  have h' := mem_regular.mp hk
  have hac : a = c := hσ h.1 h'.1 (congrArg Prod.fst he)
  have hbd : b = d := hσ h.2.1 h'.2.1 (congrArg Prod.snd he)
  rw [hac,hbd]

def tag (σ : ι → Sample g e) (i : Ix ι) : Sector :=
  (t (σ i.1) (σ i.2),f (σ i.1),f (σ i.2))
def mods (σ : ι → Sample g e) (i : Ix ι) : ℕ+ × ℕ+ :=
  (modulus (σ i.1),modulus (σ i.2))

def sectors (I : Finset ι) (σ : ι → Sample g e) := (regularSet I σ).image (tag σ)
def block (I : Finset ι) (σ : ι → Sample g e) (d : Sector) :=
  (regularSet I σ).filter (fun i => tag σ i = d)
def cell (I : Finset ι) (σ : ι → Sample g e) (d : Sector) (n : ℕ+ × ℕ+) :=
  (block I σ d).filter (fun i => mods σ i = n)
def family (I : Finset ι) (σ : ι → Sample g e) (F : ℕ) :=
  (I.filter (fun i => f (σ i) = F)).image (fun i => modulus (σ i))
def left (I : Finset ι) (σ : ι → Sample g e) (d : Sector) := family I σ d.2.1
def right (I : Finset ι) (σ : ι → Sample g e) (d : Sector) := family I σ d.2.2

theorem mods_mem (I : Finset ι) (σ : ι → Sample g e) {d : Sector} {i : Ix ι}
    (hi : i ∈ block I σ d) : mods σ i ∈ left I σ d ×ˢ right I σ d := by
  obtain ⟨h,h'⟩ := mem_filter.mp hi
  have hs := mem_regular.mp h
  rw [← h']
  exact mem_product.mpr ⟨mem_image.mpr ⟨i.1,mem_filter.mpr ⟨hs.1,rfl⟩,rfl⟩,
    mem_image.mpr ⟨i.2,mem_filter.mpr ⟨hs.2.1,rfl⟩,rfl⟩⟩

def reindex {n : ℕ+} (ρ : UnitAt n) (r : ℕ+) : UnitAt r :=
  if h : n = r then h ▸ ρ else 1

theorem reindex_self {n : ℕ+} (ρ : UnitAt n) : reindex ρ n = ρ := by simp [reindex]

def params (σ : ι → Sample g e) (ρ : ∀ i, UnitAt (modulus (σ i)))
    (_d : Sector) (n : ℕ+ × ℕ+) (i : Ix ι) : Both n :=
  (reindex (ρ i.1) n.1,reindex (ρ i.2) n.2)

theorem point_pair (m : Fin N → ℕ) (hm : Function.Injective m) (σ : ι → Sample g e)
    (ρ : ∀ i, UnitAt (modulus (σ i))) {i : Ix ι} {d : Sector} {n : ℕ+ × ℕ+}
    (hd : tag σ i = d) (hn : mods σ i = n) :
    PreHit.pair (X m (σ i.1) (ρ i.1)) (X m (σ i.2) (ρ i.2)) =
      ‖innerPair (labels (interval m) d.2.1 d.2.2) n (params σ ρ d n i)‖^2 /
        ((d.2.1:ℝ)*d.2.2)^3 := by
  subst d n
  simp only [params,mods,reindex_self,tag,X]
  exact bare_pair m hm _ _ (modulus (σ i.1),modulus (σ i.2)) (ρ i.1,ρ i.2)

end PrimeGap37.PreRegular
end
