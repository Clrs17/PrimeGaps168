import Target168PreSFreq

/-! Bilinear §6. Recover each projected fibre of the actual finite code
before retaining all the allowed classes, including empty ones.
Source recovered from the preserved private module's declarations. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

variable {α β : Type*}

def heads (T : Finset (α × β)) := T.image Prod.fst
def fibre (T : Finset (α × β)) (a : α) := (T.filter fun u => u.1=a).image Prod.snd

theorem in_fibre {T : Finset (α × β)} {a : α} {b : β} : b ∈ fibre T a ↔ (a,b) ∈ T := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp h
    obtain ⟨ht,hx⟩ := mem_filter.mp hm
    change x = a at hx
    change y = b at he
    subst x y
    exact ht
  exact fun h => mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem in_heads {T : Finset (α × β)} {a : α} : a ∈ heads T ↔ (fibre T a).Nonempty := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,ht,hx⟩ := mem_image.mp h
    change x = a at hx
    subst x
    exact ⟨y,in_fibre.mpr ht⟩
  rintro ⟨b,hb⟩
  exact mem_image.mpr ⟨(a,b),in_fibre.mp hb,rfl⟩

theorem sum_slices (T : Finset (α × β)) (X : Finset α)
    (h : ∀ u ∈ T, u.1 ∈ X) (f : α × β → ℂ) :
    ∑ u ∈ T, f u = ∑ a ∈ X, ∑ b ∈ fibre T a, f (a,b) := by
  rw [←sum_fiberwise_of_maps_to (show ∀ u ∈ T, Prod.fst u ∈ X from h)]
  refine sum_congr rfl fun a _ => ?_
  symm
  rw [fibre,sum_image]
  · refine sum_congr rfl fun u hu => ?_
    rw [←(mem_filter.mp hu).2]
  intro u hu v hv he
  exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) he

theorem sum_heads (T : Finset (α × β)) (f : α × β → ℂ) :
    ∑ u ∈ T, f u = ∑ a ∈ (heads T).attach, ∑ b ∈ fibre T a.val, f (a.val,b) := by
  rw [sum_slices T (heads T) (fun u hu => mem_image_of_mem _ hu)]
  exact (sum_attach (heads T) (fun a => ∑ b ∈ fibre T a, f (a,b))).symm

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} {χ : Palette G} {dual : Bool}

structure Grid (a : Assigned p S V G dual o) (χ : Palette G) (i j : ℕ) (ℓ : ℤ) where
  D : Member → ℕ
  pick : ℕ → ℕ
  choice : Choice S D p.D pick
  hi : i.Coprime G
  h : ExactH p
  dy : Dyadic p
  φ : ℝ → ℝ
  C : ℝ
  l : ℝ
  hl : 0 < l
  hs : Function.support φ ⊆ Set.Icc l (C+1)
  he : ∀ t, p.χ t = (φ t:ℂ)
  hf : HasCompactSupport (⇑p.χ)

namespace Grid
variable {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (L : PacketIndex) (w : ℕ × ℕ) (k : Key) (r b : ℕ)

def points := coded S χ dual V o g.pick i j ℓ
def columns := fibre g.points L
def masks := fibre (g.columns L) w
def exteriors := fibre (g.masks L w) k
def classes := fibre (g.exteriors L w k) r
def variableD := fibre (g.classes L w k r) b

theorem member {d : ℕ} :
    d ∈ g.variableD L w k r b ↔ (L,w,k,r,b,d) ∈ g.points := by
  simp only [variableD,classes,exteriors,masks,columns,in_fibre]

def point {d : ℕ} (hd : d ∈ g.variableD L w k r b) :=
  matched a g.choice g.hi ((g.member L w k r b).mp hd)

theorem class_range : ∀ x ∈ g.classes L w k r, x.1 ∈ range (p.c*k.2) :=
  fun x hx => (g.point L w k r x.1 (d:=x.2) (in_fibre.mpr hx)).class_range

def group (hr : r ∈ heads (g.exteriors L w k)) :
    Group a χ r L.1.1 L.1.2 w.1 w.2 k.1.1 k.1.2 k.2 b :=
  let v := (in_heads.mp hr).choose
  have hv : v ∈ g.classes L w k r := (in_heads.mp hr).choose_spec
  let u := g.point L w k r v.1 (in_fibre.mpr hv)
  { anchor := v.2
    base := u.row
    h₁ := u.h₁
    h₂ := u.h₂
    hdiv := u.hdiv
    he := u.he
    U := g.variableD L w k r b
    congr := fun _ hd => (g.point L w k r b hd).congr
    row := fun _ hd => (g.point L w k r b hd).row }

theorem support (hr : r ∈ heads (g.exteriors L w k)) :
    (g.group L w k r b hr).U = g.variableD L w k r b := rfl

end Grid
#print axioms in_fibre
#print axioms in_heads
#print axioms sum_slices
#print axioms sum_heads
#print axioms Grid.member
#print axioms Grid.class_range
#print axioms Grid.support
end PrimeGap37.PreS
end
