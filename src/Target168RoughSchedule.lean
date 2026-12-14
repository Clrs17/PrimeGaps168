import Target168PeriodFrontSAudit
import Target168RoughContinuous

/-! Physical schedule of target168_rough_base.md §3.  Relate all 18 sections to
    §§1--5 of target168_gateaudit.md, 10_preli.tex 119--192, and the actual
    period Cell of Target168PeriodFrontSAudit.  The active six-trace range
    ends at .534. -/
namespace PrimeGap37.RoughSchedule
open PeriodFront.SAudit
noncomputable section

abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
def grid : List Row :=
  [(524960,400000,100010,345000,268730),
   (526000,404350,107000,341500,266833),
   (527000,408350,113000,345500,265250),
   (528000,412350,119000,349500,263667),
   (529000,416380,125000,352000,262083),
   (529680,419650,129485,365000,260872),
   (530000,420450,128800,355600,261233),
   (530350,421840,128000,356500,261646),
   (530700,423260,127000,357740,262125),
   (531000,424480,126000,359000,262583),
   (531500,426650,125000,360600,263125),
   (532000,428660,123950,362400,263683),
   (532500,430570,122700,364000,264308),
   (533000,432580,121100,366000,265050),
   (534000,436620,118400,369500,266367),
   (535000,440620,115740,373000,267670),
   (536000,444600,113000,376800,269000),
   (537000,448580,110200,380000,270350)]
def ok (H a u I : ℝ) : Prop :=
  0.524960 ≤ H ∧ H ≤ 0.537 ∧ 0.4 ≤ a ∧ a ≤ 0.44858 ∧
  4*H-1.7+0.000160 ≤ a ∧
  0.5+7*(H-0.5)+0.0005 ≤ 2*I ∧ I < 0.5 ∧
  1-2*a < 1-a-I-0.00002 ∧ 1-a-I-0.00002 < 2*(1-2*a) ∧
  a/3 < 1-a-I-0.00002 ∧
  (H ≤ 0.52968 → a/2 < 1-a-I-0.00002 ∧
      (3*a-1)/2+0.000008 ≤ u ∧ 2*(1-2*a) > 0.208) ∧
  (0.53 ≤ H → H ≤ 0.534 → u ≤ 1-2*a)

def read (k : ℕ) : ℝ := k/1000000
def valid (r : Row) : Prop := ok (read r.1) (read r.2.1) (read r.2.2.1) (read r.2.2.2.1)
def project (r : Row) : ℕ × ℕ × ℕ := (r.1,r.2.2.1,r.2.2.2.2)

set_option maxHeartbeats 24000000 in
theorem valid_grid : ∀ r ∈ grid, valid r := by
  intro r hr
  simp only [grid,List.mem_cons,List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [valid,ok,read]

theorem active : ∀ r ∈ grid, r.1 ≤ 534000 → project r ∈ RoughContinuous.table := by
  decide

theorem sixth_shape (r : Row) (h : r ∈ grid) (hr : r.1 ≤ 534000) :
    RoughContinuous.Shape (read r.1) (read r.2.2.1) (read r.2.2.2.2) :=
  RoughContinuous.table_valid _ (active r h hr)

variable {H a u I t d l : ℝ}

/-- Type B1, including t=.500001 on the first micro-cells. -/
theorem lower (ho : ok H a u I)
    (hl : 0.499986 ≤ l) (hh : l ≤ 0.515) (ht : t ≤ max 0.500001 (l+0.000004))
    (hd : d ≤ (H-l)/3+0.000004) :
    34*(t-0.5)+14*d ≤ 0.615 ∧
    1.5+27*(t-0.5)+15*d+0.044 ≤ 5*(a-0.000007) := by
  obtain ⟨hH,hH',_,_,hA,_⟩ := ho
  rcases le_max_iff.mp ht with h | h <;> constructor <;> linarith

theorem smooth (ho : ok H a u I)
    (hl : 0.499986 ≤ l) (hh : l ≤ H) (ht : t ≤ max 0.500001 (l+0.000004))
    (hd : d ≤ (H-l)/3+0.000004) :
    a+t < 1 ∧ 0.25+7*(t-0.5)/2+2*d+0.00015 < I-0.00005 ∧ I < 0.5 := by
  obtain ⟨_,hH',_,ha',_,hI,hI',_⟩ := ho
  rcases le_max_iff.mp ht with h | h <;>
    exact ⟨by linarith,by linarith,hI'⟩

/-- Domain for the actual filters and for the support of a linear U-mask. -/
theorem filters (ho : ok H a u I) :
    0.089 < 1-2*a ∧ 0.208 < 3*(1-2*a) ∧
    H+0.000004+2*(1-2*a) < 1 ∧
    H+0.000004+a < 1 ∧ 1-a-(1-a-I-0.00002) > I := by
  obtain ⟨_,hH,ha,hA,_⟩ := ho
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem higher (ho : ok H a u I) {γ e f : ℝ} (dual : Bool)
    (hl : 0.515 ≤ l) (hu : l ≤ H) (hg : a-0.000007 ≤ γ) (hg' : γ ≤ 0.5)
    (hw : if dual then 0.46 ≤ γ else γ ≤ 0.46)
    (hd : 0 ≤ d) (he : d ≤ e) (hd' : d ≤ (H-l)/3+0.000004)
    (he' : e ≤ (H-l)/2+0.000004) (hf : f = H-l+0.000003) :
    Cell H l a γ d e f dual := by
  obtain ⟨hH,hH',ha,ha',hA,_⟩ := ho
  exact ⟨hH,by linarith,hl,hu,ha,by linarith,hA,hg,hg',hw,hd,he,hd',he',hf⟩

/-- The 12-line variant in the verified price calculation needs the simpler
    tricolour regime only. Its last three rows have no tricolour weight. -/
def shortGrid := ([0,2,3,4,5,7,8,9,10,15,16,17] : List ℕ).map (fun j => grid[j]!)

theorem short_range :
    ∀ r ∈ shortGrid, r.1 ≤ 534000 →
      r.1 ≤ 531500 ∧ r.2.1 ≤ 426650 ∧ 7*r.2.1 < 3000000 ∧ r.2.2.1 ≤ 129485 := by
  decide

#print axioms valid_grid
#print axioms active
#print axioms sixth_shape
#print axioms lower
#print axioms smooth
#print axioms filters
#print axioms higher
#print axioms short_range
end
end PrimeGap37.RoughSchedule
