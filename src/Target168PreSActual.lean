import Target168PreSFull
import Target168PreSLabels

/-! Bilinear §4: bring the exact cells, pin and column of the original
Outer square into the hypotheses of (11). The V₁ factor is 1 in the
single-leg case. No independent representation count for w. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Outer PeriodFront.Bilinear

variable (p : Scales drift)
structure Assigned (S : Finset Member) (V : Member → ℕ) (G : ℕ)
    (dual : Bool) (o : Label) where
  held : Held V S G
  c : p.c = o.1
  intersection : p.a = (o.2.1:ℝ)*o.2.2
  V₀ : ℝ
  pos : 0 < V₀
  product : p.V = (if dual then V₀ else 1) * V₀
  q : ∀ m ∈ S, p.Q ≤ m.1 ∧ (m.1:ℝ) ≤ 2*p.Q
  r : ∀ m ∈ S, p.R ≤ m.2 ∧ (m.2:ℝ) ≤ 2*p.R
  v : ∀ m ∈ S, V₀ ≤ V m ∧ (V m:ℝ) ≤ 2*V₀

variable {p} {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool}
    {o y : Label} {χ : Palette G} {t t' : Entry}
    (a : Assigned p S V G dual o)

def Assigned.V₁ := if dual then a.V₀ else 1
def Assigned.B₁ := 2*p.Q*o.2.1/(p.c*a.V₁)
def Assigned.B₂ := 2*p.Q*o.2.2/(p.c*a.V₀)

include a

theorem Assigned.V₁pos : 0 < a.V₁ := by
  unfold Assigned.V₁
  split <;> first | exact a.pos | norm_num

theorem Assigned.product_box :
    a.B₁*a.B₂ = 4*(p.Q/p.c)^2/p.Vp := by
  have hc := p.hc
  have h₁ := a.V₁pos
  have h₂ := a.pos
  have hprod : p.V = a.V₁*a.V₀ := a.product
  unfold Assigned.B₁ Assigned.B₂ Scales.Vp
  rw [hprod,div_div_eq_mul_div,a.intersection]
  field_simp
  ring

theorem Assigned.restore (ht : t ∈ cells S χ dual V o y) :
    t.1.1 = p.c*(y.2.1*v₁ dual V t) ∧ t.2.1 = p.c*(y.2.2*v₂ dual V t) ∧
    pin dual V t = o.2.1*v₁ dual V t ∧ V t.2 = o.2.2*v₂ dual V t := by
  obtain ⟨he,ho,_,hy⟩ := mem_cells.mp ht
  have h := a.held.restore dual he
  rw [ho,hy,← a.c] at h
  refine ⟨congrArg (fun t : Entry => t.1.1) h,congrArg (fun t : Entry => t.2.1) h,?_,?_⟩
  · rw [← ho]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left (pin dual V t) (cross t))).symm
  · rw [← ho]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left (V t.2) (cross t))).symm

theorem Assigned.pin_range (ht : t ∈ entries S) :
    a.V₁ ≤ pin dual V t ∧ (pin dual V t:ℝ) ≤ 2*a.V₁ := by
  unfold Assigned.V₁ pin
  split
  · exact a.v _ (mem_entries.mp ht).1
  · norm_num

theorem Assigned.w_range (ht : t ∈ cells S χ dual V o y) :
    0 < column dual V t ∧ p.V ≤ p.a * column dual V t ∧ p.a * column dual V t ≤ 4*p.V := by
  have he := (mem_cells.mp ht).1
  obtain ⟨hv1,hv2⟩ := a.held.vpos dual he
  have h₁ := a.V₁pos
  have h₂ := a.pos
  obtain ⟨_,_,hl,hr⟩ := a.restore ht
  have hpin := a.pin_range he
  have hV := a.v _ (mem_entries.mp he).2.1
  have heq : p.a*column dual V t = (pin dual V t:ℝ)*V t.2 := by
    rw [a.intersection,column,hl,hr]
    push_cast
    ring
  have hp : p.V = a.V₁*a.V₀ := a.product
  rw [heq,hp]
  refine ⟨Nat.mul_pos hv1 hv2,?_,?_⟩
  · exact mul_le_mul hpin.1 hV.1 h₂.le (by positivity)
  · exact (mul_le_mul hpin.2 hV.2 (by positivity) (by positivity)).trans_eq (by ring)

theorem Assigned.pair (ht : t ∈ cells S χ dual V o y) (ht' : t' ∈ cells S χ dual V o y) :
    Pair p y.2.1 y.2.2 (column dual V t) (column dual V t') := by
  obtain ⟨hw,hl,hu⟩ := a.w_range ht
  obtain ⟨hw',hl',hu'⟩ := a.w_range ht'
  obtain ⟨h₁,h₂,_⟩ := mem_entries.mp (mem_cells.mp ht).1
  have hq1 := a.q _ h₁
  have hq2 := a.q _ h₂
  have hq := p.hq
  obtain ⟨hs1,hs2,_⟩ := a.restore ht
  have heq : (p.c:ℝ)^2*y.2.1*y.2.2*column dual V t = (t.1.1:ℝ)*t.2.1 := by
    rw [hs1,hs2,column]
    push_cast
    ring
  refine ⟨hw,hw',hl,hu,hl',hu',?_,?_⟩
  · rw [heq,sq]
    exact mul_le_mul hq1.1 hq2.1 hq.le (by positivity)
  · rw [heq]
    exact (mul_le_mul hq1.2 hq2.2 (by positivity) (by positivity)).trans_eq (by ring)

#print axioms Assigned.V₁pos
#print axioms Assigned.product_box
#print axioms Assigned.restore
#print axioms Assigned.pin_range
#print axioms Assigned.w_range
#print axioms Assigned.pair
end PrimeGap37.PreS
end

/-! Exact row labels in bilinear §4, prior to costing each line.
The same pair of real upper bounds controls the left square and
the number of fixed labels in the right square. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Outer PeriodFront.Bilinear

theorem leg_bound {y v c a q : ℕ} {Q V : ℝ}
    (hc : 0 < c) (hq : 0 < q) (hp : 0 < V)
    (h : q = c*(y*v)) (hl : V ≤ (a:ℝ)*v) (hu : (q:ℝ) ≤ 2*Q) :
    y ∈ Icc 1 ⌊2*Q*a/(c*V)⌋₊ := by
  have hy : 0 < y := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_mul,mul_zero] at h
    omega
  refine mem_Icc.mpr ⟨hy,Nat.le_floor ?_⟩
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (y:ℝ)*(c*((a:ℝ)*v)) := by gcongr
    _ = (q:ℝ)*a := by rw [h]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool}
    {o y : Label} {χ : Palette G} (a : Assigned p S V G dual o)

def Assigned.rect := Icc 1 ⌊a.B₁⌋₊ ×ˢ Icc 1 ⌊a.B₂⌋₊

include a
theorem Assigned.row_mem (hy : y ∈ rows S χ dual V o) :
    (y.1:ℝ) ≤ 2*p.R ∧ 0 < y.1 ∧ y.2 ∈ a.rect := by
  obtain ⟨t,ht,heq⟩ := mem_image.mp hy
  have hm := mem_filter.mp ht
  have hcell : t ∈ cells S χ dual V o y := mem_filter.mpr ⟨ht,heq⟩
  obtain ⟨h₁,h₂,_⟩ := mem_entries.mp hm.1
  obtain ⟨hp,hp'⟩ := a.held.positive hm.1
  obtain ⟨hs,hs',hl,hl'⟩ := a.restore hcell
  have hpin := (a.pin_range hm.1).1
  have hv := (a.v _ h₂).1
  rw [hl,Nat.cast_mul] at hpin
  rw [hl',Nat.cast_mul] at hv
  have hr : y.1 = t.1.2 := (congrArg Prod.fst heq).symm
  rw [hr]
  exact ⟨(a.r _ h₁).2,by exact_mod_cast (p.hr.trans_le (a.r _ h₁).1),
    mem_product.mpr ⟨leg_bound p.hc hp a.V₁pos hs hpin (a.q _ h₁).2,
      leg_bound p.hc hp' a.pos hs' hv (a.q _ h₂).2⟩⟩

theorem Assigned.rect_card :
    (a.rect.card:ℝ) ≤ 4*(p.Q/p.c)^2/p.Vp := by
  have h₁ := a.V₁pos
  have h₂ := a.pos
  have hc := p.hc
  have hq := p.hq
  rw [← a.product_box,Assigned.rect,card_product,Nat.card_Icc,Nat.card_Icc,
    Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.cast_mul]
  have hb₁ : 0 ≤ a.B₁ := by unfold Assigned.B₁; positivity
  have hb₂ : 0 ≤ a.B₂ := by unfold Assigned.B₂; positivity
  exact mul_le_mul (Nat.floor_le hb₁) (Nat.floor_le hb₂) (by positivity) hb₁

theorem Assigned.rows_card (χ : Palette G) :
    ((rows S χ dual V o).card:ℝ) ≤ 2*p.R*(4*(p.Q/p.c)^2/p.Vp) := by
  have hsub : rows S χ dual V o ⊆ Icc 1 ⌊2*p.R⌋₊ ×ˢ a.rect := by
    intro y hy
    obtain ⟨h₁,h₂,h₃⟩ := a.row_mem hy
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h₂,Nat.le_floor h₁⟩,h₃⟩
  have hr := p.hr
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
  exact mul_le_mul (Nat.floor_le (by positivity)) a.rect_card (by positivity) (by positivity)

#print axioms leg_bound
#print axioms Assigned.row_mem
#print axioms Assigned.rect_card
#print axioms Assigned.rows_card
end PrimeGap37.PreS
end
