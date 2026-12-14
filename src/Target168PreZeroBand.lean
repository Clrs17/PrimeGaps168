import Target168PreZeroGcd
/-! Actual dyadic short labels, s and r at Q₀ = Q/b. g is a divisor
of an observed r. The lower bound U≥1/4 uses that observation. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreCenter
set_option maxHeartbeats 1800000

structure Band (Q V M K : ℝ) where
  S : Finset ℕ
  R : ℕ → Finset ℕ
  I : Finset ℕ
  qpos : 0 < Q
  vpos : 0 < V
  srange : ∀ s ∈ S, V ≤ s ∧ (s:ℝ) ≤ 2*V
  rrange : ∀ s ∈ S, ∀ r ∈ R s, Q ≤ (s:ℝ)*r ∧ (s:ℝ)*r ≤ 2*Q
  mrange : ∀ m ∈ I, 0 < m ∧ (m:ℝ) ≤ 2*M
  tau : ∀ g ∈ commonSet S R, ∀ l ∈ legSet S R g, ∀ m ∈ I, ∀ n ∈ I,
    D l.1 l.2 m n ≠ 0 → ((D l.1 l.2 m n).divisors.card:ℝ) ≤ K

namespace Band
variable {Q V M K : ℝ} (A : Band Q V M K) {g : ℕ}
theorem r_cap {s r : ℕ} (hs : s ∈ A.S) (hr : r ∈ A.R s) :
    Q/(2*V) ≤ (r:ℝ) ∧ (r:ℝ) ≤ 2*Q/V := by
  have hv := A.vpos
  obtain ⟨h1,h2⟩ := A.srange _ hs
  obtain ⟨h3,h4⟩ := A.rrange _ hs _ hr
  rw [div_le_iff₀ (by positivity),le_div_iff₀ hv]
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) r]

theorem g_cap (h : g ∈ commonSet A.S A.R) : 0 < g ∧ (g:ℝ) ≤ 2*Q/V := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  obtain ⟨s,hs,hl⟩ := mem_biUnion.mp hl
  obtain ⟨h1,h2⟩ := A.r_cap hs (mem_product.mp hl).1
  have hp : 0 < l.1 := Nat.cast_pos.mp ((div_pos A.qpos
    (mul_pos (by norm_num) A.vpos)).trans_le h1)
  exact ⟨Nat.gcd_pos_of_pos_left _ hp,(Nat.cast_le.mpr (Nat.gcd_le_left _ hp)).trans h2⟩

def width (g : ℕ) (Q V : ℝ) := Q/(2*V)/g

theorem w_lo (h : g ∈ commonSet A.S A.R) : 1/4 ≤ width g Q V := by
  obtain ⟨hp,hh⟩ := A.g_cap h
  have hv := A.vpos
  rw [le_div_iff₀ hv] at hh
  rw [width,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  linarith

theorem reduced_cap (h : g ∈ commonSet A.S A.R) {s r : ℕ}
    (hs : s ∈ A.S) (hr : r ∈ A.R s) (hd : g ∣ r) :
    width g Q V ≤ ((r/g:ℕ):ℝ) ∧ ((r/g:ℕ):ℝ) ≤ 4*width g Q V := by
  have hp := (A.g_cap h).1
  rw [width,Nat.cast_div hd (by positivity : (g:ℝ) ≠ 0),← mul_div_assoc]
  have hh := A.r_cap hs hr
  exact ⟨div_le_div_of_nonneg_right hh.1 (by positivity),
    div_le_div_of_nonneg_right (hh.2.trans_eq (by ring)) (by positivity)⟩

def physical (hg : g ∈ commonSet A.S A.R) : Slice g M V K where
  U := width g Q V
  legs := legSet A.S A.R g
  short := fun _ => A.I ×ˢ A.I
  shared := fun l _ => sSet A.S A.R g l
  pos := (A.g_cap hg).1
  lower := A.w_lo hg
  range := by
    intro l h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    obtain ⟨s,hs,hrr⟩ := mem_biUnion.mp hr
    subst g
    obtain ⟨h1,h2⟩ := A.reduced_cap hg hs (mem_product.mp hrr).1 (Nat.gcd_dvd_left _ _)
    obtain ⟨h3,h4⟩ := A.reduced_cap hg hs (mem_product.mp hrr).2 (Nat.gcd_dvd_right _ _)
    exact ⟨h1,h2,h3,h4,Nat.coprime_div_gcd_div_gcd (A.g_cap hg).1⟩
  labels := by
    intro l _ p hp
    exact ⟨(A.mrange _ (mem_product.mp hp).1).1,(A.mrange _ (mem_product.mp hp).1).2,
      A.mrange _ (mem_product.mp hp).2⟩
  samples := by
    intro l _ p _ s hs
    obtain ⟨h1,h2⟩ := A.srange _ (mem_filter.mp hs).1
    exact ⟨Nat.cast_pos.mp (A.vpos.trans_le h1),h2⟩
  divs := fun l h p hp => A.tau _ hg _ h _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
#print axioms g_cap
#print axioms physical
end Band

end PrimeGap37.PreCenter
end
