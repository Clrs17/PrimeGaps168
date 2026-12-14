import Target168PreRowsRawSample
/-! A single representative for each actual (g,e), independent of sign
and dyadic distance. It has minimal s. Its Q may differ from the minimum Q. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreMoving
open PreRows PreTV ExtT PreDiv
variable {H u s l m : ℝ} {X g e : ℕ} {t : PreDiv.Triple}
  {S : Finset ℕ} {R : ℕ → Finset ℕ} {J : Finset Raw} {k : ℕ × ℕ}
set_option maxHeartbeats 2500000

structure Anchor (X : ℕ) (H u s l m : ℝ) (t : PreDiv.Triple)
    (J : Finset Raw) (k : ℕ × ℕ) where
  d : Raw
  mem : d ∈ J
  code : pair d = k
  low : ∀ z ∈ J, pair z = k → d.s ≤ z.s
  Y : Physical
  sel : SixthSelection Y H u s l m (lossD H l)
  h : Fourier
  hx : Y.x = X
  hQ : Y.Q = b t*d.s*d.r
  ht : PreDiv.triple Y h = t
  hs : Leg.V sel h = d.s
  hr : Leg.R sel h = d.r
  hp : 0 < d.r'
  hq : Y.q ≤ l+0.000004

theorem anchor_exists (F : Linked X H u s l m t S R) (h : ∀ d ∈ J, within S R d)
    (hk : k ∈ J.image pair) : Nonempty (Anchor X H u s l m t J k) := by
  have hn : (J.filter (fun z => pair z = k)).Nonempty := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
    exact ⟨d,mem_filter.mpr ⟨hd,rfl⟩⟩
  obtain ⟨d,hd,hmin⟩ := exists_min_image _ Raw.s hn
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  have hw := h d hd
  obtain ⟨Y,A,f,hx,hq,ht,hs,hr,hl⟩ := F.witness _ hw.1 _ hw.2.1
  exact ⟨⟨d,hd,he,fun z hz h' => hmin z (mem_filter.mpr ⟨hz,h'⟩),Y,A,f,hx,hq,ht,hs,hr,
    (F.witness _ hw.1 _ hw.2.2.1).facts.2.1,hl⟩⟩

namespace Anchor
variable (A : Anchor X H u s l m t J k)

def partner : ℕ+ := ⟨A.d.r',A.hp⟩
def packet (C : ℝ) (hc : 0 < C) : Packet := ⟨A.h,A.partner,A.d.c,C,hc⟩
def K := (A.Y.x:ℝ)^Leg.logK A.sel A.h A.partner

theorem K_pos : 0 < A.K := Real.rpow_pos_of_pos (base_pos A.Y) _

theorem group_eq (C : ℝ) (hc : 0 < C) : key A.sel (A.packet C hc) = k := by
  simp only [key,packet,Leg.e,Leg.w,Leg.g,A.hr,A.hs,partner]
  exact A.code

theorem bound (hm : 0 ≤ m) (hP : P t ≤ X^4) : Leg.logK A.sel A.h A.partner ≤ 5 := by
  have hp : A.h.P A.Y ≤ A.Y.x^4 := by
    rw [A.hx]
    exact (congrArg P A.ht).le.trans hP
  have h₁ := index_mono A.Y (A.h.P_pos A.Y) hp
  have h₂ : A.Y.index (A.Y.x^4) = 4 := by
    rw [Physical.index,Nat.cast_pow,Real.log_pow,mul_div_cancel_right₀ _ A.Y.log_x_ne]
    norm_num
  have h₃ : A.Y.index (Leg.U A.sel A.h A.partner) ≤ A.Y.q :=
    index_dvd A.Y (by rw [← Leg.product A.sel A.h A.partner]; exact dvd_mul_left _ _)
      (Nat.pos_of_ne_zero A.Y.squarefree.ne_zero)
  have h₄ : 0 ≤ A.Y.q := index_nonneg A.Y (Nat.pos_of_ne_zero A.Y.squarefree.ne_zero)
  have h₅ := index_nonneg A.Y (A.h.b_pos A.Y)
  unfold Leg.logK
  linarith

end Anchor
end PrimeGap37.PreMoving
end
