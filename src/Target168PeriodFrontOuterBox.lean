import Target168PeriodFrontMean
import Target168PeriodFrontAssigned
import Target168PeriodFrontSieved

/-! target168_periodfront_outer.md §4.
Upper bounds for both integer legs following the actual squarefree transfer. -/
noncomputable section
open Finset Filter PrimeGap186
namespace PrimeGap37.PeriodFront.Outer
open Bilinear Opening Sieved

def shortTop (x : ℕ) := ⌊(x:ℝ)^(0.2:ℝ)⌋₊
def longTop (x : ℕ) := ⌊(x:ℝ)^(0.5:ℝ)⌋₊
def top (C M : ℝ) := ⌊(C+1)*M⌋₊

structure Bounds (x : ℕ) (N : ℝ) (p : ℕ × ℕ) : Prop where
  centre : permitted x p
  first : p.1 ≤ shortTop x
  second : p.2 ≤ longTop x
  small : (p.2:ℝ) ≤ (x:ℝ)^(-0.000001:ℝ)*N
  rough : ∀ t : ℕ, t.Prime → t∣p.1 → Real.exp ((Real.log x)^(1/3:ℝ)) < (t:ℝ)

variable {x m R : ℕ} {p : ℕ × ℕ} {γ M N C : ℝ} {dual : Bool}
  {F : ℕ → ℕ × ℕ} {T : Finset ℕ} {S : Finset (ℕ × ℕ)}

theorem bounds (hx : 1<x) (hm : Squarefree m)
    (hf : assigned x (tiny (cut x)) γ dual m p) (hn : N=(x:ℝ)^γ) :
    Bounds x N p := by
  obtain ⟨hprod,hcop,hw,r,q,v,D,h0,_,_,he₁,he₂,hz,_,_,hi⟩ := hf
  have hs : Squarefree (r*q) := h0 ▸ hm
  have hsp : Squarefree (p.1*p.2) := hprod ▸ hm
  have hr := Nat.pos_of_ne_zero hs.of_mul_left.ne_zero
  have hq := Nat.pos_of_ne_zero hs.of_mul_right.ne_zero
  have hp := Nat.pos_of_ne_zero hsp.of_mul_left.ne_zero
  have hp' := Nat.pos_of_ne_zero hsp.of_mul_right.ne_zero
  have ht := hi.tu
  rw [h0,logAt_mul x hr hq] at ht
  have h2 : logAt x p.2 ≤ γ-0.000001 := by
    rw [he₂,logAt_mul x hr (Nat.gcd_pos_of_pos_left _ hq)]
    unfold drift at hz
    linarith only [hi.sl,hz]
  have h1 : logAt x p.1 ≤ 0.2 := by
    refine (logAt_mono (n:=q) hx hp (by rw [he₁]; exact Nat.div_le_self q _)).trans ?_
    linarith only [hi.gl,hi.su,ht]
  have h1' : logAt x p.1 ≤ 1 := h1.trans (by norm_num)
  have h2' : logAt x p.2 ≤ 0.499999 := by linarith only [hi.gu,h2]
  refine ⟨⟨hp,level hx hp h1',hp',level hx hp' h2',hcop⟩,level hx hp h1,
    level hx hp' (h2'.trans (by norm_num : (0.499999:ℝ)≤0.5)),?_,
    fun _ hprime hd => Sieved.rough hw hprime hd⟩
  have hpos : (0:ℝ)<x := Nat.cast_pos.mpr (zero_lt_one.trans hx)
  have he : (p.2:ℝ) ≤ (x:ℝ)^(γ-0.000001) :=
    (Nat.le_floor_iff (Real.rpow_nonneg hpos.le _)).mp (level hx hp' h2)
  rw [hn,← Real.rpow_add hpos,show (-0.000001:ℝ)+γ=γ-0.000001 by ring]
  exact he

theorem bounds_image (hx : 1<x) (ht : ∀ m ∈ T, Squarefree m ∧
    assigned x (tiny (cut x)) γ dual m (F m)) (hn : N=(x:ℝ)^γ) :
    ∀ p ∈ T.image F, Bounds x N p := by
  intro p hp
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
  exact bounds hx (ht m hm).1 (ht m hm).2 hn

theorem top_bounds (hC : 1≤C) (hM : 1≤M) :
    M ≤ (top C M:ℝ) ∧ (top C M:ℝ) ≤ (C+1)*M ∧ 0 < top C M := by
  have h : M ≤ (top C M:ℝ) := by
    have hu := Nat.lt_floor_add_one ((C+1)*M)
    have hcm := one_le_mul_of_one_le_of_one_le hC hM
    unfold top
    linarith only [hu,hcm]
  exact ⟨h,Nat.floor_le (by positivity),Nat.cast_pos.mp (zero_lt_one.trans_le (hM.trans h))⟩

theorem top_support {α : ℕ →₀ ℂ} {t c W : ℝ} {k : ℕ}
    (hc : 0<c) (hM : 0<M) (h : supported t M c C W k α) :
    α.support ⊆ Icc 1 (top C M) := by
  intro n hn
  obtain ⟨hl,hu,_⟩ := h n hn
  have hp := (mul_pos hc hM).trans_le hl
  refine mem_Icc.mpr ⟨Nat.cast_pos.mp hp,Nat.le_floor (hu.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM.le

theorem coarse_product (hx : 1<x) :
    (longTop x:ℝ) * (shortTop x:ℝ)^2 ≤ (x:ℝ) := by
  have hx' : (1:ℝ)<x := by exact_mod_cast hx
  have h0 := zero_lt_one.trans hx'
  calc
    _ ≤ (x:ℝ)^(0.5:ℝ)*((x:ℝ)^(0.2:ℝ))^2 := by
      exact mul_le_mul (Nat.floor_le (by positivity))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _)
        (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_add h0]
      exact (Real.rpow_le_rpow_of_exponent_le hx'.le (show
        (0.5:ℝ)+0.2*(↑(2:ℕ):ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _)

theorem r_card (hr : ∀ p ∈ S, R ≤ p.2 ∧ p.2 ≤ 2*R) (hR : 0<R) :
    ((S.image Prod.snd).card:ℝ) ≤ 2*(R:ℝ) := by
  have ht : S.image Prod.snd ⊆ Icc 1 (2*R) := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨hR.trans_le (hr p hp).1,(hr p hp).2⟩
  have hh := card_le_card ht
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact_mod_cast hh

theorem r_saving (hS : S.Nonempty) (hb : ∀ p ∈ S, Bounds x N p)
    (hr : ∀ p ∈ S, R ≤ p.2 ∧ p.2 ≤ 2*R) :
    (R:ℝ) ≤ (x:ℝ)^(-0.000001:ℝ)*N := by
  obtain ⟨p,hp⟩ := hS
  exact (Nat.cast_le.mpr (hr p hp).1).trans (hb p hp).small

theorem top_pair {x : ℝ} {c W : ℝ} {k : ℕ} {α β : ℕ →₀ ℂ}
    (hx : 1≤x) (hC : 1≤C) (hs : C*(C+1) ≤ x) (hd : valid x M N c C W k α β) :
    1 ≤ M ∧ 1 ≤ N ∧ (top C M:ℝ) ≤ x^(2:ℝ) ∧ (top C N:ℝ) ≤ x^(2:ℝ) ∧
    ((top C M * top C N:ℕ):ℝ) ≤ ((C+1)^2*C)*x := by
  have h1 := Real.one_le_rpow hx (by norm_num : (0:ℝ)≤0.3)
  have hm := h1.trans hd.2.2.1
  have hn := h1.trans hd.2.2.2.1
  have h2 := (top_bounds hC hm).2.1
  have h3 := (top_bounds hC hn).2.1
  have ht {Y : ℝ} (h : Y≤M*N) : (C+1)*Y ≤ x^(2:ℝ) := by
    calc
      _ ≤ (C+1)*(C*x) := mul_le_mul_of_nonneg_left (h.trans hd.2.1) (by positivity)
      _ = (C*(C+1))*x := by ring
      _ ≤ x*x := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [Real.rpow_two,pow_two]
  refine ⟨hm,hn,h2.trans (ht (le_mul_of_one_le_right (by positivity) hn)),
    h3.trans (ht (le_mul_of_one_le_left (by positivity) hm)),?_⟩
  rw [Nat.cast_mul]
  calc
    _ ≤ (C+1)*M*((C+1)*N) := mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity)
    _ = (C+1)^2*(M*N) := by ring
    _ ≤ (C+1)^2*(C*x) := mul_le_mul_of_nonneg_left hd.2.1 (sq_nonneg _)
    _ = _ := by ring

#print axioms bounds
#print axioms bounds_image
#print axioms top_bounds
#print axioms top_support
#print axioms coarse_product
#print axioms r_card
#print axioms r_saving
#print axioms top_pair
end PrimeGap37.PeriodFront.Outer


