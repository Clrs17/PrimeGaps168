import Target168PreRowsTVMoving
/-! A uniform upper bound for the explicit constants of one moving shell.
The exponent 100 is bookkeeping at scale x^(η/100), not a fixed loss. -/
noncomputable section
namespace PrimeGap37.PreMoving
open PreRows PreRegular
variable {t z w : ℝ} {a b : ℕ}
set_option maxHeartbeats 2500000

def Below (t : ℝ) (a : ℕ) (z : ℝ) := 0 ≤ z ∧ z ≤ t^a

theorem below (hp : 0 ≤ z) (h : z ≤ t) : Below t 1 z := ⟨hp,by rwa [pow_one]⟩

theorem Below.mul (hz : Below t a z) (hw : Below t b w) : Below t (a+b) (z*w) :=
  ⟨mul_nonneg hz.1 hw.1,by rw [pow_add]; exact mul_le_mul hz.2 hw.2 hw.1 (hz.1.trans hz.2)⟩

theorem Below.pow (hz : Below t a z) (n : ℕ) : Below t (a*n) (z^n) :=
  ⟨pow_nonneg hz.1 _,by rw [pow_mul]; exact pow_le_pow_left₀ hz.1 hz.2 _⟩

theorem Below.mono (hz : Below t a z) (ht : 1 ≤ t) (hn : a ≤ b) : Below t b z :=
  ⟨hz.1,hz.2.trans (pow_le_pow_right₀ ht hn)⟩

theorem Below.top (hz : Below t a z) (hw : Below t a w) : Below t a (max z w) :=
  ⟨le_max_of_le_left hz.1,max_le hz.2 hw.2⟩

theorem Below.root (hz : Below t a z) (ht : 1 ≤ t) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Below t a (z^p) :=
  ⟨Real.rpow_nonneg hz.1 _, (Real.rpow_le_rpow hz.1 hz.2 hp).trans
    (Real.rpow_le_self_of_one_le (one_le_pow₀ ht) hp')⟩

theorem Below.sqrt (hz : Below t a z) (ht : 1 ≤ t) : Below t a (Real.sqrt z) := by
  rw [Real.sqrt_eq_rpow]
  exact hz.root ht (by norm_num) (by norm_num)

structure Caps (t L T P Q M : ℝ) (D : ℕ) : Prop where
  big : 13107200 ≤ t
  p₁ : pSum (3/2) ≤ t
  p₂ : pSum (4/3) ≤ t
  p₃ : pSum (7/3) ≤ t
  coeff : L ≤ t
  divisor : T ≤ t
  prim : P ≤ t
  sel : Q ≤ t
  bins : (nBins M:ℝ) ≤ t
  count : (D:ℝ) ≤ t

variable {L T P Q M : ℝ} {D : ℕ}

theorem Caps.small (h : Caps t L T P Q M D) {z : ℝ} (hz : 0 ≤ z) (h' : z ≤ 13107200) :
    Below t 1 z := below hz (h'.trans h.big)

theorem Caps.one (h : Caps t L T P Q M D) : 1 ≤ t :=
  le_trans (by norm_num) h.big

theorem Caps.reg (h : Caps t L T P Q M D) (hQ : 0 ≤ Q) :
    Below t 21 (fee D (binFee M Q)) := by
  have d := below (Nat.cast_nonneg D) h.count
  have x : Below t 12 (dirK D) :=
    ((h.small (z:=16) (by norm_num) (by norm_num)).mul (d.pow 3)).mul
      ((((h.small (z:=160) (by norm_num) (by norm_num)).mul (d.pow 2)).mul
        ((h.small (z:=13107200) (by norm_num) le_rfl).mul (d.pow 4))).root h.one
          (p:=1/3) (by norm_num) (by norm_num))
  have y : Below t 4 (binFee M Q) :=
    (((below (Nat.cast_nonneg _) h.bins).pow 2).mul (below hQ h.sel)).mul
      (h.small (by norm_num) (by norm_num))
  have z₁ := below (pSum_nonneg _) h.p₁
  have z₂ := below (pSum_nonneg _) h.p₂
  have z₃ := below (pSum_nonneg _) h.p₃
  exact (x.mul ((((h.small (z:=4) (by norm_num) (by norm_num)).mul z₁).root h.one
    (p:=2/3) (by norm_num) (by norm_num)).mul
      (y.root h.one (p:=1/3) (by norm_num) (by norm_num)))).mul (z₂.mul (z₃.pow 2))

theorem Caps.row (h : Caps t L T P Q M D) (hl : 1 ≤ L) : Below t 4 (rowFee L) := by
  have l := below (zero_le_one.trans hl) h.coeff
  exact ((h.small (z:=2) (by norm_num) (by norm_num)).mul (l.pow 2)).mul l

theorem Caps.fee (h : Caps t L T P Q M D) (hl : 1 ≤ L) (ht : 0 ≤ T)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) : Below t 30 (shellFee L T P Q M D) := by
  have l := below (zero_le_one.trans hl) h.coeff
  have k := below ht h.divisor
  have h₁ := (h.small (z:=128) (by norm_num) (by norm_num)).mul ((h.row hl).pow 2)
  have h₂ := (below hp h.prim).mul l
  have h₃ := ((h.small (z:=20480) (by norm_num) (by norm_num)).mul (l.pow 3)).mul (k.pow 3)
  exact (h₁.mono h.one (b:=30) (by decide)).top ((h₂.mono h.one (b:=30) (by decide)).top
    ((h₃.mono h.one (b:=30) (by decide)).top ((h.reg hq).mono h.one (by decide))))

theorem Caps.bound (h : Caps t L T P Q M D) (hl : 1 ≤ L) (ht : 0 ≤ T)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    Real.sqrt (2*2*loss (eight (constants L T P Q M D hl))) * 2^(1/12:ℝ) ≤ t^100 := by
  have c₂ := h.small (z:=2) (by norm_num) (by norm_num)
  have c₈ := h.small (z:=8) (by norm_num) (by norm_num)
  have c₃₂ := h.small (z:=32) (by norm_num) (by norm_num)
  have c₆₄ := h.small (z:=64) (by norm_num) (by norm_num)
  have z := h.row hl
  have k := h.fee hl ht hp hq
  have p := ((c₆₄.mul k).mul (c₃₂.mul (z.pow 3))).mul (((z.pow 4).mul k).mul c₈)
  have r : Below t 96 (loss (eight (constants L T P Q M D hl))) :=
    ((z.sqrt h.one).mul (c₃₂.sqrt h.one)).mul
      (p.root h.one (p:=1/6) (by norm_num) (by norm_num))
  have h' := (((c₂.mul c₂).mul r).sqrt h.one).mul
    (c₂.root h.one (p:=1/12) (by norm_num) (by norm_num))
  exact (h'.mono h.one (b:=100) (by decide)).2

theorem threshold {x η : ℝ} (hx : 0 < x) (hη : 0 < η)
    (h : Caps (x^(η/100)) L T P Q M D) (hl : 1 ≤ L) (ht : 0 ≤ T)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    (Real.sqrt (2*2*loss (eight (constants L T P Q M D hl))) *
      2^(1/12:ℝ))^(1/η) ≤ x := by
  refine (Real.rpow_le_rpow (by positivity) (h.bound hl ht hp hq) (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul hx.le]
  rw [show η/100*(100:ℕ)*(1/η)=(1:ℝ) by push_cast; field_simp,Real.rpow_one]

end PrimeGap37.PreMoving
end
