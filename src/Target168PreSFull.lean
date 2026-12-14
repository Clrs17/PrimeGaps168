import Target168PreSJoined
import Target168ExtSUniform
import Target168ExtSRestore
import Target168ExtR5Small

-- Target168PreSPrice.lean

/-! target168_periodfront_bilinear.md §6, lines 194–255.
Keep the true window frequency span Xc, the full number ce of residue
classes, and the common harmonic 1/E₁ in the passage from (10) to (11).
-/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG ExtS PeriodFront PeriodFront.Window PeriodFront.Bilinear

/-- The exact summand on the right of outerBand_bound. -/
def cost (C ε M d B N ce V A Xc : ℝ) : ℝ :=
  C * Real.sqrt (M^ε) * d * (B*N/(ce*Real.sqrt (M*d))) * V * A * Xc *
    peeledTerms M d Xc

/-- The three terms of (11) after extracting 1/E₁. -/
def price (W L N D g K : ℝ) : ℝ :=
  let X := W*L/N
  (W*Real.sqrt L/N) * (2*Real.sqrt g*Real.sqrt (D/X) +
    2*Real.sqrt (Real.sqrt K)*(Real.sqrt (Real.sqrt (L/D))/Real.sqrt D) +
    2*Real.sqrt (Real.sqrt K)*Real.sqrt (Real.sqrt g)*(Real.sqrt (Real.sqrt (L/D))/Real.sqrt X))

theorem price_nonneg {W L N D g K : ℝ} (hw : 0 < W) (hn : 0 < N) :
    0 ≤ price W L N D g K := by
  unfold price
  dsimp only
  positivity

theorem peeled_anti {M d X Xc : ℝ} (hd : 0 < d) (hx : 0 < X) (h : X ≤ Xc) :
    peeledTerms M d Xc ≤ peeledTerms M d X := by
  unfold peeledTerms
  exact add_le_add (add_le_add (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hd.le hx h))
    le_rfl) (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (Real.sqrt_pos.mpr hx) (Real.sqrt_le_sqrt h))

/-- (10). The two factors Z and Z*F from the M power and the
determinant multiplicity are distinct from the inflation J of X'. -/
theorem inflate {C ε M d B N ce V A Xc X Z F J K Λ : ℝ}
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hv : 0 ≤ V) (hn : 0 < N) (hce : 0 < ce)
    (hm : 0 < M) (hd : 0 < d) (hk : 0 < K) (hl : 0 < Λ)
    (ha : 0 ≤ A) (hx : 0 < X) (hlo : X ≤ Xc) (hhi : Xc ≤ J*X)
    (hmd : Λ/K ≤ M*d) (hz : Real.sqrt (M^ε) ≤ Z) (hf : A ≤ Z*F) :
    cost C ε M d B N ce V A Xc ≤
      (C * B * V * Real.sqrt K * Z^2 * J) *
        (F * (Real.sqrt Λ/(ce*Λ/N)) * d * X * peeledTerms M d X) := by
  have hpf := prefactor_le hb hn.le hce (mul_pos hm hd) hk hl hmd
  have hpx := peeled_anti (M:=M) hd hx hlo
  have hzp : 0 ≤ Z := (Real.sqrt_nonneg _).trans hz
  have ha' : 0 ≤ Z*F := ha.trans hf
  have hc' : 0 ≤ Xc := hx.le.trans hlo
  have hj' : 0 ≤ J*X := hc'.trans hhi
  have hnnp : 0 ≤ peeledTerms M d Xc := by unfold peeledTerms; positivity
  have hshort : N/(ce * Real.sqrt Λ) = Real.sqrt Λ/(ce*Λ/N) :=
    short_prefactor hce hl
  calc
    cost C ε M d B N ce V A Xc ≤
        C * Z * d * (B*N*Real.sqrt K/(ce*Real.sqrt Λ)) * V * (Z*F) * (J*X) *
          peeledTerms M d X := by
      unfold cost
      gcongr
    _ = _ := by rw [← hshort]; ring

/-- The nonnegative cost before summation. -/
theorem cost_nonneg {C ε M d B N ce V A Xc : ℝ}
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hv : 0 ≤ V) (hn : 0 < N) (hce : 0 < ce)
    (hd : 0 < d) (ha : 0 ≤ A) (hx : 0 < Xc) :
    0 ≤ cost C ε M d B N ce V A Xc := by
  unfold cost peeledTerms
  positivity

/-- At the real de-peeled scale, a unit contribution to the r₀-count
is D c N. It is multiplied by R/D only *after* local divisors are paid. -/
theorem cost_eleven {C ε M B N V A Xc Z J K L W D a c g e E E₁ E₂ T : ℝ}
    (hc0 : 0 ≤ C) (hb : 0 ≤ B) (hv : 0 ≤ V) (hn : 0 < N)
    (hM : 0 < M) (hL : 0 < L) (hw : 0 < W) (hd : 0 < D)
    (hk : 1 ≤ K) (ha : 1 ≤ a) (hc : 1 ≤ c) (hg : 1 ≤ g)
    (he : 1 ≤ e) (heE : e ≤ E) (h₁ : 1 ≤ E₁) (h₁E : E₁ ≤ E) (h₂ : 1 ≤ E₂)
    (hac : a ≤ c^2) (ha0 : 0 ≤ A) (ht : 0 ≤ T) (hj : 0 ≤ J)
    (hmd : (L/(c^2*a*g*E))/K ≤ M*(D/E₁))
    (hsc : M ≤ K*L/(D*c^2*a*g*E₂))
    (hz : Real.sqrt (M^ε) ≤ Z) (hf : A ≤ Z*(T * foldLoss a c g))
    (hlo : (W*L/N)*e/(c*a*g*E)^2 ≤ Xc) (hhi : Xc ≤ J*((W*L/N)*e/(c*a*g*E)^2)) :
    (c*e)*cost C ε M (D/E₁) B N (c*e) V A Xc ≤
      D*c*N * ((C*B*V*Real.sqrt K*Z^2*J*T) * price W L N D g K / E₁) := by
  have hE : 0 < E := zero_lt_one.trans_le (he.trans heE)
  have hi := inflate hc0 hb hv hn (mul_pos (zero_lt_one.trans_le hc) (zero_lt_one.trans_le he))
    hM (div_pos hd (zero_lt_one.trans_le h₁)) (zero_lt_one.trans_le hk)
    (by positivity : 0 < L/(c^2*a*g*E)) ha0 (by positivity : 0 < (W*L/N)*e/(c*a*g*E)^2)
    hlo hhi hmd hz hf
  have hp := ten_to_eleven (zero_lt_one.trans_le hc) (zero_lt_one.trans_le ha)
    (zero_lt_one.trans_le hg) (zero_lt_one.trans_le he) hE (zero_lt_one.trans_le h₁)
    (zero_lt_one.trans_le h₂) hd hd hn hw hL hM hk hsc ha hc hg he heE h₁ h₁E h₂ hac
  dsimp only at hp
  rw [div_self hd.ne',mul_one,div_mul_eq_mul_div] at hp
  have hp' := (div_le_iff₀ (by positivity : 0 < D*c*N)).mp hp
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ c*e)).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hp' (by positivity :
    0 ≤ C*B*V*Real.sqrt K*Z^2*J*T)
  unfold price
  dsimp only
  convert hmul using 1 <;> ring

theorem root_power_le {x M ε : ℝ} (hx : 1 ≤ x) (hM : 0 < M)
    (hm : M ≤ x^2) (he : 0 < ε) : Real.sqrt (M^ε) ≤ x^ε := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  refine (Real.sqrt_le_sqrt (Real.rpow_le_rpow hM.le hm he.le)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, mul_comm (↑(2:ℕ) : ℝ),
    Real.rpow_mul_natCast hp.le, Real.sqrt_sq (Real.rpow_nonneg hp.le _)]

#print axioms price_nonneg
#print axioms peeled_anti
#print axioms inflate
#print axioms cost_nonneg
#print axioms cost_eleven
#print axioms root_power_le
end PrimeGap37.PreS
end

-- Target168PreSScale.lean

/-! target168_periodfront_bilinear.md §§2,4–6. Here H is the real
frequency scale and V is the product scale before removing a₁a₂.
The integers H₀,w,w',E₂,r₀ are the same as for groupM and detB. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG ExtS PeriodFront PeriodFront.Window PeriodFront.Bilinear

/-- One dyadic box, fixed intersection and fixed two long and short
profiles. C₁ is the fixed coefficient in Xc=C₁ x^(2ε) X'. -/
structure Scales (ε : ℝ) where
  x : ℝ
  R : ℝ
  Q : ℝ
  N : ℝ
  D : ℝ
  H : ℝ
  V : ℝ
  H₀ : ℕ
  c : ℕ
  a : ℝ
  B : ℝ
  Vweight : ℝ
  Mlong : ℝ
  C₁ : ℝ
  ψ : 𝓢(ℝ,ℂ)
  χ : 𝓢(ℝ,ℂ)
  hx : 32 ≤ x
  hr : 0 < R
  hq : 0 < Q
  hn : 0 < N
  hd : 1 ≤ D
  hh : 0 < H
  hv : 0 < V
  hc : 0 < c
  ha : 1 ≤ a
  hac : a ≤ (c : ℝ)^2
  hB : 0 ≤ B
  hVw : 0 ≤ Vweight
  hC : 1 ≤ C₁
  hH₀ : (H₀ : ℝ) ≤ x^ε*H/c
  hHV : H ≤ V
  hL : R*Q^2*V ≤ x

variable {ε : ℝ} (p : Scales ε)
def Scales.L := p.R*p.Q^2*p.V
def Scales.W := p.H*p.V
def Scales.X := p.W*p.L/p.N

theorem Scales.Lpos : 0 < p.L := mul_pos (mul_pos p.hr (pow_pos p.hq 2)) p.hv
theorem Scales.Wpos : 0 < p.W := mul_pos p.hh p.hv
theorem Scales.Xpos : 0 < p.X := div_pos (mul_pos p.Wpos p.Lpos) p.hn
theorem Scales.xone : 1 ≤ p.x := le_trans (by norm_num : (1 : ℝ) ≤ 32) p.hx
theorem Scales.cone : (1 : ℝ) ≤ p.c := by exact_mod_cast p.hc

/-- The lower bound V ≤ a w and its upper companion come from the
one or two marked dyadic factors. The q₁q₂ product is s₁s₂w. -/
structure Pair (s₁ s₂ w w' : ℕ) : Prop where
  wpos : 0 < w
  w'pos : 0 < w'
  wlo : p.V ≤ p.a * w
  whi : p.a * w ≤ 4*p.V
  w'lo : p.V ≤ p.a * w'
  w'hi : p.a * w' ≤ 4*p.V
  qlo : p.Q^2 ≤ (p.c:ℝ)^2*s₁*s₂*w
  qhi : (p.c:ℝ)^2*s₁*s₂*w ≤ 4*p.Q^2

def lzero (r₀ s₁ s₂ w w' : ℕ) : ℕ := r₀*s₁*s₂*Nat.lcm w w'

/-- This is the exact arithmetic identity behind M ≍ L/(Dc²agE₂). -/
theorem period_identity {r₀ s₁ s₂ w w' E₂ : ℕ} (h : E₂ ∣ lzero r₀ s₁ s₂ w w') :
    (groupM r₀ s₁ s₂ w w' E₂ : ℝ)*(p.D*(p.c:ℝ)^2*p.a*Nat.gcd w w'*E₂) =
      (r₀*p.D)*((p.c:ℝ)^2*s₁*s₂*w)*(p.a*w') := by
  have hnat : groupM r₀ s₁ s₂ w w' E₂ * E₂ * Nat.gcd w w' = r₀*s₁*s₂*(w*w') := by
    change lzero r₀ s₁ s₂ w w' / E₂ * E₂ * Nat.gcd w w' = _
    rw [Nat.div_mul_cancel h,lzero,mul_assoc (r₀*s₁*s₂),mul_comm (Nat.lcm w w'),
      Nat.gcd_mul_lcm]
  have hreal : (groupM r₀ s₁ s₂ w w' E₂ : ℝ) * E₂ * Nat.gcd w w' =
      (r₀:ℝ)*s₁*s₂*((w:ℝ)*w') := by exact_mod_cast hnat
  linear_combination (p.D * (p.c:ℝ)^2 * p.a) * hreal

theorem rzero_size {r₀ d : ℕ} (hr : p.R ≤ (r₀:ℝ)*d) (hr' : (r₀:ℝ)*d ≤ 2*p.R)
    (hd : p.D ≤ d) (hd' : (d:ℝ) ≤ 2*p.D) :
    p.R/2 ≤ (r₀:ℝ)*p.D ∧ (r₀:ℝ)*p.D ≤ 2*p.R := by
  have h := mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg r₀)
  exact ⟨by linarith, (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg r₀)).trans hr'⟩

variable {p} {s₁ s₂ w w' E₂ r₀ : ℕ}

theorem Pair.gone (h : Pair p s₁ s₂ w w') : (1:ℝ) ≤ Nat.gcd w w' := by
  exact_mod_cast (Nat.gcd_pos_of_pos_left w' h.wpos)

theorem Pair.period_bounds (h : Pair p s₁ s₂ w w')
    (hr : p.R/2 ≤ (r₀:ℝ)*p.D ∧ (r₀:ℝ)*p.D ≤ 2*p.R)
    (h₂ : E₂ ∣ lzero r₀ s₁ s₂ w w') :
    let M := (groupM r₀ s₁ s₂ w w' E₂ : ℝ)
    let g := (Nat.gcd w w' : ℝ)
    p.L/32 ≤ M*(p.D*(p.c:ℝ)^2*p.a*g*E₂) ∧ M*(p.D*(p.c:ℝ)^2*p.a*g*E₂) ≤ 32*p.L := by
  dsimp only
  rw [period_identity p h₂]
  have hd := p.hd
  have hv := p.hv
  have hr0 := p.hr
  have ha := p.ha
  constructor
  · calc
      p.L/32 ≤ (p.R/2)*p.Q^2*p.V := by
        unfold Scales.L
        have hnn : 0 ≤ p.R*p.Q^2*p.V := by positivity
        linarith
      _ ≤ _ := by gcongr; exact hr.1; exact h.qlo; exact h.w'lo
  · calc
      _ ≤ (2*p.R)*(4*p.Q^2)*(4*p.V) := by
        exact mul_le_mul (mul_le_mul hr.2 h.qhi (by positivity) (by positivity)) h.w'hi
          (by positivity) (by positivity)
      _ = 32*p.L := by unfold Scales.L; ring

theorem peeled_scales {M c g a L D E₁ E₂ x : ℝ}
    (hx : 32 ≤ x) (hl : 0 < L) (hlx : L ≤ x) (hd : 1 ≤ D)
    (hc : 1 ≤ c) (ha : 1 ≤ a) (hg : 1 ≤ g) (h₁ : 1 ≤ E₁) (h₂ : 1 ≤ E₂)
    (hp : L/32 ≤ M*(D*c^2*a*g*E₂) ∧ M*(D*c^2*a*g*E₂) ≤ 32*L) :
    0 < M ∧ M ≤ x^2 ∧
    (L/(c^2*a*g*(E₁*E₂)))/32 ≤ M*(D/E₁) ∧ M ≤ 32*L/(D*c^2*a*g*E₂) := by
  have hden : 1 ≤ D*c^2*a*g*E₂ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hc)) ha) hg) h₂
  have hm : 0 < M := (mul_pos_iff_of_pos_right (by positivity : 0 < D*c^2*a*g*E₂)).mp
    (lt_of_lt_of_le (by positivity) hp.1)
  refine ⟨hm,?_,?_,(le_div_iff₀ (by positivity : 0 < D*c^2*a*g*E₂)).mpr hp.2⟩
  · calc
      M ≤ M*(D*c^2*a*g*E₂) := le_mul_of_one_le_right hm.le hden
      _ ≤ 32*L := hp.2
      _ ≤ x*x := by gcongr
      _ = _ := (sq x).symm
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 32),div_le_iff₀ (by positivity)]
    calc
      _ ≤ M*(D*c^2*a*g*E₂)*32 := (div_le_iff₀ (by norm_num : (0:ℝ) < 32)).mp hp.1
      _ = _ := by field_simp

/-- The determinant multiplicity is controlled by H≤V and the actual
lower end of w, with no estimate on the number of d labels. -/
theorem Pair.fold_bound (h : Pair p s₁ s₂ w w') (he : 0 < ε) :
    ((2*p.H₀/detB w w'+1:ℕ):ℝ) ≤ p.x^ε*(2*foldLoss p.a p.c (Nat.gcd w w')) := by
  have hc := p.cone
  have ha := p.ha
  have hx := p.xone
  have hZ := Real.one_le_rpow hx he.le
  have hb : (0:ℝ) < detB w w' := by exact_mod_cast detB_pos (w':=w') h.wpos
  have hprod : (detB w w' : ℝ) * Nat.gcd w w' = w := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left w w')
  have hH : (p.H₀:ℝ) ≤ p.x^ε*(p.a*w)/p.c := by
    refine p.hH₀.trans ?_
    have hle := p.hHV.trans h.wlo
    gcongr
  have hdiv : ((2*p.H₀/detB w w':ℕ):ℝ) ≤ 2*p.x^ε*(p.a*Nat.gcd w w'/p.c) := by
    apply (mul_le_mul_iff_left₀ hb).mp
    calc
      _ ≤ 2*(p.H₀:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*p.H₀) (detB w w')
      _ ≤ 2*(p.x^ε*(p.a*w)/p.c) := by gcongr
      _ = _ := by rw [← hprod]; ring
  rw [Nat.cast_add,Nat.cast_one,foldLoss]
  linarith

#print axioms Scales.Lpos
#print axioms Scales.Wpos
#print axioms Scales.Xpos
#print axioms Scales.xone
#print axioms Scales.cone
#print axioms period_identity
#print axioms rzero_size
#print axioms Pair.gone
#print axioms Pair.period_bounds
#print axioms peeled_scales
#print axioms Pair.fold_bound
end PrimeGap37.PreS
end

-- Target168PreSOuter.lean

/-! target168_periodfront_bilinear.md §6 (10)–(11).
An outerBand is kept as an actual complex sum; each r₀ has its own
l₀, E₂ divisibility and d support. No count of the union of all
divisors of varying l₀ is used. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG ExtS PeriodFront PeriodFront.Window PeriodFront.Bilinear

variable {ε : ℝ} (p : Scales ε)
def Scales.J := p.C₁*p.x^(2*ε)
def Scales.Xp (w w' E₁ E₂ e : ℕ) :=
  p.X*e/((p.c:ℝ)*p.a*Nat.gcd w w'*((E₁:ℝ)*E₂))^2
def Scales.Xc (w w' E₁ E₂ e : ℕ) := p.J*p.Xp w w' E₁ E₂ e

/-- External constant of (10), retaining the two profile and two
coefficient bounds. -/
def Scales.capC (C₀ : ℝ) := (5*(cap p.ψ p.χ)^3/2)*Real.sqrt C₀
def Scales.loss (C₀ : ℝ) :=
  p.capC C₀*p.B*p.Vweight*Real.sqrt 32*(p.x^ε)^2*p.J*2

theorem Scales.loss_power (C₀ : ℝ) :
    p.loss C₀ = (p.capC C₀*p.B*p.Vweight*Real.sqrt 32*p.C₁*2)*p.x^(4*ε) := by
  have h : 0 < p.x := zero_lt_one.trans_le p.xone
  have heq : (p.x^ε)^2 * p.x^(2*ε) = p.x^(4*ε) := by
    rw [← Real.rpow_mul_natCast h.le,← Real.rpow_add h]
    congr 1
    push_cast
    ring
  rw [Scales.loss, Scales.J, ← heq]
  ring

theorem Scales.capC_nn (C₀ : ℝ) : 0 ≤ p.capC C₀ := by
  have hc : 1 ≤ cap p.ψ p.χ := (cap_bounds _ _).1
  unfold Scales.capC
  positivity

theorem Scales.loss_nn (C₀ : ℝ) : 0 ≤ p.loss C₀ := by
  rw [p.loss_power C₀]
  have h := p.capC_nn C₀
  have hx := p.xone
  have hb := p.hB
  have hv := p.hVw
  have hc := p.hC
  positivity

/-- All actual arguments of S's outerBand and the matching pointwise
arithmetic assertions before the application of the analytic bound. -/
structure Block (s₁ s₂ w w' E₁ E₂ e : ℕ) where
  rs : Finset ℕ
  ds : Finset ℕ
  n₀ : ℕ → ℕ → ZMod (p.c*e)
  A : ℕ → ℕ → Points
  ρ : ℕ → ℕ → Points
  U : ℕ → ℕ → Finset ℕ
  F : ℕ → ℕ → Finset Triple
  v : ℕ → ℕ → Triple → ℂ
  m : ℕ → ℕ → ∀ d, ZMod d → ℂ
  K₀ : ℕ
  h₁ : 0 < E₁
  h₂ : 0 < E₂
  he : 0 < e
  ediv : e ∣ E₁*E₂
  pair : Pair p s₁ s₂ w w'
  classes : ds ⊆ range (p.c*e)
  rdata : ∀ r₀ ∈ rs, E₂ ∣ lzero r₀ s₁ s₂ w w' ∧
    ∃ d : ℕ, E₁ ∣ d ∧ p.R ≤ (r₀:ℝ)*d ∧ (r₀:ℝ)*d ≤ 2*p.R ∧ p.D ≤ d ∧ (d:ℝ) ≤ 2*p.D
  labels : letI : NeZero (p.c*e) := ⟨(Nat.mul_pos p.hc he).ne'⟩
           ∀ r₀ ∈ rs, ∀ d₀ ∈ ds, Label s₁ s₂ w w' E₁ E₂ p.c e p.D
            (p.Xc w w' E₁ E₂ e) p.H₀ K₀ r₀ d₀ (n₀ r₀ d₀) (A r₀ d₀) (ρ r₀ d₀)
            (U r₀ d₀) (F r₀ d₀) (v r₀ d₀) (m r₀ d₀) p.N p.B p.Vweight

variable {p} {s₁ s₂ w w' E₁ E₂ e : ℕ} (b : Block p s₁ s₂ w w' E₁ E₂ e)
include b

def Block.value : ℂ :=
  letI : NeZero (p.c*e) := ⟨(Nat.mul_pos p.hc b.he).ne'⟩
  outerBand s₁ s₂ w w' E₁ E₂ p.c e b.rs b.ds b.n₀ b.A b.ρ b.U b.F b.v b.m
    p.N p.D p.Mlong p.ψ p.χ

theorem Block.xc_bounds (heps : 0 < ε) :
    0 < p.Xp w w' E₁ E₂ e ∧ p.Xp w w' E₁ E₂ e ≤ p.Xc w w' E₁ E₂ e := by
  have hx := p.Xpos
  have hc := p.hc
  have hg := b.pair.gone
  have he := b.he
  have h₁ := b.h₁
  have h₂ := b.h₂
  have ha := p.ha
  have hX : 0 < p.Xp w w' E₁ E₂ e := by unfold Scales.Xp; positivity
  exact ⟨hX,le_mul_of_one_le_left hX.le (one_le_mul_of_one_le_of_one_le p.hC
    (Real.one_le_rpow p.xone (by positivity : 0 ≤ 2*ε)))⟩

def Block.term (_b : Block p s₁ s₂ w w' E₁ E₂ e) (C₀ : ℝ) (r₀ : ℕ) :=
  cost (p.capC C₀) ε (groupM r₀ s₁ s₂ w w' E₂) (p.D/E₁) p.B p.N
    ((p.c:ℝ)*e) p.Vweight ((2*p.H₀/detB w w'+1:ℕ):ℝ) (p.Xc w w' E₁ E₂ e)

theorem Block.term_eleven (heps : 0 < ε) (C₀ : ℝ) {r₀ : ℕ} (hr : r₀ ∈ b.rs) :
    (b.ds.card:ℝ) * b.term C₀ r₀ ≤
      p.D*p.c*p.N * (p.loss C₀ * price p.W p.L p.N p.D (Nat.gcd w w') 32 / E₁) := by
  obtain ⟨hdiv,d,_,hR,hR',hD,hD'⟩ := b.rdata r₀ hr
  have hper := b.pair.period_bounds (rzero_size p hR hR' hD hD') hdiv
  have h₁ : (1:ℝ) ≤ E₁ := by exact_mod_cast b.h₁
  have h₂ : (1:ℝ) ≤ E₂ := by exact_mod_cast b.h₂
  have he : (1:ℝ) ≤ e := by exact_mod_cast b.he
  have hE : (e:ℝ) ≤ (E₁:ℝ)*E₂ := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos b.h₁ b.h₂) b.ediv
  have h₁E : (E₁:ℝ) ≤ (E₁:ℝ)*E₂ := le_mul_of_one_le_right (Nat.cast_nonneg _) h₂
  obtain ⟨hm,hx,hmd,hsc⟩ := peeled_scales p.hx p.Lpos p.hL p.hd p.cone p.ha b.pair.gone h₁ h₂ hper
  obtain ⟨hxp,hxc⟩ := b.xc_bounds heps
  have hds : (b.ds.card:ℝ) ≤ (p.c:ℝ)*e := by
    have h := card_le_card b.classes
    rw [card_range] at h
    exact_mod_cast h
  have hj : 0 ≤ p.J := by
    unfold Scales.J
    have hc := p.hC
    have hx0 := p.xone
    positivity
  have hce := p.cone
  have hd := p.hd
  have hnn : 0 ≤ b.term C₀ r₀ :=
    cost_nonneg (p.capC_nn C₀) p.hB p.hVw p.hn (by positivity)
      (by positivity) (by positivity) (hxp.trans_le hxc)
  exact (mul_le_mul_of_nonneg_right hds hnn).trans
    (cost_eleven (p.capC_nn C₀) p.hB p.hVw p.hn hm p.Lpos p.Wpos
      (zero_lt_one.trans_le hd) (by norm_num : (1:ℝ) ≤ 32) p.ha hce b.pair.gone
      he hE h₁ h₁E h₂ p.hac (by positivity) (by norm_num : (0:ℝ) ≤ 2) hj
      hmd hsc (root_power_le p.xone hm hx heps) (b.pair.fold_bound heps) hxc le_rfl)

theorem Block.rs_bounds {r₀ : ℕ} (hr : r₀ ∈ b.rs) :
    0 < r₀ ∧ (r₀:ℝ) ≤ 2*p.R/p.D ∧ (E₁:ℝ) ≤ 2*p.D := by
  obtain ⟨_,d,hdvd,hR,hR',hD,hD'⟩ := b.rdata r₀ hr
  have hd := p.hd
  have hd0 : 0 < d := by exact_mod_cast (zero_lt_one.trans_le (hd.trans hD))
  have h0 : 0 < (r₀:ℝ) := (mul_pos_iff_of_pos_right (by positivity : 0 < (d:ℝ))).mp
    (p.hr.trans_le hR)
  exact ⟨by exact_mod_cast h0, (le_div_iff₀ (by positivity)).mpr
    (rzero_size p hR hR' hD hD').2, le_trans (by exact_mod_cast Nat.le_of_dvd hd0 hdvd) hD'⟩

theorem Block.rs_card : (b.rs.card:ℝ) ≤ 2*p.R/p.D := by
  have hsub : b.rs ⊆ Icc 1 ⌊2*p.R/p.D⌋₊ := by
    intro r hr
    have h := b.rs_bounds hr
    exact mem_Icc.mpr ⟨h.1,Nat.le_floor h.2.1⟩
  have h := card_le_card hsub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  have hd := p.hd
  have hr := p.hr
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

omit b

/-- Uniform in every dyadic group and both sets of labels. The only
external geometric premise is the cited Deligne–Katz bound for p≥19,
via the checked R5 and W4 reductions. -/
theorem outer_eleven (hDK : ExtR5.DeligneKatzRankFour 19) (heps : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : Scales ε) (s₁ s₂ w w' E₁ E₂ e : ℕ)
      (b : Block p s₁ s₂ w w' E₁ E₂ e),
      ‖b.value‖ ≤ (b.rs.card:ℝ) *
        (p.D*p.c*p.N * (p.loss C₀ * price p.W p.L p.N p.D (Nat.gcd w w') 32 / E₁)) := by
  obtain ⟨C₀,hc,h⟩ := outerBand_bound (ExtR5.all_rank_four_of_deligne_katz_nineteen hDK) ε heps
  refine ⟨C₀,hc,?_⟩
  intro p s₁ s₂ w w' E₁ E₂ e b
  let : NeZero (p.c*e) := ⟨(Nat.mul_pos p.hc b.he).ne'⟩
  have ho := h s₁ s₂ w w' E₁ E₂ p.c e b.rs b.ds b.n₀ b.A b.ρ b.U b.F b.v b.m
    p.D (p.Xc w w' E₁ E₂ e) p.N p.B p.Vweight p.Mlong p.H₀ b.K₀ p.ψ p.χ b.labels
  rw [Nat.cast_mul,mul_sum] at ho
  refine ho.trans ?_
  exact (sum_le_sum (fun r hr => b.term_eleven heps C₀ hr)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

/-- (11) in the original RcN normalization for a fixed E₁,E₂,e.
For the subsequent divisor sums use outer_eleven before counting r₀. -/
theorem outer_normalized (hDK : ExtR5.DeligneKatzRankFour 19) (heps : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : Scales ε) (s₁ s₂ w w' E₁ E₂ e : ℕ)
      (b : Block p s₁ s₂ w w' E₁ E₂ e),
      ‖b.value‖ / (p.R*p.c*p.N) ≤
        2 * (p.loss C₀ * price p.W p.L p.N p.D (Nat.gcd w w') 32 / E₁) := by
  obtain ⟨C₀,hc,h⟩ := outer_eleven hDK heps
  refine ⟨C₀,hc,?_⟩
  intro p s₁ s₂ w w' E₁ E₂ e b
  have hR := p.hr
  have hD := p.hd
  have hc' := p.hc
  have hN := p.hn
  have hp := price_nonneg (L:=p.L) (D:=p.D) (g:=(Nat.gcd w w':ℝ)) (K:=32) p.Wpos p.hn
  have hl := p.loss_nn C₀
  refine (div_le_iff₀ (by positivity)).mpr ((h p s₁ s₂ w w' E₁ E₂ e b).trans ?_)
  exact (mul_le_mul_of_nonneg_right b.rs_card (by positivity)).trans_eq
    (by field_simp)

#print axioms Scales.loss_power
#print axioms Scales.capC_nn
#print axioms Scales.loss_nn
#print axioms Block.xc_bounds
#print axioms Block.term_eleven
#print axioms Block.rs_bounds
#print axioms Block.rs_card
#print axioms outer_eleven
#print axioms outer_normalized
end PrimeGap37.PreS
end

-- Target168PreSMean.lean

/-! Bilinear §§5–6 (8), (11), (12). Only after the real majorant
has been obtained do we extend the pair sum to the entire rectangle. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtS

theorem harmonic (I : ℕ) :
    (∑ n ∈ Icc 1 I, (1:ℝ)/n) ≤ 1 + Real.log (I:ℝ) := by
  simpa using PrimeGap186.sum_card_divisors_pow_div_le_log_pow 0 I

theorem log_one_nn (I : ℕ) : 0 ≤ 1 + Real.log (I:ℝ) :=
  le_trans (by exact sum_nonneg (fun _ _ => by positivity)) (harmonic I)

theorem gcd_sum (L : ℕ) :
    (∑ w ∈ Icc 1 L, ∑ w' ∈ Icc 1 L, (Nat.gcd w w':ℝ)) ≤
      (L:ℝ)^2*(1 + Real.log (L:ℝ)) := by
  have ht : (∑ w ∈ Icc 1 L, (w.divisors.card:ℝ)) ≤ (L:ℝ)*(1 + Real.log (L:ℝ)) := by
    simpa using PrimeGap186.sum_card_divisors_pow_le_mul_log_pow 1 L
  calc
    _ ≤ ∑ w ∈ Icc 1 L, (L:ℝ)*(w.divisors.card:ℝ) := by
      exact sum_le_sum (fun w hw => ell_sum_pos (mem_Icc.mp hw).1 (fun _ h => mem_Icc.mp h))
    _ ≤ (L:ℝ)*((L:ℝ)*(1 + Real.log (L:ℝ))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    _ = _ := by ring

variable {ε : ℝ} (p : Scales ε)
def Scales.Vp := p.V/p.a
def Scales.Jw := ⌊4*p.Vp⌋₊
def Scales.raw := (p.W*Real.sqrt p.L/p.N) * unpeeledTerms p.L p.D p.X

theorem Scales.Vppos : 0 < p.Vp := div_pos p.hv (zero_lt_one.trans_le p.ha)
theorem Scales.raw_nn : 0 ≤ p.raw := by
  have hw := p.Wpos
  have hn := p.hn
  unfold Scales.raw unpeeledTerms
  positivity

theorem Scales.price_le {g : ℝ} (hg : 1 ≤ g) :
    price p.W p.L p.N p.D g 32 ≤ 6*g*p.raw := by
  have h₁ : Real.sqrt (Real.sqrt 32) ≤ 3 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num,Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩⟩)
  have h₂ : Real.sqrt g ≤ g := Real.sqrt_le_iff.mpr
    ⟨by positivity,by nlinarith⟩
  have h₃ := (Real.sqrt_le_sqrt h₂).trans h₂
  have hw := p.Wpos
  have hn := p.hn
  rw [Scales.raw, mul_left_comm (6*g)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ p.W*Real.sqrt p.L/p.N)
  unfold unpeeledTerms Scales.X
  rw [mul_add (6*g), mul_add (6*g)]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_right (by linarith : 2*Real.sqrt g ≤ 6*g) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith : 2*Real.sqrt (Real.sqrt 32) ≤ 6*g)
      (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith : 2*Real.sqrt (Real.sqrt 32) ≤ 6) h₃
        (by positivity) (by norm_num)) (by positivity)

variable {p} {s₁ s₂ w w' : ℕ}
theorem Pair.members (h : Pair p s₁ s₂ w w') :
    (w,w') ∈ Icc 1 p.Jw ×ˢ Icc 1 p.Jw := by
  have ha := p.ha
  rw [mem_product,mem_Icc,mem_Icc]
  refine ⟨⟨h.wpos,Nat.le_floor ?_⟩,⟨h.w'pos,Nat.le_floor ?_⟩⟩ <;>
    rw [Scales.Vp,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  · exact h.whi
  · exact h.w'hi

theorem pair_sum {T : Finset (ℕ × ℕ)}
    (hT : ∀ t ∈ T, Pair p s₁ s₂ t.1 t.2) :
    (∑ t ∈ T, (Nat.gcd t.1 t.2:ℝ)) ≤
      16*p.Vp^2*(1 + Real.log (p.Jw:ℝ)) := by
  have ht : T ⊆ Icc 1 p.Jw ×ˢ Icc 1 p.Jw := fun t h => (hT t h).members
  have hv := p.Vppos
  have hj : (p.Jw:ℝ) ≤ 4*p.Vp := Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ t ∈ Icc 1 p.Jw ×ˢ Icc 1 p.Jw, (Nat.gcd t.1 t.2:ℝ) :=
      sum_le_sum_of_subset_of_nonneg ht (by intros; positivity)
    _ ≤ (p.Jw:ℝ)^2*(1 + Real.log (p.Jw:ℝ)) := by rw [sum_product]; exact gcd_sum _
    _ ≤ (4*p.Vp)^2*(1 + Real.log (p.Jw:ℝ)) :=
      mul_le_mul_of_nonneg_right (by gcongr) (log_one_nn _)
    _ = _ := by ring

#print axioms harmonic
#print axioms log_one_nn
#print axioms gcd_sum
#print axioms Scales.Vppos
#print axioms Scales.raw_nn
#print axioms Scales.price_le
#print axioms Pair.members
#print axioms pair_sum
end PrimeGap37.PreS
end

-- Target168PreSDivisors.lean

/-! Bilinear §§5–6. E₂ ranges over divisors of the actual l₀(r₀).
We interchange the finite r₀- and E-sums before applying the divisor
estimate, keeping 1/E₁ and the harmonic cost. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open ExtG ExtS

abbrev Key := Σ _ : ℕ × ℕ, ℕ

def divisorKeys (I L : ℕ) : Finset Key :=
  ((Icc 1 I) ×ˢ L.divisors).sigma (fun z => (z.1*z.2).divisors)

def invE (t : Key) : ℝ := 1/(t.1.1:ℝ)

def DivCap (x U : ℝ) : Prop :=
  0 ≤ U ∧ ∀ n : ℕ, n ≠ 0 → (n:ℝ) ≤ 64*x → (n.divisors.card:ℝ) ≤ U

theorem divisor_cap {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → DivCap x (C*x^δ) := by
  obtain ⟨K,hK,h⟩ := PrimeGap186.exists_card_divisors_bound hδ
  refine ⟨K*(64:ℝ)^δ,by positivity,?_⟩
  intro x hx
  refine ⟨by positivity,?_⟩
  intro n hn hnx
  rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  exact (h n hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hnx hδ.le) hK.le)

theorem keys_sum {I L : ℕ} {x U : ℝ} (hU : DivCap x U)
    (hpos : 0 < L) (hL : (L:ℝ) ≤ 64*x) (hm : (I:ℝ)*L ≤ 64*x) :
    (∑ t ∈ divisorKeys I L, invE t) ≤ U^2*(1+Real.log (I:ℝ)) := by
  have ht := hU.2 L hpos.ne' hL
  have hu := hU.1
  rw [divisorKeys,sum_sigma,sum_product]
  calc
    _ ≤ ∑ i ∈ Icc 1 I, U^2 * (1/(i:ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      have hip : 0 < i := (mem_Icc.mp hi).1
      calc
        _ ≤ ∑ _ ∈ L.divisors, U * (1/(i:ℝ)) := by
          refine sum_le_sum fun j hj => ?_
          have hjp := Nat.pos_of_mem_divisors hj
          have hjL := Nat.le_of_dvd hpos (Nat.mem_divisors.mp hj).1
          have hiI := (mem_Icc.mp hi).2
          have hij : ((i*j:ℕ):ℝ) ≤ 64*x := by
            rw [Nat.cast_mul]
            exact le_trans (by gcongr) hm
          dsimp only [invE]
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (hU.2 _ (Nat.mul_pos hip hjp).ne' hij) (by positivity)
        _ ≤ U^2 * (1/(i:ℝ)) := by
          rw [sum_const,nsmul_eq_mul, sq, mul_assoc U U]
          exact mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic _) (sq_nonneg _)

variable {ε : ℝ} (p : Scales ε)
def Scales.I := ⌊2*p.D⌋₊
def Scales.rset :=
  (Icc 1 ⌊2*p.R/p.D⌋₊).filter (fun r : ℕ => p.R/2 ≤ (r:ℝ)*p.D)

theorem Scales.rset_card : (p.rset.card:ℝ) ≤ 2*p.R/p.D := by
  have h : p.rset.card ≤ (Icc 1 ⌊2*p.R/p.D⌋₊).card := card_filter_le _ _
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  have hd := p.hd
  have hr := p.hr
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

variable {p} {s₁ s₂ w w' E₁ E₂ e r : ℕ}
theorem Pair.lzero_bounds (h : Pair p s₁ s₂ w w') (hr : r ∈ p.rset) :
    0 < lzero r s₁ s₂ w w' ∧ (lzero r s₁ s₂ w w':ℝ) ≤ 64*p.x ∧
    (p.I:ℝ)*lzero r s₁ s₂ w w' ≤ 64*p.x := by
  obtain ⟨hmem,hl⟩ := mem_filter.mp hr
  have hd := p.hd
  have hr0 := p.hr
  have hhi : (r:ℝ)*p.D ≤ 2*p.R :=
    (le_div_iff₀ (by positivity)).mp ((Nat.cast_le.mpr (mem_Icc.mp hmem).2).trans
      (Nat.floor_le (by positivity)))
  have hp := h.period_bounds ⟨hl,hhi⟩ (one_dvd _)
  change p.L/32 ≤ ((lzero r s₁ s₂ w w'/1:ℕ):ℝ)*_ ∧
    ((lzero r s₁ s₂ w w'/1:ℕ):ℝ)*_ ≤ 32*p.L at hp
  rw [Nat.div_one,Nat.cast_one,mul_one] at hp
  have ha := p.ha
  have hc := p.cone
  have hg := h.gone
  have hx := p.xone
  have hle : p.D ≤ p.D*(p.c:ℝ)^2*p.a*Nat.gcd w w' := by
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ p.D) (one_le_pow₀ hc (n:=2))).trans
      ((le_mul_of_one_le_right (by positivity) ha).trans (le_mul_of_one_le_right (by positivity) hg))
  have hmax : (lzero r s₁ s₂ w w':ℝ)*p.D ≤ 32*p.x :=
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans
      (hp.2.trans (mul_le_mul_of_nonneg_left p.hL (by norm_num)))
  have hI : (p.I:ℝ) ≤ 2*p.D := Nat.floor_le (by positivity)
  refine ⟨?_,?_,?_⟩
  · by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,zero_mul] at hp
    linarith [p.Lpos]
  · exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hd).trans (hmax.trans (by linarith))
  · exact (mul_le_mul_of_nonneg_right hI (Nat.cast_nonneg _)).trans (by linarith)

theorem Block.members (b : Block p s₁ s₂ w w' E₁ E₂ e) (hr : r ∈ b.rs) :
    r ∈ p.rset ∧ (⟨(E₁,E₂),e⟩ : Key) ∈ divisorKeys p.I (lzero r s₁ s₂ w w') := by
  obtain ⟨hr0,hr1,hI⟩ := b.rs_bounds hr
  obtain ⟨h₂,d,_,hR,hR',hD,hD'⟩ := b.rdata r hr
  have hmem : r ∈ p.rset := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hr0,Nat.le_floor hr1⟩,(rzero_size p hR hR' hD hD').1⟩
  exact ⟨hmem,mem_sigma.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨b.h₁,Nat.le_floor hI⟩,
    Nat.mem_divisors.mpr ⟨h₂,(b.pair.lzero_bounds hmem).1.ne'⟩⟩,
    Nat.mem_divisors.mpr ⟨b.ediv,(Nat.mul_pos b.h₁ b.h₂).ne'⟩⟩⟩

#print axioms divisor_cap
#print axioms keys_sum
#print axioms Scales.rset_card
#print axioms Pair.lzero_bounds
#print axioms Block.members
end PrimeGap37.PreS
end

-- Target168PreSFamily.lean

/-! The actual μ(e)-weighted finite nonzero band in bilinear §§5–6.
All three key components are retained. The r₀ sets can vary with
(E₁,E₂,e) and the congruence, frequency and d sets stay in outerBand. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS

variable {ε : ℝ} (p : Scales ε)
structure Family (s₁ s₂ w w' : ℕ) where
  pair : Pair p s₁ s₂ w w'
  keys : Finset Key
  block : ∀ t : {t // t ∈ keys}, Block p s₁ s₂ w w' t.val.1.1 t.val.1.2 t.val.2

variable {p} {s₁ s₂ w w' : ℕ} (f : Family p s₁ s₂ w w')

def Family.value : ℂ :=
  ∑ t ∈ f.keys.attach, (ArithmeticFunction.moebius t.val.2 : ℂ) * (f.block t).value

def Family.mass :=
  ∑ t ∈ f.keys.attach, ((f.block t).rs.card:ℝ) * invE t.val

theorem Family.mass_swap :
    f.mass = ∑ r ∈ p.rset, ∑ t ∈ f.keys.attach.filter (fun t => r ∈ (f.block t).rs),
      invE t.val := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun t _ => ?_)
  rw [← sum_filter]
  have heq : p.rset.filter (fun r => r ∈ (f.block t).rs) = (f.block t).rs := by
    ext r
    exact mem_filter.trans (and_iff_right_of_imp (fun h => ((f.block t).members h).1))
  rw [heq,sum_const,nsmul_eq_mul]

theorem Family.mass_bound {U : ℝ} (hU : DivCap p.x U) :
    f.mass ≤ (2*p.R/p.D) * (U^2*(1+Real.log (p.I:ℝ))) := by
  rw [f.mass_swap]
  calc
    _ ≤ ∑ _ ∈ p.rset, U^2*(1+Real.log (p.I:ℝ)) := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hl,hl',hm⟩ := f.pair.lzero_bounds hr
      refine le_trans ?_ (keys_sum hU hl hl' hm)
      let T := f.keys.attach.filter (fun t => r ∈ (f.block t).rs)
      have hin : T.image Subtype.val ⊆ divisorKeys p.I (lzero r s₁ s₂ w w') := by
        intro k hk
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
        exact ((f.block t).members (mem_filter.mp ht).2).2
      have hh : (∑ k ∈ T.image Subtype.val, invE k) = ∑ t ∈ T, invE t.val :=
        sum_image Subtype.val_injective.injOn
      exact hh.symm.trans_le (sum_le_sum_of_subset_of_nonneg hin
        (fun i _ _ => by unfold invE; positivity))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right p.rset_card (mul_nonneg (sq_nonneg _) (log_one_nn _))

theorem family_eleven (hDK : ExtR5.DeligneKatzRankFour 19) (heps : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : Scales ε) (U : ℝ), DivCap p.x U →
      ∀ (s₁ s₂ w w' : ℕ) (f : Family p s₁ s₂ w w'),
      ‖f.value‖ ≤ p.R*p.c*p.N * (2*p.loss C₀*U^2*(1+Real.log (p.I:ℝ)) *
        price p.W p.L p.N p.D (Nat.gcd w w') 32) := by
  obtain ⟨C₀,hc,h⟩ := outer_eleven hDK heps
  refine ⟨C₀,hc,?_⟩
  intro p U hu s₁ s₂ w w' f
  have hd := p.hd
  have hn := p.hn
  have hprice := price_nonneg (L:=p.L) (D:=p.D) (g:=(Nat.gcd w w':ℝ)) (K:=32) p.Wpos p.hn
  have hLoss := p.loss_nn C₀
  let A := p.D*p.c*p.N * (p.loss C₀*price p.W p.L p.N p.D (Nat.gcd w w') 32)
  have ha : 0 ≤ A := by unfold A; positivity
  calc
    ‖f.value‖ ≤ f.mass * A := by
      unfold Family.value Family.mass
      rw [sum_mul]
      refine norm_sum_le_of_le _ (fun t _ => ?_)
      rw [norm_mul]
      have hmu : ‖(ArithmeticFunction.moebius t.val.2 : ℂ)‖ ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=t.val.2)
      refine (mul_le_of_le_one_left (norm_nonneg _) hmu).trans ?_
      refine (h p s₁ s₂ w w' _ _ _ (f.block t)).trans_eq ?_
      unfold invE A
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (f.mass_bound hu) ha).trans_eq ?_
      unfold A
      field_simp

#print axioms Family.mass_swap
#print axioms Family.mass_bound
#print axioms family_eleven
end PrimeGap37.PreS
end

-- Target168PreSPair.lean

/-! The nonzero sum for one (s₁,s₂,line) with all (w,w') satisfying
the original support conditions. The denominator R(V')² cN is
the one at the end of bilinear §4. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS

variable {ε : ℝ} (p : Scales ε)
structure Line (s₁ s₂ : ℕ) where
  pairs : Finset (ℕ × ℕ)
  family : ∀ t : {t // t ∈ pairs}, Family p s₁ s₂ t.val.1 t.val.2

def Scales.normScale := p.R*p.Vp^2*p.c*p.N
def Scales.pairCost (U C₀ : ℝ) :=
  192*p.loss C₀*U^2*(1+Real.log (p.I:ℝ))*(1+Real.log (p.Jw:ℝ))*p.raw

theorem Scales.normScale_pos : 0 < p.normScale := by
  have hr := p.hr
  have hv := p.Vppos
  have hc := p.hc
  have hn := p.hn
  unfold Scales.normScale
  positivity

variable {p} {s₁ s₂ : ℕ} (l : Line p s₁ s₂)
def Line.value := ∑ z ∈ l.pairs.attach, (l.family z).value

theorem Line.mean :
    (∑ z ∈ l.pairs.attach, (Nat.gcd z.val.1 z.val.2:ℝ)) ≤
      16*p.Vp^2*(1+Real.log (p.Jw:ℝ)) := by
  rw [sum_attach l.pairs (fun z => (Nat.gcd z.1 z.2:ℝ))]
  exact pair_sum (s₁:=s₁) (s₂:=s₂) (fun t h => (l.family ⟨t,h⟩).pair)

theorem line_eleven (hDK : ExtR5.DeligneKatzRankFour 19) (heps : 0 < ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : Scales ε) (U : ℝ), DivCap p.x U →
      ∀ (s₁ s₂ : ℕ) (l : Line p s₁ s₂),
      ‖l.value‖ / p.normScale ≤ p.pairCost U C₀ := by
  obtain ⟨C₀,hc,h⟩ := family_eleven hDK heps
  refine ⟨C₀,hc,?_⟩
  intro p U hu s₁ s₂ l
  have hr := p.hr
  have hn := p.hn
  have ha := p.loss_nn C₀
  have hl := log_one_nn p.I
  have hw := p.raw_nn
  let A := p.R*p.c*p.N * (2*p.loss C₀*U^2*(1+Real.log (p.I:ℝ)))
  have hA : 0 ≤ A := by unfold A; positivity
  refine (div_le_iff₀ p.normScale_pos).mpr ?_
  calc
    ‖l.value‖ ≤ ∑ z ∈ l.pairs.attach, A*(6*p.raw)*(Nat.gcd z.val.1 z.val.2:ℝ) := by
      refine norm_sum_le_of_le _ (fun z _ => ?_)
      refine (h p U hu s₁ s₂ _ _ (l.family z)).trans ?_
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_left (p.price_le (l.family z).pair.gone) hA).trans_eq ?_
      ring
    _ ≤ A*(6*p.raw)*(16*p.Vp^2*(1+Real.log (p.Jw:ℝ))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left l.mean (by positivity)
    _ = _ := by unfold A Scales.normScale Scales.pairCost; ring

#print axioms Scales.normScale_pos
#print axioms Line.mean
#print axioms line_eleven
end PrimeGap37.PreS
end

-- Target168PreSPowers.lean

/-! Bilinear §§2,6. The unpeeled expression from (11) is evaluated
at the powers of the actual dyadic lengths before using (12). -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Bilinear ExtS

structure Dyadic (p : Scales drift) where
  γ : ℝ
  t : ℝ
  σ : ℝ
  v : ℝ
  b : ℝ
  t' : ℝ
  σ' : ℝ
  v' : ℝ
  b' : ℝ
  hinput : Input t γ σ v b
  hbox : Box t σ v b t' σ' v' b'
  hN : p.N = p.x^γ
  hR : p.R = p.x^(γ-σ')
  hQ : p.Q = p.x^(t'-γ+σ')
  hH : p.H = p.x^(2*t'-1+σ')
  hV : p.V = p.x^v'
  hD : p.D = p.x^b'

variable {p : Scales drift} (d : Dyadic p)

theorem Dyadic.period_power : p.L = p.x^(period d.t' d.γ d.σ' d.v') := by
  have hx := zero_lt_one.trans_le p.xone
  rw [Scales.L,d.hR,d.hQ,d.hV,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,
    ← Real.rpow_add hx]
  congr 1
  unfold period
  push_cast
  ring

theorem Dyadic.raw_power :
    let h := 2*d.t'-1+d.σ'
    let u := period d.t' d.γ d.σ' d.v'
    let P := u+h+d.v'-d.γ
    let C := u/2+h+d.v'-d.γ
    p.raw = p.x^(C+(d.b'-P)/2) + p.x^(C+(u-3*d.b')/4) + p.x^(C+(u-d.b')/4-P/2) := by
  intro h u P C
  have hx := zero_lt_one.trans_le p.xone
  have hw : p.W = p.x^(h+d.v') := by rw [Scales.W,d.hH,d.hV,← Real.rpow_add hx]
  have hL : p.L = p.x^u := d.period_power
  have hX : p.X = p.x^P := by
    rw [Scales.X,hw,hL,d.hN,← Real.rpow_add hx,← Real.rpow_sub hx]
    congr 1
    unfold P
    ring
  have hC : p.W*Real.sqrt p.L/p.N = p.x^C := by
    rw [hw,hL,d.hN,Real.sqrt_eq_rpow,← Real.rpow_mul hx.le,← Real.rpow_add hx,← Real.rpow_sub hx]
    congr 1
    unfold C
    ring
  rw [Scales.raw,hC,unpeeledTerms,hL,hX,d.hD,mul_add,mul_add]
  simp only [Real.sqrt_eq_rpow,← Real.rpow_sub hx,← Real.rpow_mul hx.le,← Real.rpow_add hx]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> congr 1 <;> ring

include d
theorem Dyadic.raw_twelve :
    p.x^(4*drift) * p.raw ≤ 3 * p.x^(-0.000001 + 32*drift) := by
  rw [d.raw_power]
  exact twelve_of_box p.xone d.hinput d.hbox

theorem Dyadic.short_upper : p.V ≤ p.x ∧ p.D ≤ p.x := by
  have z := shifted d.hinput d.hbox
  obtain ⟨_,hdelta,hs,_,_,_,_,_⟩ := z
  have ht := (abs_le.mp d.hbox.dt).1
  have hv := (abs_le.mp d.hbox.dv).1
  rw [d.hD,d.hV]
  constructor
  · refine (Real.rpow_le_rpow_of_exponent_le p.xone (show d.v' ≤ 1 from ?_)).trans_eq
      (Real.rpow_one _)
    have hb := d.hbox.bp
    have hg := d.hinput.gu
    have htl := d.hinput.tl
    unfold drift at *
    linarith
  · refine (Real.rpow_le_rpow_of_exponent_le p.xone (show d.b' ≤ 1 from ?_)).trans_eq
      (Real.rpow_one _)
    have hh := d.hinput.vh
    have hsl := d.hinput.sl
    have hg := d.hinput.gu
    have htl := d.hinput.tl
    unfold drift at *
    linarith

#print axioms Dyadic.period_power
#print axioms Dyadic.raw_power
#print axioms Dyadic.raw_twelve
#print axioms Dyadic.short_upper
end PrimeGap37.PreS
end

-- Target168PreSCost.lean

/-! Bilinear §6 (12) for the actual nonzero finite sum.
Both logarithms and both divisor counts are paid explicitly. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Bilinear ExtS

theorem drift_pos : 0 < drift := by unfold drift; norm_num

theorem log_cap {n : ℕ} {x : ℝ} (hx : 32 ≤ x) (hn : (n:ℝ) ≤ 4*x) :
    1 + Real.log (n:ℝ) ≤ (1+2/drift)*x^drift := by
  have he := drift_pos
  have hx' : 1 ≤ x := by linarith
  have hn' : (n:ℝ) ≤ x^2 := hn.trans (by nlinarith)
  have hpow : (n:ℝ)^(drift/2) ≤ x^drift := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hn' (by positivity : 0 ≤ drift/2)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ x)]
    congr 1
    push_cast
    ring
  rw [add_mul,one_mul]
  apply add_le_add (Real.one_le_rpow hx' he.le)
  exact (Real.log_le_rpow_div (Nat.cast_nonneg n) (by positivity : 0 < drift/2)).trans
    ((div_le_div_of_nonneg_right hpow (by positivity)).trans_eq (by ring))

variable (p : Scales drift)
def Scales.constant (K C₀ : ℝ) :=
  576*(p.capC C₀*p.B*p.Vweight*Real.sqrt 32*p.C₁*2)*K^2*(1+2/drift)^2

variable {p} (d : Dyadic p)
include d
theorem Dyadic.log_bounds :
    1+Real.log (p.I:ℝ) ≤ (1+2/drift)*p.x^drift ∧
    1+Real.log (p.Jw:ℝ) ≤ (1+2/drift)*p.x^drift := by
  have hd := p.hd
  have hv := p.Vppos
  have hl : p.Vp ≤ p.V := div_le_self p.hv.le p.ha
  refine ⟨log_cap p.hx ?_,log_cap p.hx ?_⟩
  · exact le_trans (Nat.floor_le (by positivity : 0 ≤ 2*p.D)) (by linarith [d.short_upper.2])
  · exact le_trans (Nat.floor_le (by positivity : 0 ≤ 4*p.Vp))
      (by linarith [d.short_upper.1])

theorem Dyadic.pair_twelve (K C₀ : ℝ) :
    p.pairCost (K*p.x^drift) C₀ ≤
      p.constant K C₀ * p.x^(-0.000001 + 36*drift) := by
  obtain ⟨hi,hj⟩ := d.log_bounds
  have he := drift_pos
  have hx := zero_lt_one.trans_le p.xone
  have hn := p.loss_nn C₀
  have hr := p.raw_nn
  have hj0 := log_one_nn p.Jw
  have hc : 0 ≤ p.constant K C₀ := by
    have ha := p.capC_nn C₀
    have hb := p.hB
    have hV := p.hVw
    have hC := p.hC
    unfold Scales.constant
    positivity
  have hp : (p.x^drift)^4 = p.x^(4*drift) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ 192*p.loss C₀*(K*p.x^drift)^2*((1+2/drift)*p.x^drift)*
        ((1+2/drift)*p.x^drift)*p.raw := by
      unfold Scales.pairCost
      gcongr
    _ = (p.constant K C₀ / 3 * p.x^(4*drift)) * (p.x^(4*drift) * p.raw) := by
      rw [p.loss_power,Scales.constant,← hp]
      ring
    _ ≤ (p.constant K C₀ / 3 * p.x^(4*drift)) * (3*p.x^(-0.000001+32*drift)) :=
      mul_le_mul_of_nonneg_left d.raw_twelve (by positivity)
    _ = _ := by
      have h : -0.000001 + 36*drift = 4*drift + (-0.000001 + 32*drift) := by ring
      rw [h, Real.rpow_add hx (4*drift) (-0.000001 + 32*drift)]
      ring

omit d
theorem line_twelve (hDK : ExtR5.DeligneKatzRankFour 19) :
    ∃ C₀ K : ℝ, 0 < C₀ ∧ 0 < K ∧ ∀ (p : Scales drift), Dyadic p →
      ∀ (s₁ s₂ : ℕ) (l : Line p s₁ s₂),
      ‖l.value‖ / p.normScale ≤ p.constant K C₀ * p.x^(-0.000001 + 36*drift) := by
  obtain ⟨C₀,hc,h⟩ := line_eleven hDK drift_pos
  obtain ⟨K,hK,hU⟩ := divisor_cap drift_pos
  refine ⟨C₀,K,hc,hK,?_⟩
  intro p d s₁ s₂ l
  exact (h p _ (hU _ p.xone) s₁ s₂ l).trans (d.pair_twelve K C₀)

#print axioms drift_pos
#print axioms log_cap
#print axioms Dyadic.log_bounds
#print axioms Dyadic.pair_twelve
#print axioms line_twelve
end PrimeGap37.PreS
end
