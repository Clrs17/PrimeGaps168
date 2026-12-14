import Target168ExtVPeel

/-! `research/dhl37/target168_rough_inverse.md` §8, with
`research/dhl37/target168_rough_continuous.md` §2 and
`research/dhl37/target168_periodfront_rows.md` §§1,5.

Package V, part 3: the three-smooth statement handed to package Y.

For one fixed box and one fixed row 0–14, the eighteen terms of the
three-smooth sum (the two central terms and the eight density columns with two
terms each) are summed over the finite family of peeled divisor data of that
box.  Each term is `x` to the actual exponent of
`target168_rough_continuous.md` §2 — `RoughPeel.actual` for the sixteen
non-central terms, the central power plus the common divisor cost `A/(Pb^{5/2})`
for the two central ones — with both retreats `3ε/2` charged.  The result is
the fixed saving `x^{-δ}` times the sum of the summable weights `x^{-paid}`
which pay the radical `b^{-14/9}`, the high valuation `(P/A)^{-17/36}`, the
outer factor `g`, the shared factor `e`, `e_s` and the dyadic shell `z`.

The analytic estimates producing these exponents (package H for the unit
average, package W6 for the shared sixth trace) are not proved here; this
module performs the summation step that consumes them. -/

open Finset
noncomputable section
namespace PrimeGap37.ExtV
open PrimeGap37.RoughPeel
open PrimeGap37.RoughContinuous
open PrimeGap37.SixthRows

/-- One peeled divisor datum of a box, in `log_x` exponents: the three removed
frequency factors (`A` = product of the radicals, `B` = radical of `P_raw`,
`P` = `P_raw`), the clipping loss `L` of the first factor, the outer factor
`g` (`G`), the shared factor `e` (`E`), its `g`-part `e_s = e/(e,g)` (`Es`)
and the dyadic frequency shell `z`. -/
structure Peeled where
  A : ℝ
  B : ℝ
  P : ℝ
  L : ℝ
  G : ℝ
  E : ℝ
  Es : ℝ
  z : ℝ

/-- The conditions of `target168_rough_continuous.md` §2 on one peeled datum.
They are delivered from the actual integer factors by package T; `Es ≥ 0` is
`e_s = e/(e,g) ≥ 1`. -/
structure PeeledOK (p : Peeled) : Prop where
  rad : p.A ≤ 3 * p.B
  high : p.A ≤ p.P
  peelLow : 0 ≤ p.L
  peelHigh : p.L ≤ p.B
  outer : 0 ≤ p.G
  shared : 0 ≤ p.E
  es : 0 ≤ p.Es

/-- The eighteen terms of one box: the two central terms of
`target168_periodfront_rows.md` §1 and the eight density columns of
`target168_rough_continuous.md` §2 with the two second-width flags. -/
inductive Term where
  | centre1
  | centre2
  | density (j : Row) (r : Bool)

/-- The exponent of one term of one peeled datum, with both retreats. -/
def termExp (q m v d s : ℝ) (t : Term) (p : Peeled) : ℝ :=
  match t with
  | .centre1 => (m + 3 * q + s) / 2 - 1 + (p.A - p.P - 5 * p.B / 2) + 3 * truncEps / 2
  | .centre2 => m + 3 * q / 2 - 1 + (p.A - p.P - 5 * p.B / 2) + 3 * truncEps / 2
  | .density j r =>
      actual j r q m v d p.A p.B p.P p.L p.G p.E p.Es p.z + 3 * truncEps / 2

/-- The summable weight of one term of one peeled datum. -/
def paidOf (t : Term) (p : Peeled) : ℝ :=
  match t with
  | .centre1 => 5 * p.B / 2 + (p.P - p.A)
  | .centre2 => 5 * p.B / 2 + (p.P - p.A)
  | .density _ _ => paid p.A p.B p.P p.G p.E p.Es p.z

/-- The fixed saving `δ = 25·10⁻⁶ − 3ε/2` left after both retreats. -/
def saving : ℝ := 25e-6 - 3 * truncEps / 2

theorem saving_pos : 0 < saving := by
  unfold saving
  have h := retreat_margin
  linarith

theorem paidOf_nonneg {t : Term} {p : Peeled} (hp : PeeledOK p) : 0 ≤ paidOf t p := by
  have hB : 0 ≤ p.B := le_trans hp.peelLow hp.peelHigh
  cases t with
  | centre1 => simp only [paidOf]; linarith [hp.high]
  | centre2 => simp only [paidOf]; linarith [hp.high]
  | density _ _ =>
      simp only [paidOf]
      exact paid_nonneg hB hp.high hp.outer hp.shared hp.es

/-- Each of the eighteen terms of one peeled datum is at most `-δ` minus its
summable weight. -/
theorem term_le {H u s l q m v d : ℝ} (hw : Shape H u s) (hb : Box H u s l q m v d)
    (t : Term) {p : Peeled} (hp : PeeledOK p) :
    termExp q m v d s t p ≤ -saving - paidOf t p := by
  have hrel := hb.relaxed hw
  cases t with
  | density j r =>
    have h : actual j r q m v d p.A p.B p.P p.L p.G p.E p.Es p.z + 3 * truncEps / 2 ≤
        -25e-6 - paid p.A p.B p.P p.G p.E p.Es p.z + 3 * truncEps / 2 :=
      (three_smooth_terms j r hw hb.level hb.modulus hb.short hb.firstUpper hb.firstLower
        hrel hp.rad hp.high hp.peelLow hp.peelHigh hp.outer hp.shared).1
    simp only [termExp, paidOf, saving]
    linarith
  | centre1 =>
    have h : (m + 3 * q + s) / 2 - 1 + (p.A - p.P - 5 * p.B / 2) ≤
        -25e-6 - (5 * p.B / 2 + (p.P - p.A)) :=
      central_paid hw hb.level hb.modulus hb.short hb.firstUpper hb.firstLower hrel
        hp.rad hp.high (Or.inl rfl)
    simp only [termExp, paidOf, saving]
    linarith
  | centre2 =>
    have h : m + 3 * q / 2 - 1 + (p.A - p.P - 5 * p.B / 2) ≤
        -25e-6 - (5 * p.B / 2 + (p.P - p.A)) :=
      central_paid hw hb.level hb.modulus hb.short hb.firstUpper hb.firstLower hrel
        hp.rad hp.high (Or.inr rfl)
    simp only [termExp, paidOf, saving]
    linarith

/-- The three-smooth statement for one box: for each of the eighteen terms, the
sum over the peeled divisor data of the box is at most `x^{-δ}` times the sum of
the summable weights. -/
theorem three_smooth_sum {H u s l q m v d : ℝ}
    (hw : Shape H u s) (hb : Box H u s l q m v d)
    (data : Finset Peeled) (hdata : ∀ p ∈ data, PeeledOK p) (t : Term)
    {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ data, x ^ (termExp q m v d s t p) ≤
      x ^ (-saving) * ∑ p ∈ data, x ^ (-paidOf t p) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  calc ∑ p ∈ data, x ^ (termExp q m v d s t p)
      ≤ ∑ p ∈ data, x ^ (-saving - paidOf t p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact Real.rpow_le_rpow_of_exponent_le hx (term_le hw hb t (hdata p hp))
    _ = ∑ p ∈ data, x ^ (-saving) * x ^ (-paidOf t p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [sub_eq_add_neg, Real.rpow_add hx0]
    _ = x ^ (-saving) * ∑ p ∈ data, x ^ (-paidOf t p) := by
        rw [← Finset.mul_sum]

/-- The same bound with the weights replaced by their number. -/
theorem three_smooth_sum_card {H u s l q m v d : ℝ}
    (hw : Shape H u s) (hb : Box H u s l q m v d)
    (data : Finset Peeled) (hdata : ∀ p ∈ data, PeeledOK p) (t : Term)
    {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ data, x ^ (termExp q m v d s t p) ≤ (data.card : ℝ) * x ^ (-saving) := by
  have h1 := three_smooth_sum hw hb data hdata t hx
  have h2 : ∑ p ∈ data, x ^ (-paidOf t p) ≤ (data.card : ℝ) := by
    calc ∑ p ∈ data, x ^ (-paidOf t p)
        ≤ ∑ _p ∈ data, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hnn : 0 ≤ paidOf t p := paidOf_nonneg (hdata p hp)
          have hle : x ^ (-paidOf t p) ≤ x ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx (by linarith)
          simpa using hle
      _ = (data.card : ℝ) := by simp
  have hx0 : 0 ≤ x ^ (-saving) := Real.rpow_nonneg (le_trans zero_le_one hx) (-saving)
  calc ∑ p ∈ data, x ^ (termExp q m v d s t p)
      ≤ x ^ (-saving) * ∑ p ∈ data, x ^ (-paidOf t p) := h1
    _ ≤ x ^ (-saving) * (data.card : ℝ) := mul_le_mul_of_nonneg_left h2 hx0
    _ = (data.card : ℝ) * x ^ (-saving) := by ring

/-- The same statement on the actual rows 0–14 of `RoughSchedule.grid`. -/
theorem three_smooth_rows_sum (r : RoughSchedule.Row) (hr : r ∈ RoughSchedule.grid)
    (h14 : r.1 ≤ 534000) {l q m v d : ℝ} {data : Finset Peeled}
    (hdata : ∀ p ∈ data, PeeledOK p) (t : Term) {x : ℝ} (hx : 1 ≤ x)
    (hls : l ≤ RoughSchedule.read r.1) (hq : q ≤ l + 5e-6)
    (hm : m ≤ RoughSchedule.read r.2.2.1 + 1e-6)
    (hv : v ≤ RoughSchedule.read r.2.2.2.2 + 1e-6)
    (hd : RoughSchedule.read r.2.2.2.2 - (RoughSchedule.read r.1 - l) / 3 - 5e-6 ≤ v)
    (he : Width (RoughSchedule.read r.1) (RoughSchedule.read r.2.2.1)
      (RoughSchedule.read r.2.2.2.2) l m d) :
    ∑ p ∈ data, x ^ (termExp q m v d (RoughSchedule.read r.2.2.2.2) t p) ≤
      x ^ (-saving) * ∑ p ∈ data, x ^ (-paidOf t p) := by
  have hw := RoughSchedule.sixth_shape r hr h14
  exact three_smooth_sum hw ⟨hls, hq, hm, hv, hd, he⟩ data hdata t hx

#print axioms saving_pos
#print axioms paidOf_nonneg
#print axioms term_le
#print axioms three_smooth_sum
#print axioms three_smooth_sum_card
#print axioms three_smooth_rows_sum
end PrimeGap37.ExtV
end
