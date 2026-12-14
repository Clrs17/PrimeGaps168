import Target168RoughPeel
import Target168RoughSchedule

/-! `research/dhl37/target168_periodfront_rows.md` §§1,5 and
`research/dhl37/target168_rough_continuous.md` §§1–2.

Package V, part 2.  The exponent arithmetic that takes the moving-row estimate
of the shared sixth trace to the per-box mean: the total prefactor
`Q A √H_b/(x H₀ b²)`, the square root of `T₂`, the substitutions
`U = Q/(bVg)`, `W = Vg`, the two retreats `3ε/4 + 3ε/4`, the two central terms
with the common divisor cost `A/(P b^{5/2})`, and the pre-square-root loss
`g^{-5/3} e^{-1/6} e_s^{-5/6}`.

All exponents are `log_x` exponents and the objects `density`, `actual`,
`paid`, `Shape`, `Width`, `Relaxed`, `ZeroFreq` are the existing ones of
`RoughPeel`, `RoughContinuous` and `SixthRows`; nothing is redefined. -/

noncomputable section
namespace PrimeGap37.ExtV
open PrimeGap37.RoughPeel
open PrimeGap37.RoughContinuous
open PrimeGap37.SixthRows

/-- The actual three-frequency truncation `ε = 10⁻⁸` of
`target168_rough_inverse.md` §8. -/
def truncEps : ℝ := 1 / 100000000

/-! ### The prefactor and the moving-row term, in `log_x` exponents -/

/-- `log_x H₀` with `H₀ = Q³M/x` (`target168_periodfront_rows.md` §1). -/
def logH0 (q m : ℝ) : ℝ := 3 * q + m - 1

/-- `log_x H_b` with `H_b = x^{3ε/2} H₀/P`. -/
def logHb (q m P ε : ℝ) : ℝ := 3 * ε / 2 + logH0 q m - P

/-- `log_x` of the total prefactor `Q A √H_b/(x H₀ b²)`. -/
def prefactorExp (q m A B P ε : ℝ) : ℝ :=
  q + A + logHb q m P ε / 2 - 1 - logH0 q m - 2 * B

/-- `log_x` of the moving-row term
`V²U³√W M r_C e^{-1/2} e_s^{-5/6} [M²(1+eM²/W) d_e]^{1/6}` of
`target168_periodfront_rows.md` §5 (the cited `e^{-1/2}` relaxation of
`e^{-2/3}`), with the shell weight `rc`, the second-width flag `r` and the
density column `D`. -/
def outerExp (v' U' W' m E Es rc : ℝ) (r : Bool) (D : ℝ) : ℝ :=
  2 * v' + 3 * U' + W' / 2 + m + rc - E / 2 - 5 * Es / 6 +
    (2 * m + (if r then E + 2 * m - W' else 0) + D) / 6

/-- `target168_periodfront_rows.md` §5 and `target168_rough_continuous.md` §2:
multiplying the prefactor by the square root of the moving-row term, with
`U = Q/(bVg)`, `W = Vg`, `v' = v - L` and the shell weight bounded by
`x^{min(z,-2z)}`, gives exactly `RoughPeel.actual` plus the retreat `3ε/4`
coming from `√H_b = x^{3ε/4} √(H₀/P)`. -/
theorem peel_identity (j : Row) (r : Bool) (q m v d A B P L G E Es z ε : ℝ) :
    prefactorExp q m A B P ε +
      outerExp (v - L) (q - v - B + L - G) (v - L + G) m E Es (min z (-2 * z)) r
        (density m (q - v - B + L - G) (v - L + G)
          (1 + (q - v - B + L - G) - 2 * q - m + P - B + z) E G B d j) / 2 =
      actual j r q m v d A B P L G E Es z + 3 * ε / 4 := by
  cases j <;> cases r <;>
    simp only [actual, density, prefactorExp, outerExp, logHb, logH0,
      ite_true] <;> ring

/-! ### The two retreats -/

/-- The second retreat: the shell weight at `K' = x^{-3ε/2}K` costs `3ε/2`
before the square root, i.e. `3ε/4` in the exponent of
`target168_periodfront_rows.md` §5. -/
theorem shell_shift {z ε : ℝ} (hε : 0 ≤ ε) :
    min (z + 3 * ε / 2) (-2 * (z + 3 * ε / 2)) / 2 ≤ min z (-2 * z) / 2 + 3 * ε / 4 := by
  have h1 : min (z + 3 * ε / 2) (-2 * (z + 3 * ε / 2)) ≤ min z (-2 * z) + 3 * ε / 2 := by
    rcases le_total z (-2 * z) with h | h
    · rw [min_eq_left h]
      linarith [min_le_left (z + 3 * ε / 2) (-2 * (z + 3 * ε / 2))]
    · rw [min_eq_right h]
      linarith [min_le_right (z + 3 * ε / 2) (-2 * (z + 3 * ε / 2))]
  linarith

/-- The two retreats together are `3ε/2`. -/
theorem retreat_total (ε : ℝ) : 3 * ε / 4 + 3 * ε / 4 = 3 * ε / 2 := by ring

/-- With `ε = 10⁻⁸` the two retreats are smaller than the `25·10⁻⁶` margin of
`target168_rough_continuous.md` §1. -/
theorem retreat_margin : 3 * truncEps / 2 < 25e-6 := by
  unfold truncEps
  norm_num

/-! ### The two central terms with the common divisor cost -/

/-- `target168_periodfront_rows.md` §1 and `target168_rough_continuous.md` §2:
each central power, plus the common divisor cost `A/(P b^{5/2})`, is at most
`-25·10⁻⁶` minus the summable part `5B/2 + (P-A)`. -/
theorem central_paid {H u s l q m v d A B P P₀ : ℝ}
    (hw : Shape H u s) (hls : l ≤ H) (hq : q ≤ l + 5e-6) (hm : m ≤ u + 1e-6)
    (hv : v ≤ s + 1e-6) (hd : s - (H - l) / 3 - 5e-6 ≤ v) (he : Relaxed H s l m d)
    (ha : A ≤ 3 * B) (hp : A ≤ P) (hz : ZeroFreq q m s P₀) :
    P₀ + (A - P - 5 * B / 2) ≤ -25e-6 - (5 * B / 2 + (P - A)) := by
  have hc : P₀ ≤ -25e-6 := continuous hw hls hq hm hv hd he (.inl hz)
  have hr := (rad_loss P A B ha hp).1
  linarith

/-! ### The eighteen powers of one box, with both retreats -/

/-- The sixteen non-central powers (eight density columns, two terms each) and
the two central powers of one box, with both retreats `3ε/2` charged. -/
theorem three_smooth_terms (j : Row) (r : Bool) {H u s l q m v d A B P L G E Es z : ℝ}
    (hw : Shape H u s) (hls : l ≤ H) (hq : q ≤ l + 5e-6) (hm : m ≤ u + 1e-6)
    (hv : v ≤ s + 1e-6) (hd : s - (H - l) / 3 - 5e-6 ≤ v) (he : Relaxed H s l m d)
    (ha : A ≤ 3 * B) (hp : A ≤ P) (hl : 0 ≤ L) (hl' : L ≤ B) (hg : 0 ≤ G) (hE : 0 ≤ E) :
    actual j r q m v d A B P L G E Es z + 3 * truncEps / 2 ≤
        -25e-6 - paid A B P G E Es z + 3 * truncEps / 2 ∧
      (∀ P₀, ZeroFreq q m s P₀ →
        P₀ + (A - P - 5 * B / 2) + 3 * truncEps / 2 ≤
          -25e-6 - (5 * B / 2 + (P - A)) + 3 * truncEps / 2) := by
  refine ⟨?_, ?_⟩
  · have h : actual j r q m v d A B P L G E Es z ≤ -25e-6 - paid A B P G E Es z :=
      all_powers j r hw hls hq hm hv hd he ha hp hl hl' hg hE
    linarith
  · intro P₀ hz
    have h := central_paid hw hls hq hm hv hd he ha hp hz
    linarith

theorem paid_nonneg {A B P G E Es z : ℝ} (hB : 0 ≤ B) (hp : A ≤ P) (hg : 0 ≤ G)
    (hE : 0 ≤ E) (hEs : 0 ≤ Es) : 0 ≤ paid A B P G E Es z := by
  unfold paid
  have hz : 0 ≤ |z| := abs_nonneg z
  linarith

/-- With the actual `e_s = e/(e,g) ≥ 1`, every one of the eighteen powers is
strictly negative after both retreats: the fixed saving of
`target168_rough_inverse.md` §8. -/
theorem three_smooth_saving (j : Row) (r : Bool) {H u s l q m v d A B P L G E Es z : ℝ}
    (hw : Shape H u s) (hls : l ≤ H) (hq : q ≤ l + 5e-6) (hm : m ≤ u + 1e-6)
    (hv : v ≤ s + 1e-6) (hd : s - (H - l) / 3 - 5e-6 ≤ v) (he : Relaxed H s l m d)
    (ha : A ≤ 3 * B) (hp : A ≤ P) (hl : 0 ≤ L) (hl' : L ≤ B) (hg : 0 ≤ G) (hE : 0 ≤ E)
    (hEs : 0 ≤ Es) :
    actual j r q m v d A B P L G E Es z + 3 * truncEps / 2 < 0 ∧
      (∀ P₀, ZeroFreq q m s P₀ → P₀ + (A - P - 5 * B / 2) + 3 * truncEps / 2 < 0) := by
  obtain ⟨h1, h2⟩ := three_smooth_terms (Es := Es) (z := z) j r hw hls hq hm hv hd he
    ha hp hl hl' hg hE
  have hB : 0 ≤ B := le_trans hl hl'
  have hpaid : 0 ≤ paid A B P G E Es z := paid_nonneg hB hp hg hE hEs
  have hmargin := retreat_margin
  refine ⟨by linarith, fun P₀ hz => by linarith [h2 P₀ hz]⟩

/-! ### The loss before the square root and the shell decay -/

/-- `target168_rough_continuous.md` §2: before the square root the loss is
twice `paid`, in particular `g^{-5/3} e^{-1/6} e_s^{-5/6}`. -/
theorem pre_sqrt_loss (A B P G E Es z : ℝ) :
    2 * paid A B P G E Es z =
      28 * B / 9 + 17 * (P - A) / 18 + 5 * G / 3 + 5 * |z| / 6 + E / 6 + 5 * Es / 6 := by
  unfold paid
  ring

/-- Each named summable cost of `target168_rough_continuous.md` §2 is actually
paid before the square root: the radical `b^{-28/9}`, the high valuation
`(P/A)^{-17/18}`, the outer factor `g^{-5/3}`, the dyadic shell, the shared
factor `e^{-1/6}` and `e_s^{-5/6}`. -/
theorem pre_sqrt_parts {A B P G E Es z : ℝ} (hB : 0 ≤ B) (hp : A ≤ P) (hg : 0 ≤ G)
    (hE : 0 ≤ E) (hEs : 0 ≤ Es) :
    28 * B / 9 ≤ 2 * paid A B P G E Es z ∧
      17 * (P - A) / 18 ≤ 2 * paid A B P G E Es z ∧
      5 * G / 3 ≤ 2 * paid A B P G E Es z ∧
      5 * |z| / 6 ≤ 2 * paid A B P G E Es z ∧
      E / 6 ≤ 2 * paid A B P G E Es z ∧
      5 * Es / 6 ≤ 2 * paid A B P G E Es z := by
  have h := pre_sqrt_loss A B P G E Es z
  have hz : 0 ≤ |z| := abs_nonneg z
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem pre_sqrt_g_e {A B P G E Es z : ℝ} (hB : 0 ≤ B) (hp : A ≤ P) :
    5 * G / 3 + E / 6 + 5 * Es / 6 ≤ 2 * paid A B P G E Es z := by
  have h := pre_sqrt_loss A B P G E Es z
  have hz : 0 ≤ |z| := abs_nonneg z
  linarith

/-- The dyadic shell weight decays geometrically in `|z|`. -/
theorem shell_geometric (z : ℝ) : min z (-2 * z) / 2 + 5 * |z| / 12 ≤ -|z| / 12 := by
  obtain ⟨h1, h2⟩ := shell z
  rcases le_total z 0 with hz | hz
  · rw [abs_of_nonpos hz] at h1 h2 ⊢
    linarith
  · rw [abs_of_nonneg hz] at h1 h2 ⊢
    linarith

/-! ### The actual factor data of one box (package T) -/

/-- The factor data of one fixed box, as produced by the two selections on the
original modulus in `target168_rough_inverse.md` §8: `q = log_x Q` (modulus
with the wheel), `m = log_x M` (short coefficient), `v = log_x V` (first
factor after peeling `b`), `d = log_x δ₂` (second width loss).  The second
width is taken in the `Width` form of `target168_rough_continuous.md` §1, so
the actual gateaudit branch is kept. -/
structure Box (H u s l q m v d : ℝ) : Prop where
  level : l ≤ H
  modulus : q ≤ l + 5e-6
  short : m ≤ u + 1e-6
  firstUpper : v ≤ s + 1e-6
  firstLower : s - (H - l) / 3 - 5e-6 ≤ v
  second : Width H u s l m d

theorem Box.relaxed {H u s l q m v d : ℝ} (hw : Shape H u s) (hb : Box H u s l q m v d) :
    Relaxed H s l m d := actual_width hw hb.level hb.second

/-- The three-smooth statement of one box: all eighteen powers, with both
retreats, are strictly negative. -/
theorem three_smooth_box (j : Row) (r : Bool) {H u s l q m v d : ℝ}
    (hw : Shape H u s) (hb : Box H u s l q m v d)
    {A B P L G E Es z : ℝ} (ha : A ≤ 3 * B) (hp : A ≤ P) (hl : 0 ≤ L) (hl' : L ≤ B)
    (hg : 0 ≤ G) (hE : 0 ≤ E) (hEs : 0 ≤ Es) :
    actual j r q m v d A B P L G E Es z + 3 * truncEps / 2 < 0 ∧
      (∀ P₀, ZeroFreq q m s P₀ → P₀ + (A - P - 5 * B / 2) + 3 * truncEps / 2 < 0) :=
  three_smooth_saving j r hw hb.level hb.modulus hb.short hb.firstUpper hb.firstLower
    (hb.relaxed hw) ha hp hl hl' hg hE hEs

/-! ### The actual rows 0–14 -/

/-- `target168_rough_inverse.md` §8: the three-smooth path is used only on the
rows with `H ≤ .534`, i.e. rows 0–14 of `RoughSchedule.grid`. -/
theorem three_smooth_rows (r : RoughSchedule.Row) (hr : r ∈ RoughSchedule.grid)
    (h14 : r.1 ≤ 534000) (j : Row) (rb : Bool) {l q m v d A B P L G E Es z : ℝ}
    (hls : l ≤ RoughSchedule.read r.1) (hq : q ≤ l + 5e-6)
    (hm : m ≤ RoughSchedule.read r.2.2.1 + 1e-6)
    (hv : v ≤ RoughSchedule.read r.2.2.2.2 + 1e-6)
    (hd : RoughSchedule.read r.2.2.2.2 - (RoughSchedule.read r.1 - l) / 3 - 5e-6 ≤ v)
    (he : Width (RoughSchedule.read r.1) (RoughSchedule.read r.2.2.1)
      (RoughSchedule.read r.2.2.2.2) l m d)
    (ha : A ≤ 3 * B) (hp : A ≤ P) (hl : 0 ≤ L) (hl' : L ≤ B) (hg : 0 ≤ G) (hE : 0 ≤ E)
    (hEs : 0 ≤ Es) :
    actual j rb q m v d A B P L G E Es z + 3 * truncEps / 2 < 0 := by
  have hw := RoughSchedule.sixth_shape r hr h14
  exact (three_smooth_saving j rb hw hls hq hm hv hd (actual_width hw hls he)
    ha hp hl hl' hg hE hEs).1

#print axioms peel_identity
#print axioms shell_shift
#print axioms retreat_total
#print axioms retreat_margin
#print axioms central_paid
#print axioms three_smooth_terms
#print axioms paid_nonneg
#print axioms three_smooth_saving
#print axioms pre_sqrt_loss
#print axioms pre_sqrt_parts
#print axioms pre_sqrt_g_e
#print axioms shell_geometric
#print axioms Box.relaxed
#print axioms three_smooth_box
#print axioms three_smooth_rows
end PrimeGap37.ExtV
end
