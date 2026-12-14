import Target168ExtVThreeSmooth

/-! `research/dhl37/target168_periodfront_rows.md` §§1,5 with
`external/prime-gaps-176-source/10_preli.tex` 1005–1022 and
`external/prime-gaps-176-source/80_proof.tex` 1672–1685.

Package VRows, part 1: the arithmetic of the three-smooth **termwise** estimate
for the sixteen non-central terms of one box.

Every exponent is the existing `log_x` exponent of package V
(`PrimeGap37.ExtV.prefactorExp`, `outerExp`, `termExp`, `truncEps`) and the
density columns are the existing `PrimeGap37.RoughPeel.density`: nothing is
redefined.  What is new here is the passage from the **actual sizes** of the
cited estimates to those exponents:

* `rC`/`poissonWeight` are the scalar shell weight `r_C=(C/K)(1+C/K)^{-3}`
  and the Poisson factor `K^{-1}(1+|c|/K)^{-3}` of 10:1006 and 10:1020;
* `H0`, `Hb`, `prefactor` are `H_0=Q^3M/x`, `H_b=x^{3\varepsilon/2}H_0/P` and
  the total prefactor `Q A\sqrt{H_b}/(xH_0b^2)` of rows §1 and §5;
* `movingRow` is the displayed moving-row monomial
  `V^2U^3\sqrt W\,M\,r_C e^{-1/2}e_s^{-5/6}[M^2(1+eM^2/W)d_e]^{1/6}`
  of rows §5 (80:1677–1680), with `V=x^{v-L}`, `U=Q/(bVg)`, `W=Vg`,
  `d_e\le x^{D}` for the density column `D`, and the second-width flag `r`
  selecting the branch `eM^2/W\ge1` (`r=true`) or `eM^2/W\le1` (`r=false`).

The analytic estimate producing `T_2` in the displayed form is package
VRows part 2 (`Target168ExtVRowsMoving`); the two central terms are part 3.
The cited external results (Weil/Kloosterman correlation of 10:996, the
primitive sixth trace of 80:1529, the Schatten interpolation of 80:1672) are
**not** used here and are never assumed as axioms. -/

open Finset
noncomputable section
namespace PrimeGap37.ExtVRows
open PrimeGap37.ExtV
open PrimeGap37.RoughPeel

/-! ### 10_preli.tex:1006 and 10:1020 — the scalar shell weight -/

/-- The scalar weight `r_C=(C/K)(1+C/K)^{-3}` of a fixed-sign frequency shell,
`10_preli.tex` 1006. -/
def rC (C K : ℝ) : ℝ := C / K * (1 + C / K) ^ (-3 : ℝ)

/-- The Poisson factor `K^{-1}(1+|c|/K)^{-3}` of `10_preli.tex` 1020, i.e.
`r_C/C`. -/
def poissonWeight (C K : ℝ) : ℝ := 1 / K * (1 + C / K) ^ (-3 : ℝ)

theorem rC_eq_poissonWeight_mul (C K : ℝ) : rC C K = poissonWeight C K * C := by
  unfold rC poissonWeight
  ring

/-- `target168_rough_continuous.md` §2: the dyadic shell weight is bounded by
`x^{\min(z,-2z)}` with `z=\log_x(C/K)`. -/
theorem rC_le {x c k : ℝ} (hx : 1 ≤ x) :
    rC (x ^ c) (x ^ k) ≤ x ^ (min (c - k) (-2 * (c - k))) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hdiv : x ^ c / x ^ k = x ^ (c - k) := (Real.rpow_sub hx0 c k).symm
  unfold rC
  rw [hdiv]
  set z := c - k
  have ht : 0 < x ^ z := Real.rpow_pos_of_pos hx0 z
  rcases le_total z 0 with hz | hz
  · rw [min_eq_left (by linarith)]
    have h1 : (1 + x ^ z) ^ (-3 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    calc x ^ z * (1 + x ^ z) ^ (-3 : ℝ)
        ≤ x ^ z * 1 := mul_le_mul_of_nonneg_left h1 ht.le
      _ = x ^ z := mul_one _
  · rw [min_eq_right (by linarith)]
    have h2 : (1 + x ^ z) ^ (-3 : ℝ) ≤ (x ^ z) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    calc x ^ z * (1 + x ^ z) ^ (-3 : ℝ)
        ≤ x ^ z * (x ^ z) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left h2 ht.le
      _ = x ^ z * x ^ (z * (-3)) := by rw [Real.rpow_mul hx0.le]
      _ = x ^ (z + z * (-3)) := (Real.rpow_add hx0 z (z * (-3))).symm
      _ = x ^ (-2 * z) := by congr 1; ring

/-- The same bound for the Poisson factor `r_C/C`. -/
theorem poissonWeight_le {x c k : ℝ} (hx : 1 ≤ x) :
    poissonWeight (x ^ c) (x ^ k) ≤ x ^ (min (c - k) (-2 * (c - k)) - c) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h := rC_le (c := c) (k := k) hx
  rw [rC_eq_poissonWeight_mul] at h
  have hc : 0 ≤ x ^ c := Real.rpow_nonneg hx0.le c
  calc poissonWeight (x ^ c) (x ^ k)
      = poissonWeight (x ^ c) (x ^ k) * x ^ c / x ^ c := by
        rw [mul_div_cancel_right₀ _ (ne_of_gt (Real.rpow_pos_of_pos hx0 c))]
    _ ≤ x ^ (min (c - k) (-2 * (c - k))) / x ^ c := by
        refine div_le_div_of_nonneg_right ?_ hc
        simpa [mul_comm] using h
    _ = x ^ (min (c - k) (-2 * (c - k)) - c) := by
        rw [← Real.rpow_sub hx0]

/-! ### rows §1 and §5 — the prefactor -/

/-- `H_0=Q^3M/x` of `target168_periodfront_rows.md` §1, with `Q=x^q`,
`M=x^m`. -/
def H0 (x q m : ℝ) : ℝ := x ^ (3 * q + m - 1)

/-- `H_b=x^{3\varepsilon/2}H_0/P` of rows §1, with `P=x^P`. -/
def Hb (x q m P ε : ℝ) : ℝ := x ^ (3 * ε / 2) * H0 x q m / x ^ P

/-- The total prefactor `Q A\sqrt{H_b}/(xH_0b^2)` of rows §1 and §5, with
`Q=x^q`, `A=x^A`, `b=x^B`. -/
def prefactor (x q m A B P ε : ℝ) : ℝ :=
  x ^ q * x ^ A * Real.sqrt (Hb x q m P ε) / (x * H0 x q m * (x ^ B) ^ 2)

theorem mul_rpow {x a : ℝ} (hx : 0 < x) : x * x ^ a = x ^ (1 + a) := by
  rw [Real.rpow_add hx, Real.rpow_one]

/-- The prefactor is exactly `x` to the existing exponent `prefactorExp` of
package V. -/
theorem prefactor_eq {x q m A B P ε : ℝ} (hx : 0 < x) :
    prefactor x q m A B P ε = x ^ prefactorExp q m A B P ε := by
  have h1 : x ^ (3 * ε / 2) * x ^ (3 * q + m - 1) / x ^ P =
      x ^ (3 * ε / 2 + (3 * q + m - 1) - P) := by
    rw [← Real.rpow_add hx, ← Real.rpow_sub hx]
  have hden : x * x ^ (3 * q + m - 1) * (x ^ B) ^ 2 = x ^ (1 + (3 * q + m - 1) + 2 * B) := by
    rw [← Real.rpow_natCast (x ^ B) 2, ← Real.rpow_mul hx.le, mul_rpow hx, ← Real.rpow_add hx]
    congr 1; ring
  unfold prefactor Hb H0
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
  rw [hden]
  rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_sub hx]
  congr 1
  unfold prefactorExp logHb logH0
  ring

/-! ### rows §5 (80:1677–1680) — the moving-row monomial -/

/-- The displayed moving-row monomial of rows §5,
`V^2U^3\sqrt W\,M\,r_C e^{-1/2}e_s^{-5/6}[M^2(1+eM^2/W)d_e]^{1/6}`,
with `V=x^{v'}`, `U=x^{U'}`, `W=x^{W'}`, `M=x^m`, `r_C\le x^{rc}`,
`e=x^E`, `e_s=x^{Es}`, `d_e\le x^{D}`. -/
def movingRow (x v' U' W' m E Es rc D : ℝ) : ℝ :=
  x ^ (2 * v') * x ^ (3 * U') * Real.sqrt (x ^ W') * x ^ m * x ^ rc * x ^ (-E / 2) *
    x ^ (-5 * Es / 6) *
    (x ^ (2 * m) * (1 + x ^ E * x ^ (2 * m) / x ^ W') * x ^ D) ^ (1 / 6 : ℝ)

theorem sqrt_rpow {x a : ℝ} (hx : 0 ≤ x) : Real.sqrt (x ^ a) = x ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1; ring

theorem sqrt_mul_rpow {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    Real.sqrt (a * x ^ b) = Real.sqrt a * x ^ (b / 2) := by
  rw [Real.sqrt_mul ha, sqrt_rpow hx]

theorem sqrt_two_sixth : Real.sqrt (2 ^ (1 / 6 : ℝ)) = 2 ^ (1 / 12 : ℝ) := by
  rw [sqrt_rpow (by norm_num)]
  congr 1; ring

theorem outer_prod {x a b c d e f g : ℝ} (hx : 0 < x) :
    x ^ a * x ^ b * Real.sqrt (x ^ c) * x ^ d * x ^ e * x ^ f * x ^ g =
      x ^ (a + b + c / 2 + d + e + f + g) := by
  rw [sqrt_rpow hx.le]
  rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx,
    ← Real.rpow_add hx, ← Real.rpow_add hx]

/-- The moving-row monomial is at most `2^{1/6}` times `x` to the existing
exponent `outerExp`.  The hypothesis is the second-width flag of rows §5: in
the branch `r=true` one has `1+eM^2/W\le 2eM^2/W` and in the branch
`r=false` one has `1+eM^2/W\le2`. -/
theorem movingRow_le {x v' U' W' m E Es rc D : ℝ} (r : Bool) (hx : 0 < x)
    (hbranch : 1 + x ^ E * x ^ (2 * m) / x ^ W' ≤
      2 * (if r then x ^ E * x ^ (2 * m) / x ^ W' else 1)) :
    movingRow x v' U' W' m E Es rc D ≤
      2 ^ (1 / 6 : ℝ) * x ^ outerExp v' U' W' m E Es rc r D := by
  have hx2m : 0 ≤ x ^ (2 * m) := Real.rpow_nonneg hx.le _
  have hxD : 0 ≤ x ^ D := Real.rpow_nonneg hx.le _
  have hinner : x ^ (2 * m) * (1 + x ^ E * x ^ (2 * m) / x ^ W') * x ^ D ≤
      x ^ (2 * m) * (2 * (if r then x ^ E * x ^ (2 * m) / x ^ W' else 1)) * x ^ D := by
    refine mul_le_mul_of_nonneg_right ?_ hxD
    exact mul_le_mul_of_nonneg_left hbranch hx2m
  have hpow : (x ^ (2 * m) * (1 + x ^ E * x ^ (2 * m) / x ^ W') * x ^ D) ^ (1 / 6 : ℝ) ≤
      (x ^ (2 * m) * (2 * (if r then x ^ E * x ^ (2 * m) / x ^ W' else 1)) * x ^ D) ^
        (1 / 6 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hinner (by norm_num)
  have hrhs : (x ^ (2 * m) * (2 * (if r then x ^ E * x ^ (2 * m) / x ^ W' else 1)) * x ^ D) ^
      (1 / 6 : ℝ) =
      2 ^ (1 / 6 : ℝ) * x ^ ((2 * m + (if r then E + 2 * m - W' else 0) + D) / 6) := by
    cases r
    · change (x ^ (2 * m) * (2 * 1) * x ^ D) ^ (1 / 6 : ℝ) =
        2 ^ (1 / 6 : ℝ) * x ^ ((2 * m + 0 + D) / 6)
      have h1 : x ^ (2 * m) * (2 * 1) * x ^ D = 2 * x ^ (2 * m + D) := by
        calc x ^ (2 * m) * (2 * 1) * x ^ D
            = 2 * (x ^ (2 * m) * x ^ D) := by ring
          _ = 2 * x ^ (2 * m + D) := by rw [← Real.rpow_add hx]
      rw [h1, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
      congr 1; congr 1; ring
    · change (x ^ (2 * m) * (2 * (x ^ E * x ^ (2 * m) / x ^ W')) * x ^ D) ^ (1 / 6 : ℝ) =
        2 ^ (1 / 6 : ℝ) * x ^ ((2 * m + (E + 2 * m - W') + D) / 6)
      have ht : x ^ E * x ^ (2 * m) / x ^ W' = x ^ (E + 2 * m - W') := by
        rw [← Real.rpow_add hx, ← Real.rpow_sub hx]
      rw [ht]
      have h1 : x ^ (2 * m) * (2 * x ^ (E + 2 * m - W')) * x ^ D =
          2 * x ^ (2 * m + (E + 2 * m - W') + D) := by
        calc x ^ (2 * m) * (2 * x ^ (E + 2 * m - W')) * x ^ D
            = 2 * (x ^ (2 * m) * x ^ (E + 2 * m - W') * x ^ D) := by ring
          _ = 2 * x ^ (2 * m + (E + 2 * m - W') + D) := by
              rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      rw [h1, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
      congr 1; congr 1; ring
  unfold movingRow
  rw [outer_prod hx]
  calc x ^ (2 * v' + 3 * U' + W' / 2 + m + rc + -E / 2 + -5 * Es / 6) *
        (x ^ (2 * m) * (1 + x ^ E * x ^ (2 * m) / x ^ W') * x ^ D) ^ (1 / 6 : ℝ)
      ≤ x ^ (2 * v' + 3 * U' + W' / 2 + m + rc + -E / 2 + -5 * Es / 6) *
        (2 ^ (1 / 6 : ℝ) * x ^ ((2 * m + (if r then E + 2 * m - W' else 0) + D) / 6)) :=
        mul_le_mul_of_nonneg_left (hpow.trans_eq hrhs) (Real.rpow_nonneg hx.le _)
    _ = 2 ^ (1 / 6 : ℝ) * (x ^ (2 * v' + 3 * U' + W' / 2 + m + rc + -E / 2 + -5 * Es / 6) *
        x ^ ((2 * m + (if r then E + 2 * m - W' else 0) + D) / 6)) := by ring
    _ = 2 ^ (1 / 6 : ℝ) * x ^ (2 * v' + 3 * U' + W' / 2 + m + rc + -E / 2 + -5 * Es / 6 +
        (2 * m + (if r then E + 2 * m - W' else 0) + D) / 6) := by rw [← Real.rpow_add hx]
    _ = 2 ^ (1 / 6 : ℝ) * x ^ outerExp v' U' W' m E Es rc r D := by
        congr 1; congr 1; unfold outerExp; ring

/-! ### The fixed `x^{o(1)}` constant -/

/-- A fixed constant `c` is at most `x^\eta` once `x\ge c^{1/\eta}`: this is
the only place where the `x^{o(1)}` factors of the cited estimates are used. -/
theorem constant_le_rpow {c x η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) (hx0 : c ^ (1 / η) ≤ x) :
    c ≤ x ^ η := by
  have h1 : c = (c ^ (1 / η)) ^ η := by
    rw [← Real.rpow_mul hc, one_div_mul_cancel hη.ne', Real.rpow_one]
  have h2 : (c ^ (1 / η)) ^ η ≤ x ^ η :=
    Real.rpow_le_rpow (Real.rpow_nonneg hc _) hx0 hη.le
  linarith

/-! ### The termwise estimate for one non-central term -/

/-- The contribution of one frequency shell to its `T_2`, as it enters the
three-smooth sum of rows §5: the total prefactor times the square root of the
moving-row term. -/
def rowContribution (x q m A B P ε : ℝ) (T2 : ℝ) : ℝ :=
  prefactor x q m A B P ε * Real.sqrt T2

/-- rows §5: with the analytic bound on `T_2` in the displayed form, the
contribution is at most `x` to the prefactor exponent plus half the outer
exponent, up to an arbitrarily small fixed `\eta`. -/
theorem row_contribution_le {x q m v A B P L G E Es rc D C η T2 : ℝ} (r : Bool)
    (hx : 1 ≤ x) (hC : 0 ≤ C) (hη : 0 < η)
    (hx0 : (Real.sqrt C * 2 ^ (1 / 12 : ℝ)) ^ (1 / η) ≤ x)
    (hbranch : 1 + x ^ E * x ^ (2 * m) / x ^ (v - L + G) ≤
      2 * (if r then x ^ E * x ^ (2 * m) / x ^ (v - L + G) else 1))
    (hT2 : T2 ≤ C * movingRow x (v - L) (q - v - B + L - G) (v - L + G) m E Es rc D) :
    rowContribution x q m A B P truncEps T2 ≤
      x ^ (prefactorExp q m A B P truncEps +
        outerExp (v - L) (q - v - B + L - G) (v - L + G) m E Es rc r D / 2 + η) := by
  have hxp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hrow := movingRow_le (v' := v - L) (U' := q - v - B + L - G) (W' := v - L + G)
    (m := m) (E := E) (Es := Es) (rc := rc) (D := D) r hxp hbranch
  have hsqrt : Real.sqrt (movingRow x (v - L) (q - v - B + L - G) (v - L + G) m E Es rc D) ≤
      2 ^ (1 / 12 : ℝ) *
        x ^ (outerExp (v - L) (q - v - B + L - G) (v - L + G) m E Es rc r D / 2) := by
    calc Real.sqrt (movingRow x (v - L) (q - v - B + L - G) (v - L + G) m E Es rc D)
        ≤ Real.sqrt (2 ^ (1 / 6 : ℝ) * x ^ outerExp (v - L) (q - v - B + L - G) (v - L + G)
            m E Es rc r D) := Real.sqrt_le_sqrt hrow
      _ = 2 ^ (1 / 12 : ℝ) *
            x ^ (outerExp (v - L) (q - v - B + L - G) (v - L + G) m E Es rc r D / 2) := by
          rw [sqrt_mul_rpow hxp.le (by positivity), sqrt_two_sixth]
  have hC2 : Real.sqrt C * 2 ^ (1 / 12 : ℝ) ≤ x ^ η :=
    constant_le_rpow (mul_nonneg (Real.sqrt_nonneg C) (by positivity)) hη hx0
  unfold rowContribution
  calc prefactor x q m A B P truncEps * Real.sqrt T2
      = x ^ prefactorExp q m A B P truncEps * Real.sqrt T2 := by rw [prefactor_eq hxp]
    _ ≤ x ^ prefactorExp q m A B P truncEps * Real.sqrt (C * movingRow x (v - L)
          (q - v - B + L - G) (v - L + G) m E Es rc D) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hT2) (Real.rpow_nonneg hxp.le _)
    _ = x ^ prefactorExp q m A B P truncEps * (Real.sqrt C * Real.sqrt (movingRow x (v - L)
          (q - v - B + L - G) (v - L + G) m E Es rc D)) := by rw [Real.sqrt_mul hC]
    _ ≤ x ^ prefactorExp q m A B P truncEps * (Real.sqrt C * (2 ^ (1 / 12 : ℝ) *
          x ^ (outerExp (v - L) (q - v - B + L - G) (v - L + G) m E Es rc r D / 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg C)) (Real.rpow_nonneg hxp.le _)
    _ = (Real.sqrt C * 2 ^ (1 / 12 : ℝ)) * (x ^ prefactorExp q m A B P truncEps *
          x ^ (outerExp (v - L) (q - v - B + L - G) (v - L + G) m E Es rc r D / 2)) := by ring
    _ = (Real.sqrt C * 2 ^ (1 / 12 : ℝ)) * x ^ (prefactorExp q m A B P truncEps +
          outerExp (v - L) (q - v - B + L - G) (v - L + G) m E Es rc r D / 2) := by
        rw [← Real.rpow_add hxp]
    _ ≤ x ^ η * x ^ (prefactorExp q m A B P truncEps +
          outerExp (v - L) (q - v - B + L - G) (v - L + G) m E Es rc r D / 2) :=
        mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hxp.le _)
    _ = x ^ (prefactorExp q m A B P truncEps +
          outerExp (v - L) (q - v - B + L - G) (v - L + G) m E Es rc r D / 2 + η) := by
        rw [← Real.rpow_add hxp]; congr 1; ring

/-- rows §5: the shell weight is taken at `K'=x^{-3\varepsilon/2}K`, which
costs `3\varepsilon/2` before the square root.  This is the form of package V's
`shell_shift` with the square root removed. -/
theorem shell_retreat {z ε : ℝ} (hε : 0 ≤ ε) :
    min (z + 3 * ε / 2) (-2 * (z + 3 * ε / 2)) ≤ min z (-2 * z) + 3 * ε / 2 := by
  have h := shell_shift (z := z) hε
  linarith

/-- **The termwise estimate for one non-central term.**  With the analytic
bound on `T_2` in the displayed form of rows §5, with the shell weight at
`K'` and the second-width branch, the contribution of one frequency shell of
one peeled datum is at most `x` to the exponent `termExp` of package V, up to
an arbitrarily small fixed `\eta`. -/
theorem density_term_le {x q m v d s : ℝ} (j : Row) (r : Bool) (p : Peeled)
    {C η T2 rc : ℝ}
    (hx : 1 ≤ x) (hC : 0 ≤ C) (hη : 0 < η)
    (hx0 : (Real.sqrt C * 2 ^ (1 / 12 : ℝ)) ^ (1 / η) ≤ x)
    (hbranch : 1 + x ^ p.E * x ^ (2 * m) / x ^ (v - p.L + p.G) ≤
      2 * (if r then x ^ p.E * x ^ (2 * m) / x ^ (v - p.L + p.G) else 1))
    (hrc : rc ≤ min p.z (-2 * p.z) + 3 * truncEps / 2)
    (hT2 : T2 ≤ C * movingRow x (v - p.L) (q - v - p.B + p.L - p.G) (v - p.L + p.G) m p.E
      p.Es rc (density m (q - v - p.B + p.L - p.G) (v - p.L + p.G)
        (1 + (q - v - p.B + p.L - p.G) - 2 * q - m + p.P - p.B + p.z) p.E p.G p.B d j)) :
    rowContribution x q m p.A p.B p.P truncEps T2 ≤
      x ^ (termExp q m v d s (.density j r) p + η) := by
  have hcont := row_contribution_le (v := v) (A := p.A) (B := p.B) (P := p.P) (L := p.L)
    (G := p.G) (E := p.E) (Es := p.Es) (D := density m (q - v - p.B + p.L - p.G)
      (v - p.L + p.G) (1 + (q - v - p.B + p.L - p.G) - 2 * q - m + p.P - p.B + p.z)
      p.E p.G p.B d j) r hx hC hη hx0 hbranch hT2
  have hexp : prefactorExp q m p.A p.B p.P truncEps +
      outerExp (v - p.L) (q - v - p.B + p.L - p.G) (v - p.L + p.G) m p.E p.Es rc r
        (density m (q - v - p.B + p.L - p.G) (v - p.L + p.G)
          (1 + (q - v - p.B + p.L - p.G) - 2 * q - m + p.P - p.B + p.z) p.E p.G p.B d j) / 2 + η ≤
      termExp q m v d s (.density j r) p + η := by
    have hout : outerExp (v - p.L) (q - v - p.B + p.L - p.G) (v - p.L + p.G) m p.E p.Es rc r
        (density m (q - v - p.B + p.L - p.G) (v - p.L + p.G)
          (1 + (q - v - p.B + p.L - p.G) - 2 * q - m + p.P - p.B + p.z) p.E p.G p.B d j) / 2 ≤
      outerExp (v - p.L) (q - v - p.B + p.L - p.G) (v - p.L + p.G) m p.E p.Es
        (min p.z (-2 * p.z)) r
        (density m (q - v - p.B + p.L - p.G) (v - p.L + p.G)
          (1 + (q - v - p.B + p.L - p.G) - 2 * q - m + p.P - p.B + p.z) p.E p.G p.B d j) / 2 +
        3 * truncEps / 4 := by
      unfold outerExp
      linarith
    have hpeel := peel_identity j r q m v d p.A p.B p.P p.L p.G p.E p.Es p.z truncEps
    have hterm : termExp q m v d s (.density j r) p =
        actual j r q m v d p.A p.B p.P p.L p.G p.E p.Es p.z + 3 * truncEps / 2 := rfl
    linarith
  exact hcont.trans (Real.rpow_le_rpow_of_exponent_le hx hexp)

#print axioms rC_le
#print axioms poissonWeight_le
#print axioms prefactor_eq
#print axioms movingRow_le
#print axioms constant_le_rpow
#print axioms row_contribution_le
#print axioms shell_retreat
#print axioms density_term_le
end PrimeGap37.ExtVRows
end
