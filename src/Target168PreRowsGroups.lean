import Target168PreRowsHolder

/-! The groups of Song--Yue 80:1626, 1672--1676. Each summand keeps its
own X and Y, whereas the matrix L sees exactly (s,ku mod w,kv mod w).
The mixed trace is summed with weight H²/(VU²) before using any estimates. -/
open Finset
noncomputable section
namespace PrimeGap37.PreRows
open ExtVRows

/-- The integer grouping data for a fixed g,e on a nonzero frequency shell.
c₀ is signed. The two reduced outer factors are u and v, and w = s g. -/
structure Sample (g e : ℕ) where
  s : ℕ+
  u : ℕ+
  v : ℕ+
  c₀ : ℤ
  nonzero : c₀ ≠ 0
  sq : Squarefree (s.val * g)
  edvd : e ∣ s.val * g
  primitive : Nat.Coprime c₀.natAbs (s.val * g / e)
  coprimeU : Nat.Coprime u.val (s.val * g)
  coprimeV : Nat.Coprime v.val (s.val * g)
  coprimeUV : Nat.Coprime u.val v.val

abbrev Key := ℕ × ℕ × ℕ
variable {g e : ℕ}

theorem split_coprime (a : Sample g e) : Nat.Coprime (a.s.val * g / e) e := by
  apply Nat.coprime_of_squarefree_mul
  rw [Nat.div_mul_cancel a.edvd]
  exact a.sq

def k (a : Sample g e) :=
  (Nat.chineseRemainder (split_coprime a) (a.c₀ : ZMod (a.s.val * g / e)).val 1).val

theorem k_spec (a : Sample g e) :
    Nat.ModEq (a.s.val * g / e) (k a) (a.c₀ : ZMod (a.s.val * g / e)).val ∧
    Nat.ModEq e (k a) 1 :=
  (Nat.chineseRemainder (split_coprime a) (a.c₀ : ZMod (a.s.val * g / e)).val 1).property

def group (a : Sample g e) : Key :=
  (a.s.val, (k a * a.u.val) % (a.s.val * g), (k a * a.v.val) % (a.s.val * g))

variable {ι : Type*} {N : ℕ} (I : Finset ι) (σ : ι → Sample g e)
  (X Y : ι → Fin N → ℂ) (L : Key → Matrix (Fin N) (Fin N) ℂ)
  (C0 H V U : ℝ)

def keys : Finset Key := I.image (fun i => group (σ i))
def fiber (b : Key) := I.filter (fun i => group (σ i) = b)

theorem regroup (z : ι → ℝ) :
    ∑ b ∈ keys I σ, ∑ i ∈ fiber I σ b, z i = ∑ i ∈ I, z i :=
  sum_fiberwise_of_maps_to (s := I) (t := keys I σ) (g := fun i => group (σ i))
    (fun _ hi => mem_image_of_mem (fun i => group (σ i)) hi) z

def total := ∑ i ∈ I, ‖rowInner (L (group (σ i))) (X i) (Y i)‖
def mixed := ∑ b ∈ keys I σ, mixedTrace (fiber I σ b) X (L b) C0 H V U
def sixth := ∑ b ∈ keys I σ, sixthTrace (L b) H V U
def mean := ∑ b ∈ keys I σ, meanTrace (fiber I σ b) X C0 H V U
def density := ∑ b ∈ keys I σ, densityTrace (fiber I σ b) X C0 H V U

theorem norm_identity (hc : 0 < C0) (hh : 0 < H) (hv : 0 < V) (hu : 0 < U) :
    ∑ i ∈ I, rowNormSq (starRow (L (group (σ i))) (X i)) =
      C0 * V * U ^ 2 * mixed I σ X L C0 H V U := by
  rw [← regroup I σ, mixed, mul_sum]
  apply sum_congr rfl
  intro b _
  apply Eq.trans _ (sum_starRow_normSq_eq (fiber I σ b) X (L b) C0 H V U
    (by positivity) (by positivity))
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem whole_cauchy (hc : 0 < C0) (hh : 0 < H) (hv : 0 < V) (hu : 0 < U)
    {Ymax : ℝ} (hy : ∀ i ∈ I, rowNormSq (Y i) ≤ Ymax) :
    total I σ X Y L ≤ Real.sqrt Ymax * Real.sqrt (I.card : ℝ) *
      Real.sqrt (C0 * V * U ^ 2 * mixed I σ X L C0 H V U) := by
  let z i := rowNormSq (starRow (L (group (σ i))) (X i))
  calc
    _ ≤ ∑ i ∈ I, Real.sqrt (z i) * Real.sqrt Ymax := by
      apply sum_le_sum
      intro i hi
      exact (rowInner_le (L (group (σ i))) (X i) (Y i)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hy i hi)) (Real.sqrt_nonneg _))
    _ = Real.sqrt Ymax * (∑ i ∈ I, Real.sqrt (z i)) := by rw [← sum_mul, mul_comm]
    _ ≤ Real.sqrt Ymax * (Real.sqrt (I.card : ℝ) * Real.sqrt (∑ i ∈ I, z i)) :=
      mul_le_mul_of_nonneg_left (sum_sqrt_le I z (fun _ _ => rowNormSq_nonneg _))
        (Real.sqrt_nonneg _)
    _ = _ := by
      dsimp only [z]
      rw [norm_identity I σ X L C0 H V U hc hh hv hu]
      ring

/-- The pointwise Schatten interpolation of 80:1674 and signs only.
There is no bound on the sixth trace, density or sample count of a single group. -/
structure Pointwise : Prop where
  sixthNN : ∀ b ∈ keys I σ, 0 ≤ (((L b) * (L b).conjTranspose) ^ 3).trace.re
  meanNN : ∀ b ∈ keys I σ, 0 ≤ (densityMat (fiber I σ b) X C0 H).trace.re
  densityNN : ∀ b ∈ keys I σ, 0 ≤ ((densityMat (fiber I σ b) X C0 H) ^ 2).trace.re
  interp : ∀ b ∈ keys I σ,
    let F := densityMat (fiber I σ b) X C0 H
    ((F * L b * (L b).conjTranspose).trace).re ≤
      ((((L b) * (L b).conjTranspose) ^ 3).trace.re * F.trace.re *
        (F ^ 2).trace.re) ^ (1/3 : ℝ)

theorem across_groups (hv : 0 < V) (hu : 0 < U) (hp : Pointwise I σ X L C0 H) :
    mixed I σ X L C0 H V U ≤ (sixth I σ L H V U * mean I σ X C0 H V U *
      density I σ X C0 H V U) ^ (1/3 : ℝ) := by
  have hw : 0 ≤ H ^ 2 / (V * U ^ 2) := by positivity
  apply le_trans _ (holder_groups (keys I σ) (fun b => sixthTrace (L b) H V U)
    (fun b => meanTrace (fiber I σ b) X C0 H V U)
    (fun b => densityTrace (fiber I σ b) X C0 H V U)
    (fun b hb => mul_nonneg hw (hp.sixthNN b hb))
    (fun b hb => mul_nonneg hw (hp.meanNN b hb))
    (fun b hb => mul_nonneg hw (hp.densityNN b hb)))
  apply sum_le_sum
  intro b hb
  exact weight_interp hw (hp.sixthNN b hb) (hp.meanNN b hb) (hp.densityNN b hb)
    (hp.interp b hb)

end PrimeGap37.PreRows
end
