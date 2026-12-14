import Target168HelmCertReplayTiny
section


/-! target168_gateaudit_ordinary.md §§1-3. The 37 physical owners, a fixed
rational single-slot table, a total-fragment projection, the exact erasure,
the diagonal of the true auxiliary intersection, and the local unit kernel.
No asymptotic distribution assertion is assumed or proved in this file. -/
open Finset
namespace PrimeGap37.GateAuditOrdinary
open PrimeGap37.Helmert
open Box (Owner)
open Harmonic (shift Axis Roots Ret ownerRoot permitted restore remove BR Bx
  full retained phiRet localProduct retProduct Pscale)
noncomputable section

/-- Physical-grid witness format from target168_rough_freeze.py. -/
structure Trial where
  families : ℕ
  slots : ℕ
  p : Fin families → Fin slots → ℕ → ℤ
  θ : Fin families → Fin slots → ℕ → ℤ
  base : Fin slots
  base_eq : base.val = 0
  cuts : ℕ
  b : Fin cuts → ℝ
  T : Fin cuts → ℝ
  positive : ∀ j, 0 < b j ∧ 0 < T j

variable {x W : ℕ}

def physical (x n : ℕ) : ℝ := Real.log n / Real.log x
def idx (a : Axis x) : ℕ := ⌊5000 * physical x (ownerRoot a)⌋₊
def total (r : Roots x) : ℕ := ∑ l, idx (r l)
def high (t : Trial) (r : Roots x) (j : Fin t.cuts) : ℝ :=
  ∑ p ∈ (Harmonic.product r).primeFactors, if t.b j < physical x p then physical x p else 0
def legal (t : Trial) (W : ℕ) (r : Roots x) : Prop :=
  permitted W r ∧ total r ≤ 1421 ∧ (∀ j, high t r j ≤ t.T j) ∧
    ∀ p ∈ (Harmonic.product r).primeFactors, physical x p ≤ 0.1499

def table (t : Trial) (r : Roots x) : ℝ :=
  ∑ a, ∑ b, ((t.θ a b (total r) : ℝ) / 2^42) *
    ∑ l, ((t.p a b (idx (r l)) : ℝ) / 2^42) *
      ∏ j ∈ univ.erase l, ((t.p a t.base (idx (r j)) : ℝ) / 2^42)

def mother (t : Trial) (W : ℕ) (r : Roots x) : ℝ := by
  classical
  exact if legal t W r then table t r else 0

def eraseValue (t : Trial) (W : ℕ) (i : Owner) (s : Ret i x) : ℝ :=
  (BR x W)⁻¹ * ∑ d : Axis x, mother t W (restore i d s) / Nat.totient (ownerRoot d)

def sieve (t : Trial) (x W n : ℕ) : ℝ :=
  (BR x W)⁻¹^37 * ∑ r : Roots x, mother t W r * full n r
def erasedSieve (t : Trial) (x W n : ℕ) (i : Owner) : ℝ :=
  (BR x W)⁻¹^36 * ∑ s : Ret i x, eraseValue t W i s * retained i n s

theorem legal_of_nonzero {t : Trial} {r : Roots x} (he : mother t W r ≠ 0) :
    legal t W r := by
  by_contra h
  exact he (by simp [mother,h])

private theorem prime_split (t : Trial) (W n : ℕ) (i : Owner) (r : Roots x)
    (hn : x ≤ n) (hp : (n+shift i).Prime) :
    mother t W r * full n r =
      mother t W r / Nat.totient (ownerRoot (r i)) * retained i n (remove i r) := by
  by_cases he : mother t W r = 0
  · simp [he]
  rw [Harmonic.separate i,Harmonic.prime_local i
    (Harmonic.squarefree_axis W r (legal_of_nonzero he).1 i)
    ((Harmonic.owner_bound (r i)).trans_le (hn.trans (Nat.le_add_right _ _))) hp]
  ring

theorem true_erasure (t : Trial) (W n : ℕ) (i : Owner) (hn : x ≤ n)
    (hp : (n+shift i).Prime) : sieve t x W n = erasedSieve t x W n i := by
  let f := fun r : Roots x => mother t W r * full n r
  have e := (Equiv.funSplitAt i (Axis x)).symm.sum_comp f
  rw [Fintype.sum_prod_type,sum_comm] at e
  change (BR x W)⁻¹^37 * ∑ r, f r = _
  rw [← e,erasedSieve]
  change (BR x W)⁻¹^37 * ∑ s : Ret i x, ∑ d : Axis x, f (restore i d s) = _
  simp only [f,prime_split t W n i _ hn hp,Harmonic.remove_restore,
    Harmonic.restore_value,eraseValue,mul_sum,sum_mul]
  refine sum_congr rfl fun s _ => sum_congr rfl fun d _ => ?_
  ring

theorem idx_upper (a : Axis x) :
    physical x (ownerRoot a) < (idx a : ℝ) * 0.00020 + 0.00020 := by
  have e := Nat.lt_floor_add_one (5000 * physical x (ownerRoot a))
  unfold idx
  linarith

theorem total_support (t : Trial) (r : Roots x) (he : mother t W r ≠ 0) :
    (∑ l, physical x (ownerRoot (r l))) < 0.2916 := by
  have h := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset Owner).Nonempty)
    (fun l _ => idx_upper (r l))
  have hu : ((∑ l, idx (r l) : ℕ) : ℝ) ≤ 1421 := by
    exact_mod_cast (legal_of_nonzero he).2.1
  rw [Nat.cast_sum] at hu
  rw [sum_add_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul] at h
  norm_num [Box.Owner] at h
  linarith

def y {i : Owner} (s : Ret i x) : ℝ := ∑ l, physical x (ownerRoot (s l))
def cell {i : Owner} (s : Ret i x) : ℕ := ⌈100000 * y s⌉₊

theorem retained_support (t : Trial) (i : Owner) (s : Ret i x)
    (he : eraseValue t W i s ≠ 0) : y s < 0.2914 := by
  have hn : ∃ a : Axis x, mother t W (restore i a s) ≠ 0 := by
    by_contra! h
    exact he (by simp [eraseValue,h])
  obtain ⟨a,ha⟩ := hn
  let r := restore i a s
  have eq : total r = idx (r i) + ∑ l, idx (s l) := by
    rw [total,← add_sum_erase _ _ (mem_univ i)]
    congr 1
    rw [← Harmonic.remove_restore i a s]
    exact sum_subtype (p:=fun j => j ≠ i) (univ.erase i) (by simp)
      (fun k => idx (r k))
  have hq : total r ≤ 1421 := (legal_of_nonzero ha).2.1
  have hu : (∑ l, idx (s l)) ≤ 1421 := by omega
  have hu' : (∑ l, (idx (s l) : ℝ)) ≤ 1421 := by exact_mod_cast hu
  have hc : Fintype.card (Harmonic.Others i) = 36 := by
    exact Local.other_count i
  have hn' : (univ : Finset (Harmonic.Others i)).Nonempty := by
    rw [← card_pos,card_univ,hc]; decide
  have h := sum_lt_sum_of_nonempty hn' (fun l _ => idx_upper (s l))
  rw [sum_add_distrib,← sum_mul,sum_const,card_univ,hc,nsmul_eq_mul] at h
  unfold y
  push_cast at h
  linarith

theorem inner_support {i : Owner} (s : Ret i x) (he : cell s ≤ 26248) :
    y s ≤ 0.26248 := by
  have hn : (cell s : ℝ) ≤ 26248 := by exact_mod_cast he
  unfold cell at hn
  linarith [Nat.le_ceil (100000 * y s)]

theorem ret_product (i : Owner) (s : Ret i x) (hx : 1 < x) {u : ℝ} (h : y s ≤ u) :
    (retProduct s : ℝ) ≤ (x:ℝ)^u := by
  have h1 : (1:ℝ) < x := by exact_mod_cast hx
  have h0 : (0:ℝ) < x := by linarith
  have hp (j : Harmonic.Others i) : (0:ℝ) < ownerRoot (s j) := by
    unfold ownerRoot
    positivity
  have hr : (0:ℝ) < retProduct s := by
    rw [Harmonic.retProduct,Nat.cast_prod]
    exact prod_pos fun j _ => hp j
  rw [← Real.log_le_log_iff hr (by positivity),Real.log_rpow h0,Harmonic.retProduct,
    Nat.cast_prod,Real.log_prod (fun j _ => (hp j).ne')]
  unfold y physical at h
  rw [← sum_div,div_le_iff₀ (Real.log_pos h1)] at h
  exact h


/-- The three fixed auxiliary radii. -/
inductive Arm where
  | wide
  | small
  | terminal
deriving DecidableEq

def radius : Arm → ℝ
  | .wide => 0.208
  | .small => 0.089
  | .terminal => 0.237

def cut (x : ℕ) (a : Arm) : ℕ := ⌊(x:ℝ)^(radius a)⌋₊
def indices (x W : ℕ) (a : Arm) : Finset ℕ := by
  classical
  exact (Icc 1 (cut x a)).filter fun b => Squarefree b ∧ Nat.Coprime b W
def G (x W : ℕ) (a : Arm) : ℝ := ∑ b ∈ indices x W a, 1 / (Nat.totient b : ℝ)
def aux (x W n : ℕ) (i : Owner) (a : Arm) : ℝ :=
  (∑ b ∈ indices x W a, localProduct b n i) / G x W a

theorem cut_bounds (hx : 1 < x) (a : Arm) : 1 ≤ cut x a ∧ cut x a < x := by
  have h : (1:ℝ) < x := by exact_mod_cast hx
  constructor
  · apply Nat.le_floor
    simpa using Real.one_le_rpow h.le (show 0 ≤ radius a by cases a <;> norm_num [radius])
  · rw [cut,Nat.floor_lt (by positivity)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt h
      (show radius a < 1 by cases a <;> norm_num [radius])

theorem indices_iff {a : Arm} {b : ℕ} : b ∈ indices x W a ↔
    (1 ≤ b ∧ b ≤ cut x a) ∧ Squarefree b ∧ Nat.Coprime b W := by
  classical
  simp only [indices,mem_filter,mem_Icc]

theorem G_pos (hx : 1 < x) (W : ℕ) (a : Arm) : 0 < G x W a := by
  refine sum_pos' (fun _ _ => by positivity) ⟨1,indices_iff.mpr ?_,by simp⟩
  exact ⟨⟨le_rfl,(cut_bounds hx a).1⟩,squarefree_one,Nat.coprime_one_left W⟩

theorem aux_prime (i : Owner) {n : ℕ} (hx : 1 < x) (hn : x ≤ n)
    (hp : (n+shift i).Prime) (a : Arm) : aux x W n i a = 1 := by
  have h : (∑ b ∈ indices x W a, localProduct b n i) = G x W a := by
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨⟨_,hu⟩,hs,_⟩ := indices_iff.mp hb
    exact Harmonic.prime_local i hs ((hu.trans_lt (cut_bounds hx a).2).trans_le
      (hn.trans (Nat.le_add_right _ _))) hp
  rw [aux,h,div_self (G_pos hx W a).ne']

theorem leg_support (t : Trial) (i : Owner) (s : Ret i x) (hx : 1 < x)
    (he : eraseValue t W i s ≠ 0) {a : Arm} {b : ℕ}
    (hi : a = .terminal → cell s ≤ 26248) (hb : b ∈ indices x W a) :
    (retProduct s:ℝ)*b ≤ (x:ℝ)^(0.49960:ℝ) := by
  have h : (b:ℝ) ≤ (x:ℝ)^(radius a) :=
    (Nat.cast_le.mpr (indices_iff.mp hb).1.2).trans (Nat.floor_le (by positivity))
  have h₁ : (1:ℝ) < x := by exact_mod_cast hx
  have h₀ : (0:ℝ) < x := by linarith
  have e : y s + radius a ≤ 0.49960 := by
    have he' := retained_support t i s he
    cases a with
    | terminal =>
      have hm := inner_support s (hi rfl)
      norm_num [radius]
      linarith
    | wide => norm_num [radius]; linarith
    | small => norm_num [radius]; linarith
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h₁.le e)
  rw [Real.rpow_add h₀]
  exact mul_le_mul (ret_product i s hx le_rfl) h (by positivity) (by positivity)

theorem two_legs (t : Trial) (i : Owner) (s r : Ret i x) (hx : 1 < x)
    (hs : eraseValue t W i s ≠ 0) (hr : eraseValue t W i r ≠ 0)
    {a a' : Arm} {b c : ℕ} (hi : a = .terminal → cell s ≤ 26248)
    (hj : a' = .terminal → cell r ≤ 26248)
    (hb : b ∈ indices x W a) (hc : c ∈ indices x W a') :
    (retProduct s:ℝ)*b*((retProduct r:ℝ)*c) ≤ (x:ℝ)^(0.99920:ℝ) := by
  have h₀ : (0:ℝ) < x := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  rw [show (0.99920:ℝ) = 0.49960+0.49960 by norm_num,Real.rpow_add h₀]
  exact mul_le_mul (leg_support t i s hx hs hi hb) (leg_support t i r hx hr hj hc)
    (by positivity) (by positivity)

def piece (t : Trial) (W : ℕ) (i : Owner) (j : ℕ) (s : Ret i x) : ℝ :=
  if cell s = j then eraseValue t W i s else 0

def mass (t : Trial) (x W : ℕ) (i : Owner) (j : ℕ) : ℝ :=
  (BR x W)⁻¹^36 * ∑ s : Ret i x, piece t W i j s ^ 2 / phiRet s

/-- Intersection on the auxiliary integer only. In particular no condition
requiring coprimality between this integer and a retained root is present. -/
def diag (t : Trial) (x W : ℕ) (i : Owner) (j k : ℕ) (a a' : Arm) : ℝ :=
  (BR x W)⁻¹^72 * ∑ s : Ret i x, ∑ b ∈ indices x W a ∩ indices x W a',
    (1 / (Nat.totient b : ℝ)) *
      ((piece t W i j s / G x W a) * (piece t W i k s / G x W a') / phiRet s)

theorem diag_zero (t : Trial) (x W : ℕ) (i : Owner) {j k : ℕ} (hne : j ≠ k)
    (a a' : Arm) : diag t x W i j k a a' = 0 := by
  unfold diag
  suffices h : ∀ s : Ret i x, piece t W i j s = 0 ∨ piece t W i k s = 0 by
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun s _ => ?_
    rcases h s with g|g <;> simp [g]
  intro s
  by_cases e : cell s = j
  · exact Or.inr (by simp [piece,e,hne])
  exact Or.inl (by simp [piece,e])

theorem diag_norm (t : Trial) (hx : 1 < x) (hW : 0 < W) (i : Owner)
    (j : ℕ) (a : Arm) :
    (x:ℝ)/W * diag t x W i j j a a / Pscale x W = Bx x W / G x W a * mass t x W i j := by
  have x₀ : (x:ℝ) ≠ 0 := (show (0:ℝ)<x by exact_mod_cast Nat.zero_lt_of_lt hx).ne'
  have w₀ : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have b₀ := (Harmonic.Bx_pos hx hW).ne'
  have r₀ := (Harmonic.BR_pos hx hW).ne'
  have g₀ := (G_pos hx W a).ne'
  have e : diag t x W i j j a a =
      (BR x W)⁻¹^72 * ((∑ s : Ret i x, piece t W i j s ^ 2 / phiRet s) / G x W a) := by
    unfold diag
    rw [inter_self,sum_div]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_mul]
    change G x W a * _ = _
    rw [← sq,div_pow,div_eq_mul_inv _ (phiRet s),div_eq_mul_inv _ (phiRet s)]
    field_simp
  rw [e,Harmonic.Pscale_eq,mass]
  field_simp

def gram (t : Trial) (x W : ℕ) (i : Owner) (j k : ℕ) (a b : Arm) : ℝ :=
  (x:ℝ)/W * diag t x W i j k a b / Pscale x W
def vgram (t : Trial) (x W : ℕ) (i : Owner) (j k : ℕ) : ℝ :=
  Real.sqrt 0.996 ^ 2 * gram t x W i j k .wide .wide +
  Real.sqrt 0.004 ^ 2 * gram t x W i j k .small .small
def cross (t : Trial) (x W : ℕ) (i : Owner) (j k : ℕ) : ℝ :=
  Real.sqrt 0.996 ^ 2 * gram t x W i j k .terminal .wide +
  Real.sqrt 0.004 ^ 2 * gram t x W i j k .terminal .small

theorem outer_diag (t : Trial) (hx : 1 < x) (hW : 0 < W) (i : Owner) (j k : ℕ) :
    vgram t x W i j k = if j = k then
      (0.996 * (Bx x W / G x W .wide) + 0.004 * (Bx x W / G x W .small))
         * mass t x W i j else 0 := by
  by_cases h : j = k
  · subst k
    simp only [vgram,gram,diag_norm t hx hW,Real.sq_sqrt (show (0:ℝ) ≤ 0.996 by norm_num),
      Real.sq_sqrt (show (0:ℝ) ≤ 0.004 by norm_num),ite_true]
    ring
  simp [vgram,gram,h,diag_zero t x W i h]

theorem terminal_diag (t : Trial) (hx : 1 < x) (hW : 0 < W) (i : Owner) (j k : ℕ) :
    gram t x W i j k .terminal .terminal =
      if j = k then Bx x W / G x W .terminal * mass t x W i j else 0 := by
  by_cases h : j = k
  · subst k
    simp only [gram,diag_norm t hx hW,ite_true]
  simp [gram,h,diag_zero t x W i h]

theorem terminal_outer (t : Trial) (x W : ℕ) (i : Owner)
    {j k : ℕ} (hj : j ≤ 26248) (hk : 26248 < k) :
    cross t x W i j k = 0 := by
  have h : j ≠ k := (lt_of_le_of_lt hj hk).ne
  simp [cross,gram,diag_zero t x W i h]


/-- Removing precisely the detected non-unit residue uses the true
37 shifts. This is a different average from the ordinary auxiliary one. -/
def unitKernel (p : ℕ) [NeZero p] (i : Owner) (S T : Finset Owner) : ℝ :=
  (∑ a ∈ univ.erase (Local.residue p i), Local.factors S a * Local.factors T a) / (p-1:ℝ)

variable {p : ℕ} [NeZero p]

theorem unit_formula (hp : 168 < p) (i : Owner) (S T : Finset Owner)
    (hs : i ∉ S) (ht : i ∉ T) :
    unitKernel p i S T =
      ((p:ℝ) * (1 - S.card - T.card + (p:ℝ)*(S ∩ T).card) - 1) /
        (p-1:ℝ)^(S.card+T.card+1) := by
  have h : (p:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  have avg := Local.kernel_formula hp S T
  unfold Local.kernel at avg
  rw [div_eq_iff h] at avg
  unfold unitKernel
  rw [sum_erase_eq_sub (mem_univ _),avg,Local.product hp,Local.product hp,
    Local.root_count hp,Local.root_count hp,ite_eq_right hs,ite_eq_right ht]
  simp only [mul_zero,sub_zero,div_mul_div_comm,one_mul,← pow_add]
  rw [div_mul_eq_mul_div,← sub_div,← div_mul_eq_div_div,pow_succ]
  ring

theorem unit_empty (hp : 168 < p) (i : Owner) : unitKernel p i ∅ ∅ = 1 := by
  have h : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  rw [unit_formula hp i _ _ (by simp) (by simp)]
  simp [sub_ne_zero.mpr h.ne']

theorem unit_single (hp : 168 < p) (i : Owner) (l : Harmonic.Others i) :
    unitKernel p i {l.val} ∅ = -1 / (p-1:ℝ)^2 := by
  rw [unit_formula hp i _ _ (by simpa using l.property.symm) (by simp)]
  norm_num

theorem unit_square (hp : 168 < p) (i : Owner) (l : Harmonic.Others i) :
    unitKernel p i {l.val} {l.val} = ((p:ℝ)^2 - p - 1) / (p-1:ℝ)^3 := by
  have h : i ∉ ({l.val} : Finset Owner) := by simpa using l.property.symm
  rw [unit_formula hp i _ _ h h]
  simp only [inter_self,card_singleton,Nat.cast_one]
  ring

theorem unit_distinct (hp : 168 < p) (i : Owner) (l j : Harmonic.Others i)
    (hne : l ≠ j) :
    unitKernel p i {l.val} {j.val} = -((p:ℝ)+1) / (p-1:ℝ)^3 := by
  have hl : i ∉ ({l.val} : Finset Owner) := by simpa using l.property.symm
  have hj : i ∉ ({j.val} : Finset Owner) := by simpa using j.property.symm
  have h : ({l.val} : Finset Owner) ∩ {j.val} = ∅ := by
    ext a
    simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
    exact fun e => hne (Subtype.ext (e.1.symm.trans e.2))
  rw [unit_formula hp i _ _ hl hj,h]
  simp only [card_empty,card_singleton,Nat.cast_zero,Nat.cast_one]
  ring

#print axioms legal_of_nonzero
#print axioms true_erasure
#print axioms idx_upper
#print axioms total_support
#print axioms retained_support
#print axioms inner_support
#print axioms ret_product
#print axioms cut_bounds
#print axioms indices_iff
#print axioms G_pos
#print axioms aux_prime
#print axioms leg_support
#print axioms two_legs
#print axioms diag_zero
#print axioms diag_norm
#print axioms outer_diag
#print axioms terminal_diag
#print axioms terminal_outer
#print axioms unit_formula
#print axioms unit_empty
#print axioms unit_single
#print axioms unit_square
#print axioms unit_distinct
end
end PrimeGap37.GateAuditOrdinary

end



/-! target168_gateaudit_ordinary.md §6. A positive atom of a band mass
is impossible by the weighted insertion identity for the actual fragment
law. The probability of a zero band mass is not discarded. -/
open MeasureTheory PrimeGap186 Filter Finset
open scoped Classical ENNReal Topology
namespace PrimeGap37.GateAuditBand
open PrimeGap37.Helmert
open Insertion (Config Test added added_coe weighted fresh)
open SmallTail (law insert_law)
open GateAuditOrdinary (Arm radius G indices cut)
noncomputable section

def c : ℝ := 0.1499
theorem cap_pos : 0 < c := by norm_num [c]

theorem sharp (H : Finset ℕ) (a : Arm) :
    Tendsto (fun x : ℕ => G x (Mass.W H x) a / Harmonic.Bx x (Mass.W H x))
      atTop (𝓝 (radius a)) := by
  have ha : 0 < radius a := by cases a <;> norm_num [radius]
  have h := (sharp_harmonic_normalizer_tendsto H (radius a) ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he (x w : ℕ) : G x w a =
      ∑ b ∈ Finset.Icc 1 ⌊(x:ℝ)^(radius a)⌋₊,
        if Squarefree b ∧ b.Coprime w then 1/(b.totient:ℝ) else 0 := by
    unfold G indices cut
    exact Finset.sum_filter _ _
  simpa only [he,Mass.W,Harmonic.Bx,fragmentNormalization,Function.comp_def] using h

theorem outer_price (H : Finset ℕ) :
    Tendsto (fun x : ℕ =>
       0.996 * (Harmonic.Bx x (Mass.W H x) / G x (Mass.W H x) .wide) +
       0.004 * (Harmonic.Bx x (Mass.W H x) / G x (Mass.W H x) .small)) atTop
      (𝓝 (0.996 / 0.208 + 0.004 / 0.089)) := by
  have h := (((sharp H .wide).inv₀ (by norm_num [radius])).const_mul 0.996).add
    (((sharp H .small).inv₀ (by norm_num [radius])).const_mul 0.004)
  simp only [inv_div] at h
  simpa only [radius,div_eq_mul_inv] using h

theorem terminal_price (H : Finset ℕ) :
    Tendsto (fun x : ℕ =>
      Harmonic.Bx x (Mass.W H x) / G x (Mass.W H x) .terminal) atTop (𝓝 (1 / 0.237)) := by
  simpa only [radius,inv_div,one_div] using (sharp H .terminal).inv₀ (by norm_num [radius])

theorem no_positive_atom {A : Set ℝ} (ha : MeasurableSet A) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ X : Config ∂law c, (X : Measure ℝ).real A ≠ t := by
  let f : Test := fun z =>
    if (z.1 : Measure ℝ).real A = t then A.indicator (1 : ℝ → ℝ≥0∞) z.2 else 0
  have hf : Measurable f := by
    have hm : Measurable (fun z : Config × ℝ => (z.1 : Measure ℝ).real A) :=
      (((Measure.measurable_coe ha).comp measurable_subtype_coe).comp
        measurable_fst).ennreal_toReal
    exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
      ((measurable_const.indicator ha).comp measurable_snd) measurable_const
  have h₁ (X : Config) : fresh c f X = 0 := by
    unfold fresh
    refine (lintegral_congr_ae ?_).trans (lintegral_zero (μ:=volume.restrict (Set.Ioc 0 c)))
    have hn : ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioc 0 c), u ≠ t - (X : Measure ℝ).real A := by
      apply ae_iff.mpr
      simp only [ne_eq,not_not]
      exact measure_singleton _
    filter_upwards [hn,ae_restrict_mem (μ:=volume) (measurableSet_Ioc
      (a:=(0:ℝ)) (b:=c))] with u hu hv
    by_cases hua : u ∈ A
    · have he : (added X u : Measure ℝ).real A = (X : Measure ℝ).real A + u := by
        rw [Measure.real,Measure.real,added_coe,Measure.add_apply,Measure.smul_apply,
          Measure.dirac_apply' _ ha,Set.indicator_of_mem hua,Pi.one_apply,smul_eq_mul,mul_one,
          ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hv.1.le]
      have hm : (X : Measure ℝ).real A + u ≠ t := by intro e; apply hu; linarith
      simp only [f,he,ite_eq_right hm]
    simp [f,hua]
  have he := insert_law c hf
  simp_rw [h₁,lintegral_zero] at he
  filter_upwards [(lintegral_eq_zero_iff (Insertion.weighted_meas hf)).mp he] with X hX hx
  have h : weighted f X = (X : Measure ℝ) A := by
    simpa only [weighted,f,hx,ite_true] using
      (lintegral_indicator_one (μ:=(X:Measure ℝ)) ha)
  have hh : (X : Measure ℝ) A = 0 := h.symm.trans hX
  exact ht.ne (by simpa [Measure.real,hh] using hx)

structure Grid (m : ℕ) where
  a : Fin (m+2) → ℝ
  ordered : StrictMono a
  start : a 0 = 0
  stop : a (Fin.last (m+1)) = c

abbrev Axis (m : ℕ) := Fin (m+1) → ℝ
abbrev Box (m n : ℕ) := Fin n → Axis m
variable {m n : ℕ}
def bucket (g : Grid m) (k : Fin (m+1)) : Set ℝ := Set.Ioc (g.a k.castSucc) (g.a k.succ)
def region (g : Grid m) (S : Finset (Fin (m+1))) : Set ℝ := ⋃ k ∈ S, bucket g k
def values (g : Grid m) : Config → Axis m := fragmentBandMasses (m:=m) g.a
def axisLaw (g : Grid m) : Measure (Axis m) := (law c).map (values g)
def samples (g : Grid m) (n : ℕ) : Measure (Box m n) :=
  Measure.pi (fun _ : Fin n => axisLaw g)
def read (S : Finset (Fin (m+1))) (Y : Axis m) : ℝ := ∑ k ∈ S, Y k
def mass (U : Finset (Fin n)) (S : Finset (Fin (m+1))) (Y : Box m n) : ℝ :=
  ∑ i ∈ U, read S (Y i)

theorem values_meas (g : Grid m) : Measurable (values g) :=
  measurable_fragmentBandMasses (m:=m) g.a
theorem region_meas (g : Grid m) (S : Finset (Fin (m+1))) : MeasurableSet (region g S) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioc
theorem read_cont (S : Finset (Fin (m+1))) : Continuous (read S) := by
  unfold read
  fun_prop
theorem mass_cont (U : Finset (Fin n)) (S : Finset (Fin (m+1))) :
    Continuous (mass U S) := by
  unfold mass read
  fun_prop

instance (g : Grid m) : IsFiniteMeasure (axisLaw g) := by
  unfold axisLaw
  infer_instance

theorem region_disjoint (g : Grid m) {i j : Fin (m+1)} (h : i < j) :
    Disjoint (bucket g i) (bucket g j) := by
  have he : g.a i.succ ≤ g.a j.castSucc := g.ordered.monotone (show i.succ ≤ j.castSucc from h)
  exact Set.disjoint_left.mpr fun _ hu hv => (not_lt.mpr (hu.2.trans he)) hv.1

theorem read_value (g : Grid m) (S : Finset (Fin (m+1))) (X : Config) :
    read S (values g X) = (X : Measure ℝ).real (region g S) := by
  have hd : Set.PairwiseDisjoint (↑S) (bucket g) := by
    intro i _ j _ h
    rcases h.lt_or_gt with e|e
    · exact region_disjoint g e
    exact (region_disjoint g e).symm
  rw [region,measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioc)]
  apply sum_congr rfl
  intro i _
  rw [values,fragmentBandMasses,FiniteMeasure.restrict_mass]
  rfl

theorem read_ne (g : Grid m) (S : Finset (Fin (m+1))) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ Y ∂axisLaw g, read S Y ≠ t := by
  have hm : MeasurableSet {Y : Axis m | read S Y ≠ t} :=
    (measurableSet_eq_fun (read_cont S).measurable measurable_const).compl
  rw [axisLaw,ae_map_iff (values_meas g).aemeasurable hm]
  simpa only [read_value] using no_positive_atom (region_meas g S) ht

theorem component_ne (g : Grid m) (U : Finset (Fin n)) (S : Finset (Fin (m+1)))
    (t : ℝ) (j : Fin n) (hj : j ∈ U) :
    ∀ᵐ Y ∂samples g n, ¬ (0 < read S (Y j) ∧ mass U S Y = t) := by
  let ν := fun _ : Fin n => axisLaw g
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => Axis m) (fun i => i = j)
  have he := measurePreserving_piEquivPiSubtypeProd ν (fun i => i = j)
  have hm : MeasurableSet {Y : Box m n | ¬ (0 < read S (Y j) ∧ mass U S Y = t)} :=
    ((measurableSet_lt measurable_const
      ((read_cont S).measurable.comp (measurable_pi_apply j))).inter
      (measurableSet_eq_fun (mass_cont U S).measurable measurable_const)).compl
  change ∀ᵐ Y ∂Measure.pi ν, _
  rw [←he.symm.map_eq,ae_map_iff e.symm.measurable.aemeasurable hm]
  have hpair := hm.preimage e.symm.measurable
  rw [Set.preimage_ofPred_eq] at hpair
  apply (Measure.ae_prod_iff_ae_ae hpair).2
  apply (Measure.ae_ae_comm (p:=fun z y =>
    ¬ (0 < read S (e.symm (z,y) j) ∧ mass U S (e.symm (z,y)) = t)) hpair).2
  filter_upwards [] with y
  let : Fintype {i : Fin n // i = j} := Subtype.fintype (fun i => i = j)
  let v := t - mass (U.erase j) S (e.symm (0,y))
  have hbad : ∀ᵐ z ∂Measure.pi (fun i : {i : Fin n // i = j} => ν i),
      0 < v → read S (z ⟨j,rfl⟩) ≠ v := by
    by_cases h : 0 < v
    · have hw := (Measure.quasiMeasurePreserving_eval
        (fun i : {i : Fin n // i = j} => ν i) ⟨j,rfl⟩).ae (read_ne g S h)
      exact hw.mono fun _ hn _ => hn
    exact ae_of_all _ fun _ h' => (h h').elim
  refine hbad.mono ?_
  intro z hz hq
  have hj' : e.symm (z,y) j = z ⟨j,rfl⟩ := by
    simp [e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd]
  have hrest : mass (U.erase j) S (e.symm (z,y)) = mass (U.erase j) S (e.symm (0,y)) := by
    refine sum_congr rfl fun i hi => ?_
    simp [e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,(mem_erase.mp hi).1]
  have heq : read S (z ⟨j,rfl⟩) = v := by
    unfold v
    rw [eq_sub_iff_add_eq,←hj',←hrest,←hq.2]
    exact add_sum_erase U (fun i => read S (e.symm (z,y) i)) hj
  exact hz (heq ▸ (hj' ▸ hq.1)) heq

theorem mass_ne (g : Grid m) (U : Finset (Fin n)) (S : Finset (Fin (m+1)))
    {t : ℝ} (ht : 0 < t) : ∀ᵐ Y ∂samples g n, mass U S Y ≠ t := by
  have h : ∀ᵐ Y ∂samples g n, ∀ j ∈ U, ¬ (0 < read S (Y j) ∧ mass U S Y = t) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => component_ne g U S t j hj
  filter_upwards [h] with Y hY he
  have hp : 0 < ∑ i ∈ U, read S (Y i) := ht.trans_eq he.symm
  exact (not_le.mpr hp) (sum_nonpos fun j hj => not_lt.mp (fun hpos => hY j hj ⟨hpos,he⟩))

theorem full_read (g : Grid m) (X : Config) :
    read univ (values g X) = ((X.restrict (Set.Ioc (0:ℝ) c)).mass:ℝ) := by
  simpa only [read,values,g.start,g.stop] using
    sum_fragmentBandMasses (m:=m) g.a g.ordered.monotone X

theorem total_pos (g : Grid m) : ∀ᵐ Y ∂axisLaw g, 0 < read univ Y := by
  have hm : MeasurableSet {Y : Axis m | 0 < read univ Y} :=
    measurableSet_lt measurable_const (read_cont _).measurable
  rw [axisLaw,ae_map_iff (values_meas g).aemeasurable hm]
  have ac : (law c).map SmallTail.length ≪ volume := by
    rw [law,Measure.map_smul _ SmallTail.length_meas.aemeasurable]
    unfold SmallTail.length
    rw [normalized_fragmentLaw_mass_eq_dickman c cap_pos]
    exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have h₀ := ac (measure_singleton (0:ℝ))
  rw [Measure.map_apply SmallTail.length_meas (measurableSet_singleton _)] at h₀
  change law c {X | SmallTail.length X = 0} = 0 at h₀
  have hn : ∀ᵐ X ∂law c, SmallTail.length X ≠ 0 := by
    apply ae_iff.mpr
    simpa only [ne_eq,not_not] using h₀
  have hs : ∀ᵐ X : Config ∂law c, X.restrict (Set.Ioc (0:ℝ) c) = X :=
    Measure.ae_smul_measure (ae_restrict_Ioc_fragmentLaw c) _
  filter_upwards [hn,hs] with X hx hX
  rw [full_read,hX]
  exact lt_of_le_of_ne X.mass.coe_nonneg hx.symm

theorem total_sample_pos (g : Grid m) (j : Fin n) :
    ∀ᵐ Y ∂samples g n, 0 < read univ (Y j) :=
  (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => axisLaw g) j).ae (total_pos g)

#print axioms PrimeGap186.sharp_harmonic_normalizer_tendsto
#print axioms PrimeGap186.normalized_fragmentLaw_mass_eq_dickman
#print axioms Insertion.weighted_insert
#print axioms cap_pos
#print axioms sharp
#print axioms outer_price
#print axioms terminal_price
#print axioms no_positive_atom
#print axioms values_meas
#print axioms region_meas
#print axioms read_cont
#print axioms mass_cont
#print axioms region_disjoint
#print axioms read_value
#print axioms read_ne
#print axioms component_ne
#print axioms mass_ne
#print axioms full_read
#print axioms total_pos
#print axioms total_sample_pos
end
end PrimeGap37.GateAuditBand
