import Target168PreUXTriCharge
/-! Song–Yue, 80_proof.tex at 1529–1545 and 1598–1608.
Two independent physical statements, with no GateAudit, tricolour
keys, moving roots, labels, or shift in their parameters. They remain
explicit hypotheses. The proof below specializes them to the actual
finite label sets, rather than assuming a bound for those sets. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace PrimeGap37.PreUX
open PreThree PreDiv PreShared PreRegular
open GateAuditCenter (Test)
open Helmert.Box (Owner)
open PreU ExtT
open RoughSchedule (read)
set_option maxHeartbeats 1000000
variable {x j k : ℕ} {i : Owner} {T : Test}

/-- Primitive shared sixth trace, physical average. The interval
constant 2 and polynomial exponent 2 are the only ones used. -/
def sy_physical (x : ℕ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → M ≤ x → ∀ N : ℕ, SYPrimitive x 2 2 M (litLoss x) N

/-- Selected divisor bound on the full positive short interval,
with the original corrected columns and one selector per modulus. -/
def sy_divisor (x : ℕ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → M ≤ x → ∀ d : ℕ, 0 < d → d ≤ x →
    SY828 (Icc 1 ⌊2*M⌋₊) M d (litLoss x)

theorem fixed_subpower (C : ℝ) :
    ∀ᶠ x : ℕ in atTop, C * (x:ℝ)^(PreDiv.eps/200) ≤ litLoss x := by
  have ht : 0 < PreDiv.eps / 200 := div_pos PreDiv.eps_pos (by norm_num)
  filter_upwards [((tendsto_rpow_atTop ht).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop C),
    eventually_gt_atTop 0] with x h hx
  have h' : C ≤ (x:ℝ)^(PreDiv.eps/200) := h
  refine (mul_le_mul_of_nonneg_right h' (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity),litLoss,show PreDiv.eps/200+PreDiv.eps/200 =
    PreDiv.eps/100 by ring]

theorem full_interval {M : ℝ} (hM : 1 ≤ M) :
    (Icc 1 ⌊2*M⌋₊ : Finset ℕ).Nonempty ∧
    ∀ n ∈ Icc 1 ⌊2*M⌋₊, 1 ≤ n ∧ (n:ℝ) ≤ 2*M := by
  have h : (1:ℝ) ≤ 2*M := by linarith
  refine ⟨⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using h)⟩⟩,?_⟩
  intro n hn
  exact ⟨(mem_Icc.mp hn).1,(Nat.cast_le.mpr (mem_Icc.mp hn).2).trans
    (Nat.floor_le (by linarith))⟩

theorem selected_scale {d F : ℕ} {n : ℕ+} {L M : ℝ} {D : ℕ}
    (hF : 0 < F) (hd : d ≤ x) (hM : 1 ≤ L) (hl : L ≤ M)
    (hn : (d:ℝ) ≤ 2*((F:ℝ)*n.val)) (hn' : (F:ℝ)*n.val ≤ 2*d)
    (hD : L ≤ (D:ℝ)) (hD' : (D:ℝ) < 2*L) :
    1/2 ≤ (d:ℝ)/F ∧ (d:ℝ)/F ≤ x ∧
    (d:ℝ)/F ≤ 2*n.val ∧ (n.val:ℝ) ≤ 2*((d:ℝ)/F) ∧
    1 ≤ (D:ℝ) ∧ (D:ℝ) < 2*M := by
  have hn1 : (1:ℝ) ≤ n.val := by exact_mod_cast n.property
  have hF1 : (1:ℝ) ≤ F := by exact_mod_cast hF
  have hF0 := zero_lt_one.trans_le hF1
  have hle := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) F) hn1).trans hn'
  refine ⟨(le_div_iff₀ hF0).mpr (by linarith),
    (div_le_self (Nat.cast_nonneg _) hF1).trans (Nat.cast_le.mpr hd),
    (div_le_iff₀ hF0).mpr (by linarith),?_,hM.trans hD,by linarith⟩
  rw [←mul_div_assoc,le_div_iff₀ hF0,mul_comm]
  exact hn'

theorem short_exponent (hl : ExtY.Legal T j k) :
    read (actualRow T).2.2.1 + micro ≤ 0.129486 := by
  have hv : ∀ r ∈ RoughSchedule.grid, r.2.2.1 ≤ 129485 := by decide
  have hh : ((actualRow T).2.2.1:ℝ) ≤ 129485 := by
    exact_mod_cast hv _ (actualRow_spec hl).1
  unfold RoughSchedule.read ExtT.micro
  linarith

theorem short_scale (hl : ExtY.Legal T j k) (hx : 1 ≤ x)
    {m : ℝ} (hm : 0 ≤ m) (hu : m ≤ read (actualRow T).2.2.1 + micro) :
    1 ≤ (x:ℝ)^m ∧ (x:ℝ)^m ≤ x := by
  have h1 : (1:ℝ) ≤ x := by exact_mod_cast hx
  exact ⟨Real.one_le_rpow h1 hm,
    (Real.rpow_le_rpow_of_exponent_le h1
      (hu.trans ((short_exponent hl).trans (by norm_num : (0.129486:ℝ) ≤ 1)))).trans_eq
      (Real.rpow_one _)⟩

theorem actualSY_of_sources (hl : ExtY.Legal T j k) (i : Owner) (b : ℕ)
    (hx : 1 ≤ x) (hp : sy_physical x) (hd : sy_divisor x) : actualSY T i b x := by
  intro s _ t _ _ _ m hm hu
  obtain ⟨h1,h2⟩ := short_scale hl hx hm hu
  exact ⟨hp _ h1 h2 _,hd _ h1 h2⟩

theorem sy_event (hl : ExtY.Legal T j k) (i : Owner) (b : ℕ)
    (hp : ∀ᶠ x : ℕ in atTop, sy_physical x)
    (hd : ∀ᶠ x : ℕ in atTop, sy_divisor x) :
    ∀ᶠ x : ℕ in atTop, actualSY T i b x := by
  filter_upwards [hp,hd,eventually_ge_atTop 1] with x h1 h2 h3
  exact actualSY_of_sources hl i b h3 h1 h2

#print axioms fixed_subpower
#print axioms full_interval
#print axioms selected_scale
#print axioms short_exponent
#print axioms short_scale
#print axioms actualSY_of_sources
#print axioms sy_event
end PrimeGap37.PreUX
