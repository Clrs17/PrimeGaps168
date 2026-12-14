import Target168PreSTag

/-! Same three-range distribution with the original tagged prime fibre.
The active labels remain independent of the CRT lift and all moduli. -/
open Finset Filter PrimeGap186
open scoped Classical
noncomputable section
namespace PrimeGap37.PreTag
open PeriodFront.Outer
open Helmert GateAuditFrozen RoughChoice PreU PreUX ExtY
open GateAuditCenter (Test)
open RoughLabel (a lam)
open UnifiedError (discrepancy)
open Helmert.Box (Owner)
variable {k x R b c e j l : ℕ} {i : Owner} {o : Bool} {w : Tag}

def primary (k e x : ℕ) (w : Tag) :=
  let R := resolution e x
  side (first k x R w.1 (decode w.2.key).1) R x (decode w.2.key).2.1
def tagged (k e x : ℕ) (w : Tag) :=
  let R := resolution e x
  side (second k x R w.1 (decode w.2.key).1) R x (decode w.2.key).2.2
def lhs (k e : ℕ) (o : Bool) := if o then primary k e else tagged k e
def rhs (k e : ℕ) (o : Bool) := if o then tagged k e else primary k e
def big (x : ℕ) (w : Tag) := M x w.2
def small (x : ℕ) (w : Tag) := N x w.2

theorem as_conv (hR : 12 ≤ resolution e x) (hx : 168 ≤ x) (h : live k i e o x w)
    (n : ℕ) :
    finiteConvolution (lhs k e o x w) (rhs k e o x w) n =
      if n ∈ Icc 1 (3*x) then (entry k x (resolution e x) w.1 w.2.key n:ℂ) else 0 := by
  have hc := box_window (G:=second k x (resolution e x) w.1 (decode w.2.key).1)
    hR hx (decoded h.2.1).2 n
  cases o
  · rw [convolve_comm]; exact hc
  exact hc

theorem uniform (hk : k < 18) (i : Owner) (e : ℕ) (o : Bool) :
    Uniform (live k i e o) (fun x w => markScale o x w.2) (fun x w => restScale o x w.2)
      (primary k e) (tagged k e) (1/2) 4 1 3 1 := by
  have hd : ∀ᶠ x : ℕ in atTop, ∀ w, live k i e o x w →
    valid x (markScale o x w.2) (restScale o x w.2) (1/2) 4 1 3
      (primary k e x w) (tagged k e x w) := by
    filter_upwards [tag_head hk,PreTag.count k i e hk,eventually_ge_atTop 168,
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with x hf hr hx hlog
    intro w hw
    obtain ⟨h1,h2,h3,h4,_,hy,hy',hz,hz'⟩ := cell_size hk hx hw
    have hR : 4 ≤ resolution e x := le_trans (by norm_num) hr.1
    have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    have hsmall := Real.rpow_le_rpow_of_exponent_le hx1
      (show (0.3:ℝ) ≤ a k by linarith [(ExtQ.a_bounds hk).1])
    have hm := hsmall.trans h3
    have hn := hsmall.trans h4
    have ha : markScale o x w.2 * restScale o x w.2 = M x w.2 * N x w.2 := by
      cases o
      · exact mul_comm _ _
      rfl
    refine ⟨h1.trans ha.ge,ha.le.trans h2,?_,?_,?_,?_⟩
    · cases o
      · exact hn
      exact hm
    · cases o
      · exact hm
      exact hn
    · exact slab_support hR hw.2.2.1 hy hy' (fun _ h =>
        head_axis hlog (decoded hw.2.1).1 (hf _ _ hw.1) h)
    exact slab_support hR hw.2.2.2.1 hz hz' (fun _ h => tagged_axis hlog h)
  refine ⟨by norm_num,by norm_num,by norm_num,hd,?_⟩
  intro A hA
  obtain ⟨K,hK,hs⟩ := marked_sw A hA
  refine ⟨K,hK,?_⟩
  filter_upwards [hd,hs,PreTag.count k i e hk,eventually_ge_atTop 168] with x hdata hsw hr hx
  intro w hw
  obtain ⟨_,hp,hm,hn,_,hf⟩ := hdata w hw
  have hx4 : (4:ℝ) ≤ x := by exact_mod_cast (show 4 ≤ x by omega)
  have hx1 : (1:ℝ) ≤ x := by linarith
  have h0 := Real.one_le_rpow hx1 (show (0:ℝ) ≤ 0.3 by norm_num)
  have hu : restScale o x w.2 ≤ (x:ℝ)^2 := calc
    _ ≤ markScale o x w.2 * restScale o x w.2 :=
      le_mul_of_one_le_left (zero_le_one.trans (h0.trans hn)) (h0.trans hm)
    _ ≤ 4*x := hp
    _ ≤ (x:ℝ)^2 := by rw [sq]; gcongr
  have hR : 4 ≤ resolution e x := le_trans (by norm_num) hr.1
  have hz := (cell_size hk hx hw).2.2.2.2.2.2.2.2
  exact hsw _ ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1:ℝ)/8 ≤ 0.3)).trans hn)
    hu k (resolution e x) w.1 (decode w.2.key).1 (decode w.2.key).2.2 ((x:ℝ)^lam k) hk hf
    (fun _ h => slab_ub hR hw.2.2.2.1 hz h)

theorem weaken {ι : Type*} {active : ℕ → ι → Prop} {M N : ℕ → ι → ℝ}
    {α β : ℕ → ι → ℕ →₀ ℂ} {c C W : ℝ} {k s : ℕ} (u : Uniform active M N α β c C W k s) :
    UniformEighth active M N α β c C W k s := by
  refine ⟨u.lower,u.upper,u.bound,?_,u.sw⟩
  filter_upwards [u.data,eventually_ge_atTop 1] with x h hx
  intro i hi
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h i hi
  have hp := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx : (1:ℝ) ≤ x)
    (by norm_num : (1:ℝ)/8 ≤ 0.3)
  exact ⟨h1,h2,hp.trans h3,hp.trans h4,h5,h6⟩

theorem oriented (hk : k < 18) (i : Owner) (e : ℕ) (o : Bool) :
    EitherSide (live k i e o) big small (lhs k e o) (rhs k e o) (1/2) 4 1 3 1 ∧
    EitherEighth (live k i e o) big small (lhs k e o) (rhs k e o) (1/2) 4 1 3 1 := by
  have h := uniform hk i e o
  cases o
  · exact ⟨Or.inr h,Or.inr (weaken h)⟩
  exact ⟨Or.inl h,Or.inl (weaken h)⟩

theorem b1_size (hk : k < 18) (i : Owner) (e : ℕ) (o : Bool) :
    BOneSize (live k i e o) small (ExtT.b1Sigma0 (RoughSchedule.read (actualRow (.single k)).2.1)) := by
  filter_upwards [eventually_ge_atTop 168] with x hx
  intro w hw
  have h := (cell_size hk hx hw).2.2.2
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hs := size_slack (.single k)
  rw [height_single] at hs
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hx1 hs).trans h.1,h.2.1⟩

#print axioms as_conv
#print axioms uniform
#print axioms weaken
#print axioms oriented
#print axioms b1_size
end PrimeGap37.PreTag
end
