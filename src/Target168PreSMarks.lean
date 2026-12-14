import Target168PreSTailDecay

/-! Bilinear §5–7. Count the real (E₁,E₂,e) labels and numbered lines,
then average gcd(w,w') over the injective physical columns in one row. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

theorem DivCap.zero {x U : ℝ} (h : DivCap x U) (n : ℕ) (hn : (n:ℝ) ≤ 64*x) :
    (n.divisors.card:ℝ) ≤ U := by
  by_cases e : n = 0
  · simpa [e] using h.1
  exact h.2 _ e hn

theorem mark_sum {x U Z : ℝ} (hU : DivCap x U) (hZ : 0 ≤ Z)
    {δ L m κ : ℕ} (hd : (δ:ℝ) ≤ 64*x) (hl : (L:ℝ) ≤ 64*x) (hm : m ≤ κ) :
    (∑ E₁ ∈ δ.divisors, ∑ E₂ ∈ (L/δ).divisors, ∑ _m ∈ range m, ∑ _e ∈ (E₁*E₂).divisors,
      Z) ≤ U^3 * κ * Z := by
  have hu := hU.1
  have h₂ := hU.zero (L/δ) ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hl)
  calc
    _ ≤ ∑ _ ∈ δ.divisors, ∑ _ ∈ (L/δ).divisors, ∑ _ ∈ range m, U*Z := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun _ _ => ?_
      have he : i*j ≤ L := (Nat.mul_le_mul (Nat.le_of_dvd (Nat.pos_of_ne_zero
        (Nat.mem_divisors.mp hi).2) (Nat.mem_divisors.mp hi).1)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hj).2) (Nat.mem_divisors.mp hj).1)).trans
        (Nat.mul_div_le _ _)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hU.zero _ ((Nat.cast_le.mpr he).trans hl)) hZ
    _ ≤ U*(U*((κ:ℝ)*(U*Z))) := by
      simp only [sum_const,nsmul_eq_mul,card_range]
      have h₁ := hU.zero δ hd
      gcongr
    _ = _ := by ring

variable {p : Scales drift} {S : Finset Member} {V D : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o y : Outer.Label} {χ : Palette G} {dual : Bool}
    (a : Assigned p S V G dual o) {pick : ℕ → ℕ} {t t' : Entry}

include a in
theorem Choice.joined_cap (c : Choice S D p.D pick)
    (ht : t ∈ cells S χ dual V o y) (hu : t' ∈ cells S χ dual V o y) :
    (joined dual V y t t':ℝ) ≤ 64*p.x := by
  obtain ⟨u,ha,hb⟩ := c.actual a ht hu (one_dvd _)
  have hp := u.period (one_dvd _)
  have hr : (y.1/pick y.1*(1*(pick y.1/1)),y.2.1,y.2.2) = y := by
    rw [Nat.div_one,one_mul,Nat.div_mul_cancel (c.facts ht).1]
  rw [hr,ha,hb,one_mul,one_mul] at hp
  have h := u.upper_period (one_dvd _)
  rw [one_mul,Nat.cast_one,mul_one] at h
  rw [hp]
  have hc := one_le_pow₀ p.cone (n:=2)
  have hg := one_le_mul_of_one_le_of_one_le p.ha u.pair.gone
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hc).trans
    ((le_mul_of_one_le_right (by positivity) hg).trans
    (h.trans (mul_le_mul_of_nonneg_left p.hL (by norm_num))))

include a in
theorem Assigned.row_gcd (χ : Palette G) (y : Outer.Label) :
    (∑ t ∈ cells S χ dual V o y, ∑ t' ∈ cells S χ dual V o y,
       (Nat.gcd (column dual V t) (column dual V t'):ℝ)) ≤
       16*p.Vp^2*(1+Real.log (p.Jw:ℝ)) := by
  let T := cells S χ dual V o y
  let f := fun z : Entry × Entry => (column dual V z.1, column dual V z.2)
  have hin : Set.InjOn f (↑(T ×ˢ T) : Set (Entry × Entry)) := by
    intro v hv w hw he
    exact Prod.ext (cells_inj a.held (mem_product.mp hv).1 (mem_product.mp hw).1 (congrArg Prod.fst he))
      (cells_inj a.held (mem_product.mp hv).2 (mem_product.mp hw).2 (congrArg Prod.snd he))
  have hp : ∀ z ∈ (T ×ˢ T).image f, Pair p y.2.1 y.2.2 z.1 z.2 := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact a.pair (mem_product.mp hv).1 (mem_product.mp hv).2
  have hh := pair_sum hp
  rw [sum_image hin,sum_product] at hh
  exact hh

namespace Grid
variable {a} (g : Grid a χ i j ℓ)

theorem gcd_total {U : ℝ} (hU : DivCap p.x U) :
    (∑ q ∈ g.points, (Nat.gcd q.w.1 q.w.2:ℝ)) ≤
      2*p.R*(4*(p.Q/p.c)^2/p.Vp) *
      (U^3*(Int.gcd p.c ℓ:ℝ)*(16*p.Vp^2*(1+Real.log (p.Jw:ℝ)))) := by
  have hu := hU.1
  have hl := log_one_nn p.Jw
  have hx := p.xone
  rw [points,coded,sum_image (encode_inj a.held (fun m hm => (g.choice.valid m hm).1))]
  simp only [sources,sum_sigma,sum_product,encode,Code.w]
  refine le_trans (b:=∑ _ ∈ rows S χ dual V o, U^3*(Int.gcd p.c ℓ:ℝ)*
    (16*p.Vp^2*(1+Real.log (p.Jw:ℝ)))) ?_ ?_
  · refine sum_le_sum fun y hy => ?_
    obtain ⟨hc,hi⟩ := row_units a.held g.hi hy
    have hm := line_count hc hi j ℓ
    have hm' : (lines o.1 y.1 i j ℓ).card ≤ Int.gcd p.c ℓ := by rwa [a.c]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.row_gcd χ y) (by positivity))
    simp only [mul_sum]
    refine sum_le_sum fun t ht => sum_le_sum fun u hu' => ?_
    have hd := (g.choice.facts ht).2.2
    have hδ : (g.pick y.1:ℝ) ≤ 64*p.x := by linarith only [hd,g.dy.short_upper.2,hx]
    exact mark_sum hU (Nat.cast_nonneg _) hδ (Choice.joined_cap a g.choice ht hu') hm'
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (a.rows_card χ) (by positivity)

end Grid
#print axioms Grid.gcd_total
#print axioms DivCap.zero
#print axioms mark_sum
#print axioms Choice.joined_cap
#print axioms Assigned.row_gcd
end PrimeGap37.PreS
end


/-! Bilinear §5. Combined signed debit on the residual terms, at true
long and short scales, prior to the square root and panel sums. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

def rowFactor (C : ℝ) (ψ χ : 𝓢(ℝ,ℂ)) (n : ℕ) :=
  2*(C+3)+1024*Window.cap ψ χ+decayCap χ n

theorem rowFactor_nn {C : ℝ} (hC : 0 ≤ C) (ψ χ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    0 ≤ rowFactor C ψ χ n := by
  unfold rowFactor
  have h := (cap_bounds ψ χ).1
  have hd := decayCap_nn χ n
  positivity

theorem combine_three {x C g P c N b d : ℝ} (hx : 1 ≤ x) (hg : 1 ≤ g)
    (hp : 0 ≤ P) (hc : 1 ≤ c) (hn : 0 ≤ N) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    2*x^(-0.000002+11*drift)*g*(P*(C+3)*c*N) +
    1024*x^(-0.20+3*drift)*(P*b*c*N) + x^(-1:ℝ)*(P*d*N) ≤
    g*(x^(-0.000002+11*drift)*(2*(C+3)+1024*b+d)*P*c*N) := by
  let X := x^(-0.000002+11*drift)
  have hu : x^(-0.20+3*drift) ≤ X :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num [drift])
  have ht : x^(-1:ℝ) ≤ X :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num [drift])
  have hz : 0 ≤ X := by unfold X; positivity
  have hh : x^(-0.20+3*drift) ≤ X*g := hu.trans (le_mul_of_one_le_right hz hg)
  have hh' : x^(-1:ℝ) ≤ X*g*c := ht.trans ((le_mul_of_one_le_right hz hg).trans
    (le_mul_of_one_le_right (by positivity) hc))
  refine le_trans (b:=2*X*g*(P*(C+3)*c*N) + 1024*(X*g)*(P*b*c*N) + X*g*c*(P*d*N)) ?_ ?_
  · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by norm_num)) (by positivity)))
      (mul_le_mul_of_nonneg_right hh' (by positivity))
  · exact le_of_eq (by unfold X; ring)

def Scales.perMark (p : Scales drift) (C J : ℝ) (n : ℕ) :=
  p.x^(-0.000002+11*drift)*rowFactor C p.ψ p.χ n*p.coefCap J*p.c*p.N

def Scales.axisLoss (p : Scales drift) (C J U : ℝ) (n : ℕ) :=
  128*U^3*((1+2/drift)*p.x^drift)*p.x^(-0.000002+11*drift)*
    rowFactor C p.ψ p.χ n*(J*p.x^drift)^2*(Window.cap p.ψ p.χ)^2

theorem Scales.axisLoss_nn (p : Scales drift) {C J U : ℝ} (hC : 0 ≤ C)
    (hU : 0 ≤ U) (n : ℕ) : 0 ≤ p.axisLoss C J U n := by
  have hd := drift_pos
  have hx := p.xone
  have h := rowFactor_nn hC p.ψ p.χ n
  unfold Scales.axisLoss
  positivity

namespace Grid
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} [NeZero o.1] {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (z : Member → ℂ) (α : ℕ)

theorem mark_rate (q : Code) (hq : q ∈ g.points)
    (hα : α.Coprime G) (hj : j.Coprime G)
    (hφ : ∀ t, |g.φ t| ≤ 1) (hC : 0 ≤ g.C) (ho : o ∈ panels S dual V) {n : ℕ}
    (hn : 5 ≤ drift*n) {J : ℝ}
    (hpair : ∀ h h' : ℤ,
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J) :
    ‖g.detAxis z α q hq + g.kAxis z α q hq + g.tail z α q hq‖ ≤
      (Nat.gcd q.w.1 q.w.2:ℝ)*p.perMark g.C J n := by
  have h₁ := g.det_rate z α q hq hφ hC ho hpair
  have h₂ := g.k_rate z α q hq hα hj hpair
  have h₃ := g.tail_rate z α q hq hpair hn
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans (combine_three p.xone (g.data q hq).row.pair.gone
    (p.coefCap_nn J) p.cone p.hn.le (zero_le_one.trans (cap_bounds p.ψ p.χ).1) (decayCap_nn p.χ n)))

set_option maxHeartbeats 1800000 in
omit [NeZero o.1] in
theorem mark_total (hC : 0 ≤ g.C) (J : ℝ) (n : ℕ) {U : ℝ} (hU : DivCap p.x U) :
    (∑ q ∈ g.points, (Nat.gcd q.w.1 q.w.2:ℝ))*p.perMark g.C J n ≤
      p.restore^2 * (p.axisLoss g.C J U n * p.rightMain ℓ) := by
  have hu := hU.1
  have hx := p.xone
  have hN := p.hn
  have hr := p.hr
  have hv := p.Vppos
  have hf := rowFactor_nn hC p.ψ p.χ n
  have hm : 0 ≤ p.perMark g.C J n := by
    have hc := p.coefCap_nn J
    unfold Scales.perMark
    positivity
  refine (mul_le_mul_of_nonneg_right (g.gcd_total hU) hm).trans ?_
  have hh := mul_le_mul_of_nonneg_left g.dy.log_bounds.2 (by positivity : 0 ≤ 16*p.Vp^2)
  have hu' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ U^3*(Int.gcd p.c ℓ:ℝ))
  have hv' := mul_le_mul_of_nonneg_left hu'
    (by positivity : 0 ≤ 2*p.R*(4*(p.Q/p.c)^2/p.Vp))
  refine (mul_le_mul_of_nonneg_right hv' hm).trans_eq ?_
  rw [Scales.perMark,Scales.axisLoss,Scales.rightMain,Scales.coefCap]
  ring

set_option maxHeartbeats 1800000 in
theorem axes_right (hα : α.Coprime G) (hj : j.Coprime G)
    (hφ : ∀ t, |g.φ t| ≤ 1) (hC : 0 ≤ g.C) (ho : o ∈ panels S dual V) {n : ℕ}
    (hn : 5 ≤ drift*n) {J U : ℝ} (hU : DivCap p.x U)
    (hpair : ∀ (q : Code) (hq : q ∈ g.points) (h h' : ℤ),
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J) :
    ‖g.detTotal z α + g.kTotal z α + g.tailTotal z α‖ ≤
      p.restore^2 * (p.axisLoss g.C J U n * p.rightMain ℓ) := by
  rw [detTotal,kTotal,tailTotal,←sum_add_distrib,←sum_add_distrib]
  refine le_trans ?_ (g.mark_total hC J n hU)
  rw [←sum_attach g.points (fun q => (Nat.gcd q.w.1 q.w.2:ℝ)),sum_mul]
  refine norm_sum_le_of_le _ ?_
  exact fun q _ => g.mark_rate z α q.val q.property hα hj hφ hC ho hn (hpair q.val q.property)

end Grid
#print axioms rowFactor_nn
#print axioms combine_three
#print axioms Scales.axisLoss_nn
#print axioms Grid.mark_rate
#print axioms Grid.mark_total
#print axioms Grid.axes_right
end PrimeGap37.PreS
end


/-! Bilinear §7. Take the square root with the exact lineCost, then
sum original ℓ, palette, panel and sign-pair labels. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open ExtG PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

def Scales.axesCap (p : Scales drift) (B C J U : ℝ) (n : ℕ) :=
  Real.sqrt ((8*(C+3)*B^4)*p.axisLoss C J U n) * p.Mlong * p.N

namespace Grid
variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o : Outer.Label} [NeZero o.1] {χ : Palette G} {dual : Bool}
    {a : Assigned p S V G dual o}
    (g : Grid a χ i j ℓ) (z : Member → ℂ) (α : ℕ)

theorem pay (B : ℝ) (hα : α.Coprime G) (hj : j.Coprime G)
    (hφ : ∀ t, |g.φ t| ≤ 1) (hC : 0 ≤ g.C) (ho : o ∈ panels S dual V) (hm : 0 ≤ p.Mlong)
    {n : ℕ} (hn : 5 ≤ drift*n) {J U : ℝ} (hU : DivCap p.x U)
    (hpair : ∀ (q : Code) (hq : q ∈ g.points) (h h' : ℤ),
      ‖pairCoef χ z (g.data q hq).row.t (g.data q hq).row.t' p.Mlong p.ψ h h'‖ ≤ p.coefCap J) :
    Real.sqrt (lineCost S χ dual V o B p.N g.C ℓ *
      ‖g.detTotal z α + g.kTotal z α + g.tailTotal z α‖) ≤
      p.axesCap B g.C J U n * kweight o.1 ℓ := by
  have hr := p.hr
  have hp := p.hn
  have hq := p.hq
  have hv := p.Vppos
  have hc := p.hc
  have hf : 0 ≤ p.restore := by unfold Scales.restore; positivity
  have hs := p.axisLoss_nn (J:=J) hC hU.1 n
  have hleft : 0 ≤ p.leftMain ℓ := by unfold Scales.leftMain; positivity
  let T := Real.sqrt ((8*(g.C+3)*B^4)*p.axisLoss g.C J U n)
  have ht : 0 ≤ T := Real.sqrt_nonneg _
  have hsq : T^2 = (8*(g.C+3)*B^4)*p.axisLoss g.C J U n := Real.sq_sqrt (by positivity)
  have h := mul_le_mul (a.left_bound g.dy ho χ ℓ B g.C hC)
    (g.axes_right z α hα hj hφ hC ho hn hU hpair) (norm_nonneg _) (by positivity)
  have heq : 8*(g.C+3)*B^4*p.leftMain ℓ *
        (p.restore^2 * (p.axisLoss g.C J U n * p.rightMain ℓ)) =
      p.restore^2 * (p.leftMain ℓ *
       (T^2*p.R*(Int.gcd p.c ℓ:ℝ)*((p.Q/p.c)^2/p.Vp)*p.Vp^2*p.c*p.N)) := by
    rw [hsq,Scales.rightMain]
    ring
  refine (Real.sqrt_le_sqrt (h.trans_eq heq)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hf,mul_comm]
  have hb := ExtS.kappa_restore (M:=p.Mlong) (κ:=(Int.gcd p.c ℓ:ℝ))
    p.Vppos (by positivity : 0 < (p.c:ℝ)) p.hr p.hq (Nat.cast_nonneg _) p.hn.le ht
  refine hb.trans ?_
  rw [Scales.axesCap,kweight,← a.c]
  change T*p.Mlong*p.N*(Nat.gcd p.c ℓ.natAbs:ℝ)/p.c =
    T*p.Mlong*p.N*((Nat.gcd p.c ℓ.natAbs:ℝ)/p.c)
  ring

end Grid

theorem remaining_cap :
    ∃ J : ℝ, 0 < J ∧ ∀ (p : Scales drift)
      {S : Finset Member} {V D : Member → ℕ} {G : ℕ} {dual : Bool} {C : ℝ} {φ : ℝ → ℝ},
    ∀ (b : Layer p S V D G dual C φ) (z : Member → ℂ) {α β : ℕ} (B : ℝ),
    ∀ (hα : α.Coprime G) (hβ : β.Coprime G), (∀ t ∈ S, ‖z t‖ = 1) →
    0 ≤ C → (∀ t, |φ t| ≤ 1) → ∀ {n : ℕ}, 5 ≤ drift*n → ∀ {U}, DivCap p.x U →
    b.remaining hα hβ z B ≤ 8*p.axesCap B C J U n * (C*p.N/p.R) *
        (1+Real.log ((2*⌈p.Q⌉₊:ℕ):ℝ))^(2^3) := by
  obtain ⟨J,hJ,hh⟩ := pair_bound
  refine ⟨J,hJ,?_⟩
  intro p S V D G dual C φ b z α β B hα hβ hz hC hφ n hn U hU
  let Z := C*p.N/p.R
  let A := p.axesCap B C J U n
  have hp := p.hn
  have hr := p.hr
  have hm := (b.real hα hβ).ppos
  have hz' : 0 ≤ Z := by unfold Z; positivity
  have ha : 0 ≤ A := by unfold A Scales.axesCap; positivity
  have hq (t : Member) (ht : t ∈ S) : t.1 ≤ 2*⌈p.Q⌉₊ := by
    exact_mod_cast (b.q t ht).2.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil p.Q) (by norm_num : (0:ℝ) ≤ 2))
  have hsum := panel_total b.held hq dual hz'
  have hcolor (ℓ : {ℓ // ℓ ∈ offsets Z}) (χ : Palette G)
      (o : {o // o ∈ panels S dual V}) (ij : Bool × Bool) :
      b.leftOver hα hβ z B o χ ℓ.val ij ≤ A*kweight o.val.1 ℓ.val := by
    let : NeZero o.val.1 := ⟨(b.panel o).1.ne'⟩
    let g := b.grid o χ ℓ.val (Layer.cmp_unit hα hβ ij.1) (cmp α β ij.2)
    refine g.pay z α B hα (Layer.cmp_unit hα hβ ij.2) hφ hC o.property hm hn (J:=J) hU ?_
    intro q hq
    exact hh _ g.dy (g.data q hq).row (g.data q hq).h₁ z hz
  rw [Layer.remaining,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ ℓ ∈ (offsets Z).attach, ∑ _χ : Palette G, ∑ o ∈ (panels S dual V).attach,
        ∑ _ij : Bool × Bool, A*kweight o.val.1 ℓ.val :=
      sum_le_sum fun ℓ _ => sum_le_sum fun χ _ =>
        sum_le_sum fun o _ => sum_le_sum fun ij _ => hcolor ℓ χ o ij
    _ = (2:ℝ)^G.primeFactors.card * (4*A) *
        ∑ ℓ ∈ offsets Z, ∑ o ∈ panels S dual V, kweight o.1 ℓ := by
      rw [← sum_attach (offsets Z) (fun ℓ => ∑ o ∈ panels S dual V, kweight o.1 ℓ),mul_sum]
      refine sum_congr rfl fun ℓ _ => ?_
      rw [sum_const,nsmul_eq_mul,card_univ,palette_count,
        ← sum_attach (panels S dual V) (fun o => kweight o.1 ℓ.val),mul_sum,mul_sum]
      refine sum_congr rfl fun o _ => ?_
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_bool]
      push_cast
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hsum (by positivity :
        0 ≤ (2:ℝ)^G.primeFactors.card * (4*A))).trans_eq ?_
      unfold Z A
      ring

#print axioms Grid.pay
#print axioms remaining_cap
end PrimeGap37.PreS
end
