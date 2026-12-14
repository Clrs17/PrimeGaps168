import Target168PreSDebit

/-! Bilinear §2. Use the existing integer_box on the actual retain
witness, including the first intersection with the tiny-prime wheel.
The same lower dyadic lengths give all physical scale identities. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Bilinear PeriodFront.SAudit

structure Fit (x R Q Y U : ℕ) (γ : ℝ) (dual : Bool) where
  hx : 32 ≤ x
  hr : 0 < R
  hq : 0 < Q
  hy : 0 < Y
  hu : 0 < U
  t : ℝ
  σ : ℝ
  v : ℝ
  b : ℝ
  original : Input t γ σ v b
  moved : Box t σ v b (logAt x (R*Q)) (γ-logAt x R) (Joint dual (logAt x Y)) (logAt x U)

variable {x R Q Y U W : ℕ} {γ : ℝ} {dual : Bool}

theorem fit_retain (hx : 32 ≤ x) (h₂ : logAt x 2 ≤ drift)
    (hR : 0<R) (hQ : 0<Q) (hY : 0<Y) (hU : 0<U)
    {m : Member} {V D : ℕ} (hr : retain x W γ dual m V D)
    (br : R ≤ m.2 ∧ m.2 < 2*R) (bq : Q ≤ m.1 ∧ m.1 < 2*Q)
    (bv : Y ≤ V ∧ V < 2*Y) (bd : U ≤ D ∧ D < 2*U) :
    Nonempty (Fit x R Q Y U γ dual) := by
  obtain ⟨r,q,v,hm,hv,_,hq,hr,hs,hV,_,_,hi⟩ := hr
  have hp : 0 < r*q := by rw [←hm]; exact Nat.mul_pos (hQ.trans_le bq.1) (hR.trans_le br.1)
  have hq' := Nat.pos_of_mul_pos_left hp
  let z := q.gcd W
  let j := v.gcd z
  have hz : 0 < z := Nat.gcd_pos_of_pos_left _ hq'
  have hj : 0 < j := Nat.gcd_pos_of_pos_right _ hz
  have hqz : z*m.1 = q := by rw [hq]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hjv : j*V = v := by rw [hV]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  rw [hr] at br
  have hb := integer_box (by omega : 1<x) h₂ (Nat.pos_of_mul_pos_right hp) (hQ.trans_le bq.1)
    (hY.trans_le bv.1) hj hz (Nat.gcd_dvd_right v z) hs hR hQ hY hU br bq bv bd γ dual
  rw [hqz,hjv,←hm] at hb
  exact ⟨⟨hx,hR,hQ,hY,hU,_,_,_,_,hi,hb⟩⟩

theorem restore_log {n : ℕ} (hx : 1 < x) (hn : 0 < n) : (x:ℝ)^logAt x n = (n:ℝ) := by
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  exact Real.rpow_logb (zero_lt_one.trans hx') hx'.ne' (Nat.cast_pos.mpr hn)

namespace Fit
variable (f : Fit x R Q Y U γ dual)
include f

theorem joint : (x:ℝ)^Joint dual (logAt x Y) = (if dual then (Y:ℝ) else 1) * Y := by
  have hx := f.hx
  have hs := restore_log (by omega : 1<x) f.hy
  cases dual
  · simp [Joint,hs]
  · simp only [Joint,ite_true,two_mul,Real.rpow_add (by positivity : 0 < (x:ℝ)),hs]

theorem r_power : (R:ℝ) = (x:ℝ)^(γ-(γ-logAt x R)) := by
  have hx := f.hx
  rw [sub_sub_cancel,restore_log (by omega : 1<x) f.hr]

theorem q_power : (Q:ℝ) = (x:ℝ)^(logAt x (R*Q)-γ+(γ-logAt x R)) := by
  have hx := f.hx
  rw [logAt_mul x f.hr f.hq,show logAt x R + logAt x Q-γ+(γ-logAt x R)=logAt x Q by ring,
    restore_log (by omega : 1<x) f.hq]

theorem physical :
    (x:ℝ)^(2*logAt x (R*Q)-1+(γ-logAt x R)) ≤ (if dual then (Y:ℝ) else 1) * Y ∧
    (R:ℝ)*Q^2*((if dual then (Y:ℝ) else 1) * Y) ≤ x := by
  have hx := f.hx
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hx0 := zero_lt_one.trans_le hx1
  have hh := shifted f.original f.moved
  have hV := hh.1
  have hL := hh.2.2.2.2.2.2.2
  rw [← f.joint]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hx1
    unfold drift at hV
    linarith
  · rw [f.r_power,f.q_power,←Real.rpow_mul_natCast hx0.le,←Real.rpow_add hx0,←Real.rpow_add hx0]
    refine (Real.rpow_le_rpow_of_exponent_le hx1 ?_).trans_eq (Real.rpow_one x)
    unfold Bilinear.period at hL
    push_cast
    linarith

variable (M J : ℝ) (ψ χ : 𝓢(ℝ,ℂ))

def scales : Scales drift := by
  have hx := f.hx
  have hr := f.hr
  have hq := f.hq
  have hy := f.hy
  exact {
    x := x, R := R, Q := Q, N := (x:ℝ)^γ, D := U
    H := (x:ℝ)^(2*logAt x (R*Q)-1+(γ-logAt x R))
    V := (if dual then (Y:ℝ) else 1) * Y
    H₀ := ⌊(x:ℝ)^drift*(x:ℝ)^(2*logAt x (R*Q)-1+(γ-logAt x R))/((1:ℕ):ℝ)⌋₊
    c := 1, a := 1, B := (J*(x:ℝ)^drift)^2, Vweight := 1
    Mlong := max M ((x:ℝ)/(x:ℝ)^γ), C₁ := 8, ψ := ψ, χ := χ
    hx := by exact_mod_cast hx
    hr := by positivity
    hq := by positivity
    hn := by positivity
    hd := by exact_mod_cast (show 1 ≤ U from f.hu)
    hh := by positivity
    hv := by split <;> positivity
    hc := by decide
    ha := le_rfl
    hac := by norm_num
    hB := sq_nonneg _
    hVw := zero_le_one
    hC := by norm_num
    hH₀ := Nat.floor_le (by positivity)
    hHV := f.physical.1
    hL := f.physical.2 }

def actual : Dyadic (f.scales M J ψ χ) := by
  have hx := f.hx
  exact ⟨γ,f.t,f.σ,f.v,f.b,logAt x (R*Q),γ-logAt x R,Joint dual (logAt x Y),logAt x U,
    f.original,f.moved,rfl,f.r_power,f.q_power,rfl,f.joint.symm,
    (restore_log (by omega : 1<x) f.hu).symm⟩

end Fit

structure DyadicIntegers (S : Finset Member) (V D : Member → ℕ) (R Q Y U : ℕ) : Prop where
  hr : 0 < R
  hq : 0 < Q
  hy : 0 < Y
  hu : 0 < U
  r : ∀ m ∈ S, R ≤ m.2 ∧ m.2 < 2*R
  q : ∀ m ∈ S, Q ≤ m.1 ∧ m.1 < 2*Q
  v : ∀ m ∈ S, Y ≤ V m ∧ V m < 2*Y
  d : ∀ m ∈ S, U ≤ D m ∧ D m < 2*U

theorem actual_layer {S : Finset Member} {V D : Member → ℕ} {G : ℕ}
    {M C l : ℝ} {φ : ℝ → ℝ} {χ : 𝓢(ℝ,ℂ)}
    (hx : 32 ≤ x) (h₂ : logAt x 2 ≤ drift) (hn : S.Nonempty)
    (held : Held V S G) (ht : ∀ m ∈ S, retain x W γ dual m (V m) (D m))
    (b : DyadicIntegers S V D R Q Y U)
    (hM : 0 < M) (hl : 0 < l) (hs : Function.support φ ⊆ Set.Icc l (C+1))
    (he : ∀ t, χ t=(φ t:ℂ)) (hf : HasCompactSupport χ) (J : ℝ) (ψ : 𝓢(ℝ,ℂ)) :
    ∃ f : Fit x R Q Y U γ dual, Nonempty (Layer (f.scales M J ψ χ) S V D G dual C φ) := by
  obtain ⟨m,hm⟩ := hn
  obtain ⟨f⟩ := fit_retain hx h₂ b.hr b.hq b.hy b.hu (ht m hm) (b.r m hm) (b.q m hm)
    (b.v m hm) (b.d m hm)
  have conv {n z : ℕ} (h : n ≤ z ∧ z < 2*n) : (n:ℝ) ≤ z ∧ (z:ℝ) ≤ 2*n :=
    ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.le⟩
  obtain ⟨pick,hp⟩ := common_inner ht (fun m hm => conv (b.d m hm))
  exact ⟨f,⟨⟨held,f.actual M J ψ χ,⟨M,hM,rfl⟩,Y,Nat.cast_pos.mpr b.hy,rfl,
    fun m hm => conv (b.q m hm),fun m hm => conv (b.r m hm),fun m hm => conv (b.v m hm),
    pick,⟨hp⟩,l,hl,hs,he,hf⟩⟩⟩

#print axioms Fit.scales
#print axioms Fit.actual
#print axioms actual_layer
#print axioms fit_retain
#print axioms restore_log
#print axioms Fit.joint
#print axioms Fit.r_power
#print axioms Fit.q_power
#print axioms Fit.physical
end PrimeGap37.PreS
end
