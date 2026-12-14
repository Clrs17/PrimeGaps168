import Target168PreSActual

/-! Bilinear §§4,6–7: leftEnergy's actual lineCost, the simultaneous
sum of all nonzero groups on the right, and their Cauchy price.
Indices in range κ are line numbers, not independently chosen residues. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Outer PeriodFront.Bilinear

variable (p : Scales drift)
def Scales.leftMain (ℓ : ℤ) :=
  p.R*(Int.gcd p.c ℓ:ℝ)*((p.Q/p.c)^2/p.Vp)*p.N/p.c
def Scales.rightMain (ℓ : ℤ) :=
  p.R*(Int.gcd p.c ℓ:ℝ)*((p.Q/p.c)^2/p.Vp)*p.Vp^2*p.c*p.N
def Scales.restore := p.Mlong*p.c/(p.R*p.Q^2)
def Scales.ratio (K C₀ : ℝ) :=
  p.constant K C₀ * p.x^(-0.000001 + 36*drift)

theorem Scales.ratio_nn (K C₀ : ℝ) : 0 ≤ p.ratio K C₀ := by
  have ha := p.capC_nn C₀
  have hb := p.hB
  have hV := p.hVw
  have hC := p.hC
  have hx := p.xone
  unfold Scales.ratio Scales.constant
  positivity

variable {p} {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool}
    {o : Label} (a : Assigned p S V G dual o) (d : Dyadic p)

include a d
theorem Assigned.c_le (ho : o ∈ panels S dual V) : (p.c:ℝ) ≤ 2*p.N := by
  obtain ⟨t,ht,he⟩ := mem_image.mp ho
  have hc : p.c = cross t := a.c.trans (congrArg Prod.fst he.symm)
  have hq := (a.q _ (mem_entries.mp ht).1).2
  have hq' : p.Q ≤ p.N := by
    rw [d.hQ,d.hN]
    have h := (shifted d.hinput d.hbox).2.2.2.2.1
    exact Real.rpow_le_rpow_of_exponent_le p.xone (by linarith)
  rw [hc]
  have hh : cross t ≤ t.1.1 :=
    Nat.le_of_dvd (a.held.positive ht).1 (Nat.gcd_dvd_left _ _)
  exact (Nat.cast_le.mpr hh).trans (hq.trans (by linarith))

theorem Assigned.left_bound (ho : o ∈ panels S dual V) (χ : Palette G)
    (ℓ : ℤ) (B C : ℝ) (hC : 0 ≤ C) :
    lineCost S χ dual V o B p.N C ℓ ≤ (8*(C+3)*B^4) * p.leftMain ℓ := by
  have hc := a.c_le d ho
  have hc' := p.hc
  have hn := p.hn
  have hr := p.hr
  have hv := p.Vppos
  have ht : ((top C p.N / p.c + 1:ℕ):ℝ) ≤ (C+3)*p.N/p.c := by
    rw [le_div_iff₀ (by positivity),Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have hh : ((top C p.N / p.c:ℕ):ℝ)*p.c ≤ (top C p.N:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (top C p.N) p.c
    have hm : (top C p.N:ℝ) ≤ (C+1)*p.N := Nat.floor_le (by positivity)
    linarith
  rw [lineCost,← a.c,Nat.cast_mul]
  calc
    _ ≤ (2*p.R*(4*(p.Q/p.c)^2/p.Vp)) *
          ((Int.gcd p.c ℓ:ℝ)*((C+3)*p.N/p.c)) * B^4 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (a.rows_card χ)
        (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by unfold Scales.leftMain; ring

omit a d

def Assigned.packet (ℓ : ℤ) :=
  a.rect ×ˢ range (Int.gcd p.c ℓ)

structure Nonzero (ℓ : ℤ) (a : Assigned p S V G dual o) where
  line : ∀ t : {z // z ∈ a.packet ℓ}, Line p t.val.1.1 t.val.1.2

variable {a} {ℓ : ℤ}
def Nonzero.value (n : Nonzero ℓ a) :=
  ∑ z ∈ (a.packet ℓ).attach, (n.line z).value

theorem packet_bound (hDK : ExtR5.DeligneKatzRankFour 19) :
    ∃ C₀ K : ℝ, 0 < C₀ ∧ 0 < K ∧ ∀ (p : Scales drift), Dyadic p →
      ∀ {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool} {o : Label}
        {a : Assigned p S V G dual o} {ℓ : ℤ} (n : Nonzero ℓ a),
        ‖n.value‖ ≤ 4*p.ratio K C₀*p.rightMain ℓ := by
  obtain ⟨C₀,K,hc,hK,h⟩ := line_twelve hDK
  refine ⟨C₀,K,hc,hK,?_⟩
  intro p d S V G dual o a ℓ n
  have hn := p.normScale_pos
  have hr := p.ratio_nn K C₀
  have hg : ((a.packet ℓ).attach.card:ℝ) ≤
      4*(p.Q/p.c)^2/p.Vp * (Int.gcd p.c ℓ:ℝ) := by
    rw [card_attach,Assigned.packet,card_product,card_range,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right a.rect_card (Nat.cast_nonneg _)
  calc
    ‖n.value‖ ≤ ∑ _ ∈ (a.packet ℓ).attach, p.ratio K C₀ * p.normScale := by
      exact norm_sum_le_of_le _ (fun z _ => (div_le_iff₀ hn).mp (h p d _ _ (n.line z)))
    _ ≤ (4*(p.Q/p.c)^2/p.Vp * (Int.gcd p.c ℓ:ℝ)) * (p.ratio K C₀ * p.normScale) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by unfold Scales.normScale Scales.rightMain; ring

#print axioms Scales.ratio_nn
#print axioms Assigned.c_le
#print axioms Assigned.left_bound
#print axioms packet_bound
end PrimeGap37.PreS
end
