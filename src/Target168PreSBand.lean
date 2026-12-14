import Target168PreSBack

/-! Bilinear §7, original four-index comparison, the actual palette,
both marks, and signed offsets of Outer.bandCost. A common box fixes
the two caps on the coefficients before the label o is selected.
The theorem covers precisely the nonzero separated terms. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Outer PeriodFront.Bilinear

structure Common (p q : Scales drift) : Prop where
  hx : q.x = p.x
  hM : q.Mlong = p.Mlong
  hN : q.N = p.N
  hQ : q.Q = p.Q
  hR : q.R = p.R
  hD : q.D = p.D
  hV : q.V = p.V
  hH : q.H = p.H
  hB : q.B = p.B
  hW : q.Vweight = p.Vweight
  hC : q.C₁ = p.C₁
  hψ : q.ψ = p.ψ
  hχ : q.χ = p.χ

theorem Common.fixed {p q : Scales drift} (h : Common p q) (K C₀ B C : ℝ) :
    q.scaleCap K C₀ B C = p.scaleCap K C₀ B C := by
  unfold Scales.scaleCap Scales.ratio Scales.constant Scales.capC
  rw [h.hx,h.hM,h.hN,h.hB,h.hW,h.hC,h.hψ,h.hχ]

variable (p : Scales drift) (S : Finset Member) (V : Member → ℕ) (G : ℕ) (dual : Bool)
structure Band (C : ℝ) where
  held : Held V S G
  ppos : 0 ≤ p.Mlong
  qhi : ∀ t ∈ S, (t.1:ℝ) ≤ 2*p.Q
  box : ∀ _ : {o // o ∈ panels S dual V}, Scales drift
  fixed : ∀ o, Common p (box o)
  actual : ∀ o, Dyadic (box o)
  assigned : ∀ o, Assigned (box o) S V G dual o.val
  piece : ∀ (ℓ : {ℓ // ℓ ∈ offsets (C*p.N/p.R)}) (_ : Palette G)
    (o : {o // o ∈ panels S dual V}) (_ : Bool × Bool), Nonzero ℓ.val (assigned o)

variable {p S V G dual} {C : ℝ}
def Band.charge (b : Band p S V G dual C) (B : ℝ) :=
  (∑ ℓ ∈ (offsets (C*p.N/p.R)).attach, ∑ χ : Palette G,
    ∑ o ∈ (panels S dual V).attach, ∑ ij : Bool × Bool,
      (b.piece ℓ χ o ij).charge χ B C) / (2:ℝ)^G.primeFactors.card

theorem Band.int_upper (b : Band p S V G dual C) : ∀ t ∈ S, t.1 ≤ 2*⌈p.Q⌉₊ := by
  intro t ht
  have h := b.qhi t ht
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil p.Q) (by norm_num : (0:ℝ) ≤ 2))

theorem band_charge (hDK : ExtR5.DeligneKatzRankFour 19) :
    ∃ C₀ K : ℝ, 0 < C₀ ∧ 0 < K ∧ ∀ (p : Scales drift)
      {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool} {C : ℝ},
      0 ≤ C → ∀ (b : Band p S V G dual C) (B : ℝ), b.charge B ≤
        8*p.scaleCap K C₀ B C * (C*p.N/p.R) *
          (1+Real.log ((2*⌈p.Q⌉₊:ℕ):ℝ))^(2^3) := by
  obtain ⟨C₀,K,hc,hK,h⟩ := packet_charge hDK
  refine ⟨C₀,K,hc,hK,?_⟩
  intro p S V G dual C hC b B
  let Z := C*p.N/p.R
  let A := p.scaleCap K C₀ B C
  have hn := p.hn
  have hr := p.hr
  have hm := b.ppos
  have hz : 0 ≤ Z := by unfold Z; positivity
  have ha : 0 ≤ A := by unfold A Scales.scaleCap; positivity
  have hsum := panel_total b.held b.int_upper dual hz
  have hcolor (ℓ : {ℓ // ℓ ∈ offsets Z}) (χ : Palette G)
      (o : {o // o ∈ panels S dual V}) (ij : Bool × Bool) :
      (b.piece ℓ χ o ij).charge χ B C ≤ A*kweight o.val.1 ℓ.val := by
    have hM : 0 ≤ (b.box o).Mlong := by rw [(b.fixed o).hM]; exact hm
    exact (h _ (b.actual o) hM (b.piece ℓ χ o ij) χ B C hC o.property).trans_eq
      (by rw [(b.fixed o).fixed])
  rw [Band.charge,div_le_iff₀ (by positivity)]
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

#print axioms Common.fixed
#print axioms Band.int_upper
#print axioms band_charge
end PrimeGap37.PreS
end
