import Target168PreSLine

/-! Bilinear §§4–7. Final sum for the retained nonzero groups with
the original normalization. No factor M_* c/(R Q²) is inserted in
RealBand.cost; it is recovered from the pair of actual long samples. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront.Outer PeriodFront.Bilinear

variable {p : Scales drift} {S : Finset Member} {V : Member → ℕ} {G : ℕ}
    {dual : Bool} {o : Label} {a : Assigned p S V G dual o} {χ : Palette G}
    {C : ℝ} {ℓ : ℤ}

theorem actual_charge [NeZero o.1] (f : RealPacket ℓ a χ) (z : Member → ℂ)
    (α i j : ℕ) (B C : ℝ) (hp : 0 ≤ p.Mlong)
    (n : Nonzero ℓ a) (he : f.value z α i j = (p.restore:ℂ)^2*n.value) :
    Real.sqrt (lineCost S χ dual V o B p.N C ℓ * ‖f.value z α i j‖) = n.charge χ B C := by
  have hr := p.hr
  have hq := p.hq
  have hc := p.hc
  have hpos : 0 ≤ p.restore := by unfold Scales.restore; positivity
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos,
    mul_left_comm _ (p.restore^2),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hpos,
    Nonzero.charge,mul_comm]

structure RealBand (p : Scales drift) (S : Finset Member) (V : Member → ℕ)
    (G : ℕ) (dual : Bool) (C : ℝ) where
  held : Held V S G
  ppos : 0 ≤ p.Mlong
  qhi : ∀ t ∈ S, (t.1:ℝ) ≤ 2*p.Q
  box : ∀ _ : {o // o ∈ panels S dual V}, Scales drift
  fixed : ∀ o, Common p (box o)
  actual : ∀ o, Dyadic (box o)
  assigned : ∀ o, Assigned (box o) S V G dual o.val
  piece : ∀ (ℓ : {ℓ // ℓ ∈ offsets (C*p.N/p.R)}) (χ : Palette G)
    (o : {o // o ∈ panels S dual V}) (_ : Bool × Bool), RealPacket ℓ.val (assigned o) χ

theorem RealBand.nz (b : RealBand p S V G dual C) (o : {o // o ∈ panels S dual V}) :
    NeZero o.val.1 := ⟨(b.assigned o).c ▸ (b.box o).hc.ne'⟩

def RealBand.cost (b : RealBand p S V G dual C) (z : Member → ℂ) (α β : ℕ) (B : ℝ) :=
  (∑ ℓ ∈ (offsets (C*p.N/p.R)).attach, ∑ χ : Palette G,
    ∑ o ∈ (panels S dual V).attach, ∑ ij : Bool × Bool,
      letI := b.nz o
      Real.sqrt (lineCost S χ dual V o.val B p.N C ℓ.val *
        ‖(b.piece ℓ χ o ij).value z α (if ij.1 then α else β) (if ij.2 then α else β)‖)) /
    (2:ℝ)^G.primeFactors.card

set_option maxHeartbeats 1100000 in
theorem real_band (hDK : ExtR5.DeligneKatzRankFour 19) :
    ∃ C₀ K J : ℝ, 0 < C₀ ∧ 0 < K ∧ 0 < J ∧ ∀ (p : Scales drift)
      {S : Finset Member} {V : Member → ℕ} {G : ℕ} {dual : Bool} {C : ℝ},
      0 ≤ C → 8 ≤ p.C₁ → 64*p.C₁ < p.x^(0.000002-13*drift) →
      (J*p.x^drift)^2 ≤ p.B → 1 ≤ p.Vweight →
      ∀ (b : RealBand p S V G dual C) (z : Member → ℂ) (α β : ℕ) (B : ℝ),
      (∀ t ∈ S, ‖z t‖ = 1) → α.Coprime G → β.Coprime G →
      b.cost z α β B ≤ 8*p.scaleCap K C₀ B C * (C*p.N/p.R) *
        (1+Real.log ((2*⌈p.Q⌉₊:ℕ):ℝ))^(2^3) := by
  obtain ⟨C₀,K,hc,hK,h⟩ := band_charge hDK
  obtain ⟨J,hJ,hh⟩ := real_packet
  refine ⟨C₀,K,J,hc,hK,hJ,?_⟩
  intro p S V G dual C hC hsize hsep hB hV b z α β B hz hα hβ
  have hu (s : Bool) : (if s then α else β).Coprime G := by split <;> assumption
  have hp (ℓ : {ℓ // ℓ ∈ offsets (C*p.N/p.R)}) (χ : Palette G)
      (o : {o // o ∈ panels S dual V}) (ij : Bool × Bool) :
      letI := b.nz o
      ∃ n : Nonzero ℓ.val (b.assigned o),
        Real.sqrt (lineCost S χ dual V o.val B p.N C ℓ.val *
          ‖(b.piece ℓ χ o ij).value z α (if ij.1 then α else β) (if ij.2 then α else β)‖) =
            n.charge χ B C := by
    let : NeZero o.val.1 := b.nz o
    have ht := b.fixed o
    obtain ⟨n,he⟩ := hh _ (b.actual o) (by rw [ht.hC]; exact hsize)
      (by rw [ht.hC,ht.hx]; exact hsep) (by rw [ht.hx,ht.hB]; exact hB)
      (by rw [ht.hW]; exact hV) (b.piece ℓ χ o ij) z hz hα (hu ij.1) (hu ij.2)
    refine ⟨n,?_⟩
    have ha := actual_charge (b.piece ℓ χ o ij) z α (if ij.1 then α else β)
      (if ij.2 then α else β) B C (by rw [ht.hM]; exact b.ppos) n he
    rw [ht.hN] at ha
    exact ha
  choose n hn using hp
  let t : Band p S V G dual C :=
    ⟨b.held,b.ppos,b.qhi,b.box,b.fixed,b.actual,b.assigned,n⟩
  refine le_trans (le_of_eq ?_) (h p hC t B)
  unfold RealBand.cost Band.charge
  apply congrArg (fun u : ℝ => u / (2:ℝ)^G.primeFactors.card)
  exact sum_congr rfl fun ℓ _ => sum_congr rfl fun χ _ =>
    sum_congr rfl fun o _ => sum_congr rfl fun ij _ => hn ℓ χ o ij

#print axioms actual_charge
#print axioms RealBand.nz
#print axioms real_band
end PrimeGap37.PreS
end
