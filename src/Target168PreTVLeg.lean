import Target168PreTVFactors

/-! The first leg of the exact square in target168_periodfront_rows.md:7--34.
The other outer integer r₂ is the partner in that square. The estimates below
do not require conditions on that partner beyond positivity. The selected
divisor is taken from S.B, chosen on the original modulus before this peeling,
as in target168_rough_continuous.md:49--55. -/
open Finset
noncomputable section
namespace PrimeGap37.PreTV
open ExtT MissingMacro

theorem roots_of_dvd (M : Physical) {n : ℕ} (hn : n ∣ M.Q) :
    let R := n.primeFactors.image M.index
    R ⊆ M.root ∧ M.divisor R = n ∧ mass R = M.index n := by
  let R := n.primeFactors.image M.index
  have hs := Nat.primeFactors_mono hn M.squarefree.ne_zero
  have sub : R ⊆ M.root := image_mono M.index hs
  have he : M.support R = n.primeFactors := by
    ext p
    rw [Physical.support, mem_filter]
    change (p ∈ M.Q.primeFactors ∧ M.index p ∈ n.primeFactors.image M.index) ↔ _
    rw [mem_image]
    constructor
    · rintro ⟨hp, r, hr, he⟩
      exact (M.index_injOn (hs hr) hp he) ▸ hr
    · exact fun hp => ⟨hs hp, p, hp, rfl⟩
  have hd : M.divisor R = n := by
    rw [Physical.divisor, he, Nat.prod_primeFactors_of_squarefree
      (Squarefree.squarefree_of_dvd hn M.squarefree)]
  refine ⟨sub, hd, ?_⟩
  change mass R = _
  rw [M.mass_of_subset sub, hd]
  rfl

namespace Leg
variable {M : Physical} {H u s l m d : ℝ}
  (S : SixthSelection M H u s l m d) (h : Fourier) (r₂ : ℕ+) (c : ℤ)

def V : ℕ := M.divisor (S.peeledV (h.removed M))
def R : ℕ := M.divisor (M.root \ (h.removed M ∪ S.peeledV (h.removed M)))
def g : ℕ := (R S h).gcd r₂.val
def w : ℕ := V S h * g S h r₂
def U : ℕ := R S h / g S h r₂
def f : ℕ := (U S h r₂).gcd c.natAbs
def e : ℕ := c.natAbs.gcd (w S h r₂)
def es : ℕ := e S h r₂ c / (e S h r₂ c).gcd (g S h r₂)
def bgf : ℕ := h.b M * g S h r₂ * f S h r₂ c
def removed₂ : Root := (bgf S h r₂ c).primeFactors.image M.index
def selected : ℕ := M.divisor (S.peeledB (removed₂ S h r₂ c))

theorem V_pos : 0 < V S h := M.divisor_pos _
theorem R_pos : 0 < R S h := M.divisor_pos _
theorem g_pos : 0 < g S h r₂ := Nat.gcd_pos_of_pos_left _ (R_pos S h)
theorem g_dvd : g S h r₂ ∣ R S h := Nat.gcd_dvd_left _ _
theorem U_pos : 0 < U S h r₂ :=
  Nat.div_pos (Nat.le_of_dvd (R_pos S h) (g_dvd S h r₂)) (g_pos S h r₂)
theorem f_pos : 0 < f S h r₂ c := Nat.gcd_pos_of_pos_left _ (U_pos S h r₂)
theorem w_pos : 0 < w S h r₂ := Nat.mul_pos (V_pos S h) (g_pos S h r₂)
theorem e_pos : 0 < e S h r₂ c := Nat.gcd_pos_of_pos_right _ (w_pos S h r₂)
theorem es_pos : 0 < es S h r₂ c :=
  Nat.div_pos (Nat.le_of_dvd (e_pos S h r₂ c) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (e_pos S h r₂ c))

theorem first_product : h.b M * V S h * R S h = M.Q := by
  have he := M.divisor_two_compl (h.removed_sub M) (S.peeledV_sub (h.removed M))
    (show Disjoint (h.removed M) (S.peeledV (h.removed M)) from disjoint_sdiff)
  rw [h.removed_divisor] at he
  exact he

theorem reduced_modulus : V S h * R S h = M.Q / h.b M :=
  Nat.eq_div_of_mul_eq_right (h.b_pos M).ne' (by rw [← mul_assoc, first_product])

theorem reduced_coprime : Nat.Coprime (V S h) (R S h) := by
  apply Nat.coprime_of_squarefree_mul
  rw [reduced_modulus]
  exact Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (h.b_dvd M)) M.squarefree

theorem outer_product : g S h r₂ * U S h r₂ = R S h :=
  Nat.mul_div_cancel' (g_dvd S h r₂)

theorem product : h.b M * w S h r₂ * U S h r₂ = M.Q := by
  unfold w
  rw [← mul_assoc, mul_assoc, outer_product, first_product]

theorem shared_coprime : Nat.Coprime (w S h r₂) (U S h r₂) := by
  apply Nat.coprime_of_squarefree_mul
  apply Squarefree.squarefree_of_dvd _ M.squarefree
  exact ⟨h.b M, by rw [← product S h r₂]; ring⟩

theorem es_dvd_V : es S h r₂ c ∣ V S h := by
  have he : e S h r₂ c ∣ w S h r₂ := Nat.gcd_dvd_right _ _
  have hw : w S h r₂ ∣ M.Q := by
    exact ⟨h.b M * U S h r₂, by rw [← product S h r₂]; ring⟩
  have sq := Squarefree.squarefree_of_dvd (he.trans hw) M.squarefree
  exact (Nat.coprime_div_gcd_of_squarefree sq (g_pos S h r₂).ne').dvd_of_dvd_mul_right
    ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans he)

theorem peeled_product :
    bgf S h r₂ c * V S h * (U S h r₂ / f S h r₂ c) = M.Q := by
  have hd : f S h r₂ c ∣ U S h r₂ := Nat.gcd_dvd_left _ _
  calc
    _ = h.b M * w S h r₂ * (f S h r₂ c * (U S h r₂ / f S h r₂ c)) := by
      unfold bgf w
      ring
    _ = M.Q := by rw [Nat.mul_div_cancel' hd, product]

theorem bgf_dvd : bgf S h r₂ c ∣ M.Q :=
  ⟨V S h * (U S h r₂ / f S h r₂ c), by rw [← mul_assoc, peeled_product]⟩

theorem removed₂_sub : removed₂ S h r₂ c ⊆ M.root :=
  (roots_of_dvd M (bgf_dvd S h r₂ c)).1

theorem removed₂_divisor : M.divisor (removed₂ S h r₂ c) = bgf S h r₂ c :=
  (roots_of_dvd M (bgf_dvd S h r₂ c)).2.1

theorem removed₂_mass : mass (removed₂ S h r₂ c) =
    M.index (h.b M) + M.index (g S h r₂) + M.index (f S h r₂ c) := by
  rw [show mass (removed₂ S h r₂ c) = M.index (bgf S h r₂ c) from
    (roots_of_dvd M (bgf_dvd S h r₂ c)).2.2, bgf,
    index_mul M (Nat.mul_pos (h.b_pos M) (g_pos S h r₂)) (f_pos S h r₂ c),
    index_mul M (h.b_pos M) (g_pos S h r₂)]

theorem selected_dvd : selected S h r₂ c ∣ U S h r₂ / f S h r₂ c := by
  have hcop : Nat.Coprime (selected S h r₂ c) (bgf S h r₂ c) := by
    rw [← removed₂_divisor]
    exact M.coprime_divisor (Disjoint.symm disjoint_sdiff)
  have hv : Nat.Coprime (selected S h r₂ c) (V S h) :=
    (S.peeled_coprime (h.removed M) (removed₂ S h r₂ c)).symm
  apply (hcop.mul_right hv).dvd_of_dvd_mul_left
  rw [peeled_product]
  exact M.divisor_dvd _

theorem selected_size :
    6*m/7 - sixthE H u s l m -
      (M.index (h.b M) + M.index (g S h r₂) + M.index (f S h r₂ c)) ≤
      M.index (selected S h r₂ c) ∧ M.index (selected S h r₂ c) ≤ 6*m/7 := by
  have he := (S.peeled_losses (h.removed M) (removed₂ S h r₂ c)
    (fun p hp => M.root_nonneg p (h.removed_sub M hp))
    (fun p hp => M.root_nonneg p (removed₂_sub S h r₂ c hp))).2.2
  rw [removed₂_mass, (S.peeled_readings (h.removed M) (removed₂ S h r₂ c)).2.1] at he
  exact he

end Leg
end PrimeGap37.PreTV
end
