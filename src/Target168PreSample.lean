import Target168PreGram
/-! Actual sample count and first moment, rows §§3 and 5. All constants
allow u,v ≤ 2U, s ≤ 2V, and both signs of c₀. No +1 at |c₀| < 1. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreHit
open PreRows ExtVRows
variable {g e N : ℕ} {ι : Type*}
set_option maxHeartbeats 1600000

def es (e g : ℕ) := e / Nat.gcd e g

theorem es_dvd (a : Sample g e) (hg : 0 < g) : es e g ∣ a.s.val := by
  have sq := Squarefree.squarefree_of_dvd a.edvd a.sq
  exact (Nat.coprime_div_gcd_of_squarefree sq hg.ne').dvd_of_dvd_mul_right
    ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans a.edvd)

theorem es_pos (he : 0 < e) (g : ℕ) : 0 < es e g :=
  Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ he)

structure Window (V U C0 : ℝ) (a : Sample g e) : Prop where
  s : (a.s.val : ℝ) ≤ 2*V
  u : (a.u.val : ℝ) ≤ 2*U
  v : (a.v.val : ℝ) ≤ 2*U
  c : (a.c₀.natAbs : ℝ) ≤ 2*C0

def seg (u : ℝ) := Icc 1 ⌊2*u⌋₊

theorem seg_card {u : ℝ} (hu : 0 ≤ u) : ((seg u).card:ℝ) ≤ 2*u := by
  rw [seg,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

def enc (a : Sample g e) := (a.s.val/es e g,a.u.val,a.c₀.natAbs,decide (0<a.c₀))

theorem enc_mem {V U C0 : ℝ} {a : Sample g e} (hg : 0 < g) (he : 0 < e)
    (h : Window V U C0 a) :
    enc a ∈ seg (V/es e g) ×ˢ seg U ×ˢ seg C0 ×ˢ (univ : Finset Bool) := by
  have hd := es_dvd a hg
  have hp := es_pos he g
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd a.s.property hd) hp,
    Nat.le_floor ?_⟩,mem_product.mpr ⟨mem_Icc.mpr ⟨a.u.property,Nat.le_floor h.u⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr a.nonzero,Nat.le_floor h.c⟩,mem_univ _⟩⟩⟩
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast hp)]
  exact le_trans (by exact_mod_cast Nat.div_mul_cancel hd |>.le :
    ((a.s.val / es e g : ℕ):ℝ) * es e g ≤ (a.s.val:ℝ)) h.s

theorem enc_eq {a b : Sample g e} (hg : 0 < g) (h : enc a = enc b) :
    a.s = b.s ∧ a.u = b.u ∧ a.c₀ = b.c₀ := by
  simp only [enc,Prod.mk.injEq,decide_eq_decide] at h
  have hx := congrArg (fun n => n * es e g) h.1
  simp only [Nat.div_mul_cancel (es_dvd a hg),Nat.div_mul_cancel (es_dvd b hg)] at hx
  exact ⟨Subtype.ext hx,Subtype.ext h.2.1,by omega⟩

theorem enc_card {V U C0 : ℝ} (I : Finset ι) (σ : ι → Sample g e)
    (hg : 0 < g) (he : 0 < e) (hv : 0 < V) (hu : 0 < U) (hc : 0 < C0)
    (hw : ∀ i ∈ I, Window V U C0 (σ i)) :
    ((I.image (fun i => enc (σ i))).card:ℝ) ≤ 16*(V/es e g)*U*C0 := by
  let J := seg (V/es e g) ×ˢ seg U ×ˢ seg C0 ×ˢ (univ : Finset Bool)
  have hin : I.image (fun i => enc (σ i)) ⊆ J := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact enc_mem hg he (hw i hi)
  refine (Nat.cast_le.mpr (card_le_card hin)).trans ?_
  simp only [J,card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul (seg_card (by positivity)) (mul_le_mul (seg_card hu.le)
    (mul_le_mul_of_nonneg_right (seg_card hc.le) (by norm_num)) (by positivity)
    (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem sample_count {V U C0 : ℝ} (I : Finset ι) (σ : ι → Sample g e)
    (hσ : Set.InjOn σ I) (hg : 0 < g) (he : 0 < e)
    (hv : 0 < V) (hu : 0 < U) (hc : 0 < C0)
    (hw : ∀ i ∈ I, Window V U C0 (σ i)) :
    (I.card:ℝ) ≤ 32*V*U^2*C0 / es e g := by
  have h : I.card ≤ ((I.image (fun i => enc (σ i))) ×ˢ seg U).card := by
    apply card_le_card_of_injOn (fun i => (enc (σ i), (σ i).v.val))
    · exact fun i hi => mem_product.mpr ⟨mem_image_of_mem _ hi,mem_Icc.mpr
        ⟨(σ i).v.property,Nat.le_floor (hw i hi).v⟩⟩
    · intro i hi j hj hij
      obtain ⟨hs,hu',hc'⟩ := enc_eq hg (congrArg Prod.fst hij : enc (σ i) = enc (σ j))
      exact hσ hi hj (sample_ext hs hu' (Subtype.ext (congrArg Prod.snd hij)) hc')
  rw [card_product] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul (enc_card I σ hg he hv hu hc hw) (seg_card hu.le) (by positivity)
    (by positivity)).trans_eq ?_
  ring

theorem mean_total {V U C0 H M B : ℝ} (I : Finset ι) (σ : ι → Sample g e)
    (X : ι → Fin N → ℂ) (hσ : Set.InjOn σ I) (hg : 0 < g) (he : 0 < e)
    (hv : 0 < V) (hu : 0 < U) (hc : 0 < C0) (hh : 0 < H)
    (hB : 0 ≤ B) (hm : 0 ≤ M)
    (hw : ∀ i ∈ I, Window V U C0 (σ i)) (hx : ∀ i ∈ I, rowNormSq (X i) ≤ B*M) :
    mean I σ X C0 H V U ≤ 32*B*M/es e g := by
  unfold mean
  simp_rw [mean_eq _ _ hc hh hv hu]
  rw [← sum_div,regroup,div_le_iff₀ (by positivity)]
  refine (sum_le_sum hx).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (sample_count I σ hσ hg he hv hu hc hw)
    (by positivity : 0 ≤ B*M)).trans_eq ?_
  ring

#print axioms es_dvd
#print axioms enc_card
#print axioms sample_count
#print axioms mean_total
end PrimeGap37.PreHit
end
