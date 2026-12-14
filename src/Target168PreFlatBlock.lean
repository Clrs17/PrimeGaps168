import Target168PreFlatSlice
import Target168PreRowsShell
/-! One pair of prefixes. Sum over all represented nonzero determinants.
Keep exactly the regular branch's physical Shell. -/
open Finset
open scoped Classical
noncomputable section
namespace PrimeGap37.PreFlat
open PreRows PreHit PreRegular ExtW6
variable {g e N p : ℕ}
set_option maxHeartbeats 1600000

variable {ι : Type*} {I : Finset ι} {σ : ι → Sample g e} {J : Roots}
  {ρ : ∀ i, UnitAt (modulus (σ i))} {V U C0 W K B M T : ℝ} {D : ℕ}

theorem block_sum (d : Shell I σ ρ J V U C0 W D) (m : Fin N → ℕ)
    (hmi : Function.Injective m) (hi : ∀ n ∈ univ.image m, 0 < n ∧ (n:ℝ) ≤ 2*M)
    (hg : 0 < g) (he : 0 < e) (hu : 0 < U) (hc : 0 < C0) (hw : 0 < W)
    (hm : 0 < M) (hk : 0 ≤ K) (hb : 0 ≤ B) (hW : WeilTwo) (hF : FKM B)
    (l : Idx ι) (hl : l ∈ taken I σ)
    (ht : ((gamma (σ l.1) (σ l.2)).divisors.card:ℝ) ≤ T)
    (hK : price B (σ l.1) (σ l.2) ≤ K)
    (S : Finset (Idx ι)) (hs : S ⊆ taken I σ)
    (hp : ∀ k ∈ S, enc (σ k.1) = enc (σ l.1) ∧ enc (σ k.2) = enc (σ l.2)) :
    (∑ k ∈ S, val σ m ρ k) ≤
      640*K*T^2*(U/W)*U*(M+M^2*Real.sqrt (C0/U)) := by
  let a := σ l.1
  let b := σ l.2
  let tag := fun k : Idx ι => z (σ k.1) (σ k.2)
  obtain ⟨ha,hb',_,_,hcol⟩ := inside hl
  have hza : ∀ t ∈ S.image tag, t ≠ 0 ∧ (t.natAbs:ℝ) ≤ 4*(U/gamma a b)*(U/W) := by
    intro t h
    obtain ⟨k,hk',rfl⟩ := mem_image.mp h
    obtain ⟨hk1,hk2,hs',hn,_⟩ := inside (hs hk')
    have hγ : gamma a b = gamma (σ k.1) (σ k.2) := by
      rw [PreHit.gamma,PreHit.gamma,(enc_eq hg (hp k hk').1).2.1,(enc_eq hg (hp k hk').2).2.1]
    rw [hγ]
    exact ⟨z_ne _ _ hg he hs' hn,z_cap _ _ hg he hs' hu hw (d.win _ hk1) (d.win _ hk2)
      (d.wc _ hk1)⟩
  refine le_trans ?_ (cost_z a b _ _ hu hc (div_pos hu hw) hm hk (d.lu _ ha) (d.win _ hb')
    hcol ht hza hi)
  rw [← sum_fiberwise_of_maps_to (show ∀ k ∈ S, tag k ∈ S.image tag from
    fun k h => mem_image_of_mem _ h)]
  refine sum_le_sum fun t ht' => ?_
  let R := S.filter fun k => tag k = t
  have hsub : R ⊆ S := filter_subset _ _
  have hn : (R.image (obs σ)).Nonempty := by
    obtain ⟨k,hk',ht'⟩ := mem_image.mp ht'
    exact (show R.Nonempty from ⟨k,mem_filter.mpr ⟨hk',ht'⟩⟩).image _
  have hh (p : ℕ × ℕ) (h : p ∈ R.image (obs σ)) :
      p.1 ≤ 4*a.u.val ∧ (A b a:ℤ)*p.1 - (A a b:ℤ)*p.2 = ((a.s.val*g:ℕ):ℤ)*t := by
    obtain ⟨k,hh,rfl⟩ := mem_image.mp h
    obtain ⟨hk',ht''⟩ := mem_filter.mp hh
    obtain ⟨h1,_,hs',_⟩ := inside (hs hk')
    refine ⟨?_,(in_line a b _ _ hg he (hp k hk').1 (hp k hk').2 hs').trans (congrArg (((a.s.val*g:ℕ):ℤ)*·) ht'')⟩
    change (σ k.1).v.val ≤ 4*a.u.val
    have hu' : U ≤ 2*(a.u.val:ℝ) := d.lu _ ha
    exact_mod_cast (show ((σ k.1).v.val:ℝ) ≤ 4*a.u.val by linarith [(d.win _ h1).v])
  have hx := one_z hb hW hF a b J (ρ l.1) (ρ l.2) (d.sq _ ha) (d.sq _ hb')
    (d.row _ ha) (d.row _ hb') m hmi _ t hn hh
  rw [sum_image (obs_inj hg σ d.inj R (hsub.trans hs) a b (fun k h => hp k (hsub h)))] at hx
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (hx.trans ?_)
  · intro k h
    obtain ⟨h1,h2,_⟩ := inside (hs (hsub h))
    rw [val,leg_key _ _ a J _ (d.row _ h1) hg (hp k (hsub h)).1,
      leg_key _ _ b J _ (d.row _ h2) hg (hp k (hsub h)).2]
    rfl
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_right hK
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    unfold PreHit.cell rt
    split <;> positivity
#print axioms block_sum

end PrimeGap37.PreFlat
end
