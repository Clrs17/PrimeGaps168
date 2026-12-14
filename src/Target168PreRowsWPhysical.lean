import Target168PreRowsWRank
/-! The physical primitive matrix of 80:1529 and the literal completed
matrix at the group key. The common interval labels are fixed first.
The inactive rows or columns are zero padded. -/
noncomputable section
open Finset
open scoped Classical
namespace PrimeGap37.PreShared
open PreW ExtSixthMean
variable {r e w N : ℕ}
set_option maxHeartbeats 1800000

abbrev Coherent := ∀ p : ℕ, (ZMod p)ˣ
def scale (j : Coherent) (w e : ℕ) : Coherent :=
  fun p => j p / (atUnit p e * (atUnit p (w/p))^2)

def primeEntry (a : Coherent) (i k : Unit r) (m n p : ℕ) : ℂ :=
  if hp : p.Prime ∧ p ∣ r then
    letI : Fact p.Prime := ⟨hp.1⟩
    let d := physMap p (down hp.2 i,down hp.2 k)
    raw ((a p)*d.1/atUnit p m) ((a p)*d.2/atUnit p n) 1
  else 0

def primitive (a : Coherent) (m n : Fin N → ℕ) (S T : Finset (Fin N))
    (i k : Unit r) : Mat N := fun x y =>
  if x ∈ S ∧ y ∈ T then ∏ p ∈ r.primeFactors, primeEntry a i k (m x) (n y) p else 0

def kept (w : ℕ) (m : Fin N → ℕ) := univ.filter (fun i => Nat.Coprime (m i) w)

def source (r w e : ℕ) (j : Coherent) (m n : Fin N → ℕ) : Unit r → Unit r → Mat N :=
  primitive (scale j w e) m n (kept w m) (kept w n)

def actual (G : ℕ+) (e : ℕ) (j : Coherent) (m n : Fin N → ℕ) (k : PreRows.Key) : Mat N :=
  let w := k.1*G.val
  let r := w/e
  mask (source r w e j m n (atUnit r k.2.1) (atUnit r k.2.2))
    (fun x => atUnit e (m x)) (fun y => atUnit e (n y))
    (atUnit e k.2.1 / atUnit e k.2.2)

theorem actual_code (G s : ℕ+) (e : ℕ) (he : e ∣ s.val*G.val)
    (j : Coherent) (m n : Fin N → ℕ) (i k : Unit (s.val*G.val)) :
    actual G e j m n (code G s (i,k)) =
      mask (source (s.val*G.val/e) (s.val*G.val) e j m n
        (down (Nat.div_dvd_of_dvd he) i) (down (Nat.div_dvd_of_dvd he) k))
        (fun x => atUnit e (m x)) (fun y => atUnit e (n y)) (down he i / down he k) := by
  simp only [actual,code,down_code (Nat.div_dvd_of_dvd he),down_code he]

theorem kept_unit {m : Fin N → ℕ} (hr : r ∣ w) (x : Fin N) (hx : x ∈ kept w m) :
    Nat.Coprime (m x) r :=
  (mem_filter.mp hx).2.coprime_dvd_right hr

def translated (m : Fin N → ℕ) (A M : ℝ) :=
  Function.Injective m ∧ ∃ l : ℤ, ∀ x, (l:ℝ) ≤ m x ∧ (m x:ℝ) ≤ l + A*M

/-- Direct physical-mean form of 80:1529–1545, restricted to the needed
positive integer labels and fixed subsets. C includes the original subpower
factor. No pivot configuration bound is substituted for the matrix mean. -/
def SYPrimitive (X R A M C : ℝ) (N : ℕ) :=
  ∀ r : ℕ, [NeZero r] → Squarefree r → (r:ℝ) ≤ X^R → 1 ≤ M →
    ∀ (a : Coherent) (m n : Fin N → ℕ), translated m A M → translated n A M →
    ∀ (S T : Finset (Fin N)), (∀ x ∈ S, Nat.Coprime (m x) r) →
    (∀ y ∈ T, Nat.Coprime (n y) r) →
    physicalMean r (primitive a m n S T) ≤ C*((r:ℝ)^3*M^4+(r:ℝ)^2*M^6)

end PrimeGap37.PreShared
end

