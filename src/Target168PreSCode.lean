import Target168PreSIndex

/-! Bilinear §6 and Outer §19. Encode the complete finite index with
the actual packet, column pair, mask, r₀, residue d₀ and variable d.
For fixed data no two original terms have the same encoded key. -/
open Finset
open scoped Classical SchwartzMap
noncomputable section
namespace PrimeGap37.PreS
open PeriodFront PeriodFront.Outer PeriodFront.Window PeriodFront.Opening PeriodFront.Bilinear

abbrev PacketIndex := (ℕ × ℕ) × ℕ
abbrev Code := PacketIndex × (ℕ × ℕ) × Key × ℕ × ℕ × ℕ

def encode (dual : Bool) (V : Member → ℕ) (o : Outer.Label) (pick : ℕ → ℕ)
    (s : Source) : Code :=
  let ⟨y,t,t',E₁,E₂,m,e⟩ := s
  let r₀ := y.1 / pick y.1
  let d := pick y.1 / E₁
  ((y.2,m),(column dual V t,column dual V t'),⟨(E₁,E₂),e⟩,r₀,d%(o.1*e),d)

def Code.y (q : Code) : Outer.Label :=
  (q.2.2.2.1*(q.2.2.1.1.1*q.2.2.2.2.2),q.1.1)

variable {p : Scales drift} {S : Finset Member} {V D : Member → ℕ}
    {G i j : ℕ} {ℓ : ℤ} {o y : Outer.Label} {χ : Palette G} {dual : Bool}
    {t t' : Entry} {E₁ E₂ m e : ℕ} {pick : ℕ → ℕ}

theorem mem_sources :
    (⟨y,t,t',E₁,E₂,m,e⟩:Source) ∈ sources S χ dual V o pick i j ℓ ↔
    y ∈ rows S χ dual V o ∧ t ∈ cells S χ dual V o y ∧ t' ∈ cells S χ dual V o y ∧
      E₁ ∈ (pick y.1).divisors ∧ E₂ ∈ (joined dual V y t t'/pick y.1).divisors ∧
      m ∈ range (lines o.1 y.1 i j ℓ).card ∧ e ∈ (E₁*E₂).divisors := by
  simp only [sources,mem_sigma,mem_product]

theorem decode_y (hp : ∀ u ∈ S, pick u.2 ∣ u.2) {s : Source}
    (hs : s ∈ sources S χ dual V o pick i j ℓ) :
    (encode dual V o pick s).y = s.1 := by
  rcases s with ⟨y,t,t',E₁,E₂,m,e⟩
  obtain ⟨_,ht,_,h₁,_⟩ := mem_sources.mp hs
  have hd := hp _ (mem_entries.mp (row_facts ht).1).1
  rw [(row_facts ht).2.2.2.1] at hd
  change (y.1/pick y.1*(E₁*(pick y.1/E₁)),y.2) = y
  rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp h₁).1,Nat.div_mul_cancel hd]

theorem encode_inj (held : Held V S G) (hp : ∀ u ∈ S, pick u.2 ∣ u.2) :
    Set.InjOn (encode dual V o pick) (sources S χ dual V o pick i j ℓ : Set Source) := by
  intro s hs t ht he
  have hy := (decode_y hp hs).symm.trans ((congrArg Code.y he).trans (decode_y hp ht))
  rcases s with ⟨y,u,v,E₁,E₂,m,e⟩
  rcases t with ⟨y',u',v',E₁',E₂',m',e'⟩
  change y = y' at hy
  subst y'
  obtain ⟨_,hu,hv,_⟩ := mem_sources.mp hs
  obtain ⟨_,hu',hv',_⟩ := mem_sources.mp ht
  have h₁ : u = u' := cells_inj held hu hu' (congrArg (fun z => z.2.1.1) he)
  have h₂ : v = v' := cells_inj held hv hv' (congrArg (fun z => z.2.1.2) he)
  have h₃ : E₁ = E₁' := congrArg (fun z => z.2.2.1.1.1) he
  have h₄ : E₂ = E₂' := congrArg (fun z => z.2.2.1.1.2) he
  have h₅ : m = m' := congrArg (fun z => z.1.2) he
  have h₆ : e = e' := congrArg (fun z => z.2.2.1.2) he
  subst_vars
  rfl

theorem encode_packet (a : Assigned p S V G dual o) (hi : i.Coprime G)
    {s : Source} (hs : s ∈ sources S χ dual V o pick i j ℓ) :
    (encode dual V o pick s).1 ∈ a.packet ℓ := by
  rcases s with ⟨y,t,t',E₁,E₂,m,e⟩
  obtain ⟨hy,_,_,_,_,hm,_⟩ := mem_sources.mp hs
  obtain ⟨hc,hu⟩ := row_units a.held hi hy
  refine mem_product.mpr ⟨(a.row_mem hy).2.2,?_⟩
  change m ∈ range (Int.gcd p.c ℓ)
  rw [a.c]
  exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp hm) (line_count hc hu j ℓ))

def coded (S : Finset Member) {G : ℕ} (χ : Palette G) (dual : Bool)
    (V : Member → ℕ) (o : Outer.Label) (pick : ℕ → ℕ) (i j : ℕ) (ℓ : ℤ) :=
  (sources S χ dual V o pick i j ℓ).image (encode dual V o pick)

def recover (S : Finset Member) {G : ℕ} (χ : Palette G) (dual : Bool)
    (V : Member → ℕ) (o : Outer.Label) (pick : ℕ → ℕ) (i j : ℕ) (ℓ : ℤ) (q : Code) :=
  if h : q ∈ coded S χ dual V o pick i j ℓ then
    (mem_image.mp h).choose else (⟨(0,0,0),((0,0),0,0),((0,0),0,0),0,0,0,0⟩:Source)

theorem recover_ok {q : Code} (hq : q ∈ coded S χ dual V o pick i j ℓ) :
    recover S χ dual V o pick i j ℓ q ∈ sources S χ dual V o pick i j ℓ ∧
      encode dual V o pick (recover S χ dual V o pick i j ℓ q) = q := by
  rw [recover,dite_eq_left hq]
  exact (mem_image.mp hq).choose_spec

theorem coded_energy [NeZero o.1] {α : ℕ} (held : Held V S G)
    (hα : α.Coprime G) (hi : i.Coprime G) (hj : j.Coprime G)
    (pick : ℕ → ℕ) (hp : ∀ m ∈ S, pick m.2 ∣ m.2)
    (χ : Palette G) (dual : Bool) (z : Member → ℂ) (A M N C : ℝ)
    (ψ : 𝓢(ℝ,ℂ)) (φ : ℝ → ℝ) (ℓ : ℤ) :
    (rightEnergy S χ dual V o z A M N C ψ φ α i j ℓ:ℂ) =
      ∑ q ∈ coded S χ dual V o pick i j ℓ,
        rawPoint χ dual V o pick z A M N C ψ φ α i j ℓ (recover S χ dual V o pick i j ℓ q) := by
  rw [indexed held hα hi hj pick hp,coded,sum_image (encode_inj held hp)]
  refine sum_congr rfl fun s hs => ?_
  have h := recover_ok (S:=S) (χ:=χ) (i:=i) (j:=j) (ℓ:=ℓ)
    (mem_image_of_mem (encode dual V o pick) hs)
  rw [encode_inj held hp h.1 hs h.2]

#print axioms mem_sources
#print axioms decode_y
#print axioms encode_inj
#print axioms encode_packet
#print axioms recover_ok
#print axioms coded_energy
end PrimeGap37.PreS
end
