import Target168SixthReplacesA4

 

namespace PrimeGap37.SwitchSixthAudit

open PrimeGap37.SixthRows

 
def SwitchBox (q m v e : ℝ) : Prop :=
  24999/50000 ≤ q ∧ q ≤ 263/500 ∧
  0 ≤ m ∧ m ≤ 119/1000 ∧
  13/50 ≤ v ∧ v ≤ 34/125 ∧
  0 ≤ e ∧ e ≤ 1/50

 
def SwitchPower (q m v e s P : ℝ) : Prop :=
  ZeroFreq q m s P ∨
  ∃ b D, (b = 0 ∨ b = 2*m-v) ∧
    Triple m (q-v) v (q-v-v) (1+(q-v)-2*q-m) e D ∧
    P = q-1/2-v/4+(2*m+b+D)/12

 
theorem central_bound {q m v e t : ℝ} (hbox : SwitchBox q m v e)
    (ht : ZeroFreq q m (34/125) t) : t ≤ -31/2000 := by
  rcases hbox with ⟨hq0, hq1, hm0, hm1, hv0, hv1, he0, he1⟩
  rcases ht with h | h <;> linarith

set_option maxHeartbeats 3000000

 
theorem noncentral_bound {q m v e b D : ℝ} (hbox : SwitchBox q m v e)
    (hb : b = 0 ∨ b = 2*m-v)
    (hD : Triple m (q-v) v (q-v-v) (1+(q-v)-2*q-m) e D) :
    q-1/2-v/4+(2*m+b+D)/12 ≤ -223/36000 := by
  rcases hbox with ⟨hq0, hq1, hm0, hm1, hv0, hv1, he0, he1⟩
  rcases hD with h | h | h | h | h | h | h | h <;>
    rcases hb with he | he <;> linarith

 
theorem aux_bound {q m v e : ℝ} (hbox : SwitchBox q m v e) :
    6*m/7 < q - 34/125 := by
  rcases hbox with ⟨hq0, hq1, hm0, hm1, hv0, hv1, he0, he1⟩
  linarith

 
theorem eighteen_bound {q m v e P : ℝ} (hbox : SwitchBox q m v e)
    (hP : SwitchPower q m v e (34/125) P) :
    P ≤ -223/36000 ∧ 6*m/7 < q - 34/125 := by
  refine ⟨?_, aux_bound hbox⟩
  rcases hP with h | ⟨b, D, hb, hD, rfl⟩
  · have hc : P ≤ -31/2000 := central_bound hbox h
    linarith
  · exact noncentral_bound hbox hb hD

 
theorem central_bound_attained :
    ZeroFreq (263/500 : ℝ) (119/1000) (34/125) (-31/2000) := by
  unfold ZeroFreq
  left
  norm_num

 
theorem noncentral_bound_attained :
    ∃ q m v e b D, SwitchBox q m v e ∧ (b = 0 ∨ b = 2*m-v) ∧
      Triple m (q-v) v (q-v-v) (1+(q-v)-2*q-m) e D ∧
      q-1/2-v/4+(2*m+b+D)/12 = -223/36000 := by
  refine ⟨263/500, 119/1000, 13/50, 1/50, 0,
    (2*(119/1000)+(-(263/500-13/50)+1/50-6*(119/1000)/7)/3) +
      ((1+(263/500-13/50)-2*(263/500)-119/1000)+(263/500-13/50)-13/50)/3, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SwitchBox
    repeat' apply And.intro
    all_goals norm_num
  · left
    norm_num
  · unfold Triple
    right; right; right; right; right; right; right
    norm_num
  · norm_num

end PrimeGap37.SwitchSixthAudit
