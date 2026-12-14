import Target168ExtLValue0
import Target168ExtLValue1
import Target168ExtLValue2
open PrimeGap37
namespace PrimeGap37.ExtL

#check @T0_eq
#check @T1_eq
#check @T2_eq
#print axioms T0_eq
#print axioms T1_eq
#print axioms T2_eq
#check @cap0
#check @cap1
#check @cap2
#print axioms cap0
#print axioms cap1
#print axioms cap2

theorem three_caps :
    (500:ℤ)*1458*87946982652*10^24*T 0 ≤ 5000*(RoughCost.dDiv:ℤ)*14166613770086 ∧
    (500:ℤ)*1458*87946982652*10^24*T 1 ≤ 5000*(RoughCost.dDiv:ℤ)*550074124623 ∧
    (500:ℤ)*1458*87946982652*10^24*T 2 ≤ 5000*(RoughCost.dDiv:ℤ)*22110132198 :=
  ⟨cap0,cap1,cap2⟩
#print axioms three_caps
end PrimeGap37.ExtL
