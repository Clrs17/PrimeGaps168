import Target168ExtMK06N03
import Target168ExtMK06N04
import Target168ExtMK06N05
import Target168ExtMK07N03
import Target168ExtMK07N04
import Target168ExtMK07N05
import Target168ExtMK08N03
import Target168ExtMK08N04
import Target168ExtMK08N05
import Target168ExtMK09N03
import Target168ExtMK09N04
import Target168ExtMK09N05
import Target168ExtMK10N03
import Target168ExtMK10N04
import Target168ExtMK10N05
import Target168ExtMK11N03
import Target168ExtMK11N04
import Target168ExtMK11N05
import Target168ExtMK11N06
import Target168ExtMK11N07
import Target168ExtMK12N03
import Target168ExtMK12N04
import Target168ExtMK12N05
import Target168ExtMK12N06
import Target168ExtMK12N07
import Target168ExtMK13N03
import Target168ExtMK13N04
import Target168ExtMK13N05
import Target168ExtMK13N06
import Target168ExtMK13N07
import Target168ExtMK14N03
import Target168ExtMK14N04
import Target168ExtMK14N05
import Target168ExtMK14N06
import Target168ExtMK14N07
import Target168ExtMK15N03
import Target168ExtMK15N04
import Target168ExtMK15N05
import Target168ExtMK15N06
import Target168ExtMK15N07
import Target168ExtMK16N03
import Target168ExtMK16N04
import Target168ExtMK16N05
import Target168ExtMK16N06
import Target168ExtMK16N07
import Target168ExtMK16N08
import Target168ExtMK16N09
import Target168ExtMK17N03
import Target168ExtMK17N04
import Target168ExtMK17N05
import Target168ExtMK17N06
import Target168ExtMK17N07
import Target168ExtMK17N08
import Target168ExtMK17N09

/-! target168_gateaudit_price.md §§11–12. Machine-readable index for N. -/
namespace PrimeGap37.ExtM

structure GroupIndex where
  row : ℕ
  N : ℕ
  parents : ℕ
  leaves : ℕ
  strong : ℕ
  flat : ℕ
  units : ℕ

def groups : List GroupIndex := [
  ⟨6, 3, 7, 224, 224, 0, 5242904297000⟩,
  ⟨6, 4, 12, 192, 192, 0, 231834774282⟩,
  ⟨6, 5, 20, 160, 160, 0, 529094075617⟩,
  ⟨7, 3, 7, 224, 224, 0, 5596059516938⟩,
  ⟨7, 4, 12, 192, 192, 0, 274193647958⟩,
  ⟨7, 5, 20, 160, 160, 0, 626827920479⟩,
  ⟨8, 3, 7, 224, 224, 0, 6037070331245⟩,
  ⟨8, 4, 12, 192, 192, 0, 330883776187⟩,
  ⟨8, 5, 20, 160, 160, 0, 724230419775⟩,
  ⟨9, 3, 7, 224, 224, 0, 6393338192789⟩,
  ⟨9, 4, 12, 192, 192, 0, 383405127989⟩,
  ⟨9, 5, 20, 160, 160, 0, 812793877240⟩,
  ⟨10, 3, 7, 224, 224, 0, 6944926066834⟩,
  ⟨10, 4, 30, 480, 480, 0, 496067956217⟩,
  ⟨10, 5, 81, 648, 648, 0, 942011941454⟩,
  ⟨11, 3, 7, 224, 224, 0, 7380615188012⟩,
  ⟨11, 4, 31, 496, 496, 0, 785757418865⟩,
  ⟨11, 5, 83, 664, 648, 16, 919814553771⟩,
  ⟨11, 6, 1, 4, 0, 4, 22⟩,
  ⟨11, 7, 1, 2, 0, 2, 1⟩,
  ⟨12, 3, 7, 224, 224, 0, 7832149965860⟩,
  ⟨12, 4, 31, 496, 496, 0, 1154398588860⟩,
  ⟨12, 5, 83, 664, 648, 16, 850830762201⟩,
  ⟨12, 6, 1, 4, 0, 4, 686815151⟩,
  ⟨12, 7, 1, 2, 0, 2, 578124⟩,
  ⟨13, 3, 7, 224, 224, 0, 8401666952598⟩,
  ⟨13, 4, 31, 496, 496, 0, 1353796392043⟩,
  ⟨13, 5, 83, 664, 648, 16, 893730859146⟩,
  ⟨13, 6, 1, 4, 0, 4, 11952709479⟩,
  ⟨13, 7, 1, 2, 0, 2, 20181806⟩,
  ⟨14, 3, 7, 224, 224, 0, 9391141463262⟩,
  ⟨14, 4, 31, 496, 496, 0, 939515981190⟩,
  ⟨14, 5, 85, 680, 664, 16, 1159876893685⟩,
  ⟨14, 6, 1, 4, 0, 4, 98641819233⟩,
  ⟨14, 7, 1, 2, 0, 2, 395701476⟩,
  ⟨15, 3, 5, 160, 160, 0, 10336439134942⟩,
  ⟨15, 4, 27, 432, 432, 0, 475146819913⟩,
  ⟨15, 5, 82, 656, 608, 48, 258057366291⟩,
  ⟨15, 6, 1, 4, 0, 4, 172433648400⟩,
  ⟨15, 7, 1, 2, 0, 2, 415205631⟩,
  ⟨16, 3, 5, 160, 160, 0, 10433577514655⟩,
  ⟨16, 4, 27, 432, 432, 0, 608103028782⟩,
  ⟨16, 5, 87, 696, 616, 80, 522169471252⟩,
  ⟨16, 6, 4, 16, 0, 16, 361104131729⟩,
  ⟨16, 7, 7, 14, 0, 14, 2781443⟩,
  ⟨16, 8, 1, 1, 0, 1, 1⟩,
  ⟨16, 9, 1, 1, 0, 1, 1⟩,
  ⟨17, 3, 5, 160, 160, 0, 10378364229228⟩,
  ⟨17, 4, 30, 480, 479, 1, 1193871614382⟩,
  ⟨17, 5, 91, 728, 496, 232, 937501156463⟩,
  ⟨17, 6, 9, 36, 0, 36, 479978088658⟩,
  ⟨17, 7, 13, 26, 0, 26, 8078753010⟩,
  ⟨17, 8, 1, 1, 0, 1, 125650⟩,
  ⟨17, 9, 1, 1, 0, 1, 12689⟩
]

def zeroGroups : List (ℕ × ℕ) := [(6, 6), (7, 6), (8, 6), (9, 6), (10, 6), (15, 8)]
def missingGroups : List (ℕ × ℕ) := [(6, 7), (6, 8), (6, 9), (7, 7), (7, 8), (7, 9), (8, 7), (8, 8), (8, 9), (9, 7), (9, 8), (9, 9), (10, 7), (10, 8), (10, 9), (11, 8), (11, 9), (12, 8), (12, 9), (13, 8), (13, 9), (14, 8), (14, 9), (15, 9)]

set_option maxRecDepth 16384 in
theorem groups_count : groups.length = 54 := by decide +kernel
set_option maxRecDepth 16384 in
theorem parents_total : (groups.map (·.parents)).sum = 1166 := by decide +kernel
set_option maxRecDepth 16384 in
theorem leaves_total : (groups.map (·.leaves)).sum = 13238 := by decide +kernel
set_option maxRecDepth 16384 in
theorem leaves_partition : (groups.map (·.strong)).sum + (groups.map (·.flat)).sum = 13238 := by decide +kernel
set_option maxRecDepth 16384 in
theorem group_account : groups.length + zeroGroups.length + missingGroups.length = 84 := by decide +kernel

#print axioms groups_count
#print axioms parents_total
#print axioms leaves_total
#print axioms leaves_partition
#print axioms group_account
end PrimeGap37.ExtM
