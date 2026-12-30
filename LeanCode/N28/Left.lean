import Tammes.GenBlocks
import N28.Maps
import N28.Base

/-! # The 93928 triangulations with 28 vertices that the search leaves (written by work/face/n28/cv/end28.py)

Number 0 is the triangulation `N28.faces` of the reference. The others are to be excluded one by one. -/

set_option maxRecDepth 100000
noncomputable section
namespace N28
open Tammes Tammes.Gen

/-- the triangulations 1 to 93927 -/
def left : List (List (Triple 28)) := mapsB 28 HB 1 (nH - 1)
theorem map0 : mapOf 28 (hullB 28 HB 0) = faces := by decide +kernel
theorem all_maps : mapsB 28 HB 0 nH = faces :: left := mapsB_cons map0

end N28
end
