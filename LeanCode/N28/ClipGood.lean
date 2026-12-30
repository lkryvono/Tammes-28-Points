import N28.ClipTabs
import N28.RangeGood
import N28.Base
import Tammes.ClipPack
import N28.BC48x16
import N28.BE48x16
import N28.BC64
import N28.BE64
import N28.BC64x24
import N28.BE64x24
import N28.BC64x32
import N28.BE64x32
import N28.BC64x40
import N28.BE64x40
import N28.BC80x16
import N28.BE80x16
import N28.BC96x32
import N28.BE96x32
import N28.BC96x48
import N28.BE96x48

/-! The original grids cover all faces and every restriction preserves
the required lanes of the corresponding grid. -/
namespace N28.ClipTabs
open Tammes.CertK
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem valid : Clip.Valid tables c0 := by
  constructor
  · exact RangeTabs.valid.1
  · intro t h
    change t ∈ [LE48x16.tab, LE64.tab, LE64x24.tab, LE64x32.tab, LE64x40.tab, LE80x16.tab, LE96x32.tab, LE96x48.tab] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [BE48x16.certified, BE64.certified, BE64x24.certified, BE64x32.certified, BE64x40.certified, BE80x16.certified, BE96x32.certified, BE96x48.certified]
end N28.ClipTabs
#print axioms N28.ClipTabs.valid
