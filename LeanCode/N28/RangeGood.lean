import N28.RangeTabs
import N28.Base
import Tammes.RangePack
import N28.BC48x16
import N28.BD48x16
import N28.BC64
import N28.BD64
import N28.BC64x24
import N28.BD64x24
import N28.BC64x32
import N28.BD64x32
import N28.BC64x40
import N28.BD64x40
import N28.BC80x16
import N28.BD80x16
import N28.BC96x32
import N28.BD96x32
import N28.BC96x48
import N28.BD96x48

/-! The original grids cover all faces and every restriction preserves
the required lanes of the corresponding grid. -/
namespace N28.RangeTabs
open Tammes.CertK
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem valid : Range.Valid tables c0 := by
  constructor
  · intro L h
    change L ∈ [LC48x16.L, LC64.L, LC64x24.L, LC64x32.L, LC64x40.L, LC80x16.L, LC96x32.L, LC96x48.L] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, _, _, BC48x16.good⟩, ⟨_, _, _, BC64.good⟩, ⟨_, _, _, BC64x24.good⟩, ⟨_, _, _, BC64x32.good⟩, ⟨_, _, _, BC64x40.good⟩, ⟨_, _, _, BC80x16.good⟩, ⟨_, _, _, BC96x32.good⟩, ⟨_, _, _, BC96x48.good⟩]
  · intro t h
    change t ∈ [LD48x16.tab, LD64.tab, LD64x24.tab, LD64x32.tab, LD64x40.tab, LD80x16.tab, LD96x32.tab, LD96x48.tab] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [BD48x16.certified, BD64.certified, BD64x24.certified, BD64x32.certified, BD64x40.certified, BD80x16.certified, BD96x32.certified, BD96x48.certified]
end N28.RangeTabs
#print axioms N28.RangeTabs.valid
