import N28.Exc28
import N28.L.All
import N28.RefT
import N28.COutL

/-! # Tammes' problem for 28 points: the final theorem

`tammes28_of_ordinary` (N28/Exc28.lean): the degrees 3, 8 and 9 are done; `search` (N28/L/All.lean): the search with the degrees 4 to 7 leaves the triangulations of the list `left`;
`ref` (N28/RefT.lean): the triangulation of the reference; `goodL` (N28/COutL.lean): all other triangulations of the list. -/

noncomputable section
namespace N28
open Tammes Hull27 Tammes.Gen
/-- **Tammes' problem for 28 points** -/
theorem tammes28 : Tammes28 := tammes28_of_ordinary search ref goodL
end N28
end
#print axioms N28.tammes28
