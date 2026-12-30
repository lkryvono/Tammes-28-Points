import Tammes.GenBlocks
import N28.B.MapsE13
import N28.Base

/-! # The 1649 triangulations with 28 vertices that the search from a vertex of degree 8 leaves (written by work/e/n28/l8/final8.py) -/

noncomputable section
namespace N28
open Tammes Tammes.Gen
/-- the number of triangulations with a vertex of degree 8 -/
abbrev nH8 : Nat := 1649
/-- the block `b` -/
abbrev HB8 : Nat → Nat := HBe13
/-- the triangulations with a vertex of degree 8 -/
def left8 : List (List (Triple 28)) := mapsB 28 HB8 0 nH8
end N28
end
