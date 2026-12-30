import N28.L.Search8
import N28.Exc
import N28.Oct.Search3
import N28.Oct.Out
import N28.OctF.Out
import N28.CEOutL

/-! # 28 points: the exceptional degrees are done (worker E)

`tammes28_all` (N28/FinT.lean) asks for eight statements about the vertices of degree 3, 8 and 9: the four searches and the exclusion of the triangulations that they leave. All eight are theorems; what remains
is the search with the degrees 4 to 7, the reference and the triangulations that this search leaves. -/

noncomputable section
namespace N28
open Tammes Hull27

/-- **It is enough to treat the triangulations whose degrees are 4 to 7.** -/
theorem tammes28_of_ordinary {L : List (List (Triple 28))} (search : SSearchD c0 4 7 (faces :: L)) (ref : Good28 faces) (good : ∀ l ∈ L, Good28 l) : Tammes28 :=
  tammes28_all search search8 search9 search88 Oct.search3 ref good good8L Oct.out OctF.out Oct.out
end N28
end
#print axioms N28.tammes28_of_ordinary
