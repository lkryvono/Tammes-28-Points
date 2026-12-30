import N28.RefA
import N28.RefB
import N28.RefC

/-! # Reference for 28 points: the whole check -/

namespace N28
open Tammes.RefK

theorem refData_ok : refData.check = true := by rw [Data.check, ref1, ref2, ref3, ref4, ref5, ref6, ref7]; rfl

end N28
