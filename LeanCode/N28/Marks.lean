import Tammes.DegCls
import N28.More

/-! # 28 points: not two vertices of degree 9

Weights and prices by worker X1 (work/face/n28/deg/final/marks32.json); written by work/face/n28/gen28.py. Labels: degree at most 5 | higher | marked. -/

namespace N28
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000
variable {T : Atlas 28} {Y : Fin 28 → V} {R g : Fin 28 → Fin 28 → ℝ}

def m99 : TagData := .of [-45, -48, -64, -64] [-3301018, -3521851, -4356271, -4356271] [[0, 0, 2, 2], [0, 0, 8, 8], [0, 0, 0, 0], [0, 0, 0, 0]] [[0, 1, 2, 2], [0, 3, 0, 0], [0, 0, 8, 8], [0, 0, 0, 8]] 0 0
theorem m99_rows : ∀ r ∈ m99.rowsL true, Holds c0 r := rows_hold (by decide +kernel)
theorem m99_num : m99.NumL (3390694) (1365911) 4 9 := by decide +kernel

theorem no99 (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9) {a b : Fin 28} (ha : (T.nbr a).card = 9) (hb : (T.nbr b).card = 9) : a = b :=
  TagData.no_two m99 (TagData.of_sym ..) c0_lt_one m99_rows m99_num (by decide +kernel) H s deg ha hb

end N28
