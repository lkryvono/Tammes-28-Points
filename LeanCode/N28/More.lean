import Tammes.DegSat
import Tammes.GeoClique3
import N28.T32
import N28.Base

/-! # 28 points: no vertex of degree at least 10, bounds for the angles of a tile

Written by work/face/n28/gen28.py from the integers found with the programs of worker X4 (work/face/n28/deg/final/more28.json). -/

namespace N28
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- a vertex of degree at least 10 -/
def high : TagData := .of [-128, -81, -79, -84] [-8463745, -5936920, -5795121, -6161899] [[0, 12], [0, 2, 1, 4], [0, 0, 0, 3], [0, 0, 0, 6]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geoRows : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -110034), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -36668),
  ((-1000, 0, 0, 242), (-1000, 0, 0, 0), (0, 0, 0, 0), -3100094)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
/-- one evaluation of the packed check proves the tile bounds of a list of rows -/
theorem rows_hold {L : List Row} (h : rowsOK (tbOf 33 T32.rows) L = true) : ∀ r ∈ L, Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) h
theorem holds : ∀ r ∈ high.rows1 ++ geoRows, Holds c0 r := rows_hold (by decide +kernel)

variable {T : Atlas 28} {Y : Fin 28 → V} {R g : Fin 28 → Fin 28 → ℝ}

theorem lt_high (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 28) : (T.nbr v).card < 10 :=
  lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (lam := 5936920) (mU := 2267754) (m := 2382304) (k0 := 10) (by decide +kernel) H s v

theorem geo_ok : ∀ r ∈ geoRows, Holds c0 r := fun r h => holds r (List.mem_append_right _ h)

theorem cliqueTiles : CliqueTiles c0 (((36668 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) (((242 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) (((-3100094 : ℤ) : ℝ) / (65536 * ((1000 : ℤ) : ℝ))) := by
  have h := geo_ok
  simp only [geoRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2
theorem cliqueNum : CliqueNumP c0 (((36668 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) := by constructor <;> norm_num [c0]

end N28
