import Tammes.MainHull
import Tammes.RefCase
import N28.Statement

/-! # 28 points: the constants that all parts use

The number `c0`, the triangulation of the hull of the reference (positively oriented, in the numbering of the table) and its edges. Written by
work/d/n28/mk28.py (worker D) from the table of N28/Statement.lean. The point number 20 is free. -/

namespace N28
open Tammes

/-- a rational number slightly above the interval of `c` -/
noncomputable def c0 : ℝ := 773231 / 1000000

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num
theorem c_le_c0 {c : ℝ} (h : c ≤ 773230262338064 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

/-- the 52 triangles of the hull of the reference -/
def faces : List (Triple 28) := [(0, 4, 17), (0, 17, 27), (0, 20, 24), (0, 24, 4), (0, 27, 20), (1, 3, 15), (1, 8, 20), (1, 15, 8), (1, 20, 27), (1, 27, 3),
  (2, 3, 27), (2, 6, 3), (2, 17, 23), (2, 23, 6), (2, 27, 17), (3, 6, 22), (3, 22, 15), (4, 12, 19), (4, 19, 17), (4, 24, 12),
  (5, 10, 14), (5, 11, 10), (5, 12, 11), (5, 13, 19), (5, 14, 13), (5, 19, 12), (6, 18, 22), (6, 23, 18), (7, 10, 16), (7, 14, 10),
  (7, 16, 25), (7, 21, 26), (7, 25, 21), (7, 26, 14), (8, 9, 20), (8, 15, 25), (8, 16, 9), (8, 25, 16), (9, 11, 24), (9, 16, 11),
  (9, 24, 20), (10, 11, 16), (11, 12, 24), (13, 14, 26), (13, 18, 23), (13, 23, 19), (13, 26, 18), (15, 21, 25), (15, 22, 21), (17, 19, 23),
  (18, 26, 22), (21, 22, 26)]

/-- the 72 edges of the hull between points of the core (6 more edges contain the free point) -/
def edges : List (Fin 28 × Fin 28) := [(0, 4), (0, 17), (0, 24), (0, 27), (1, 3), (1, 8), (1, 15), (1, 27), (2, 3), (2, 6), (2, 17), (2, 23), (2, 27), (3, 6), (3, 15), (3, 22), (3, 27), (4, 12),
  (4, 17), (4, 19), (4, 24), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14), (5, 19), (6, 18), (6, 22), (6, 23), (7, 10), (7, 14), (7, 16), (7, 21), (7, 25), (7, 26),
  (8, 9), (8, 15), (8, 16), (8, 25), (9, 11), (9, 16), (9, 24), (10, 11), (10, 14), (10, 16), (11, 12), (11, 16), (11, 24), (12, 19), (12, 24), (13, 14), (13, 18), (13, 19),
  (13, 23), (13, 26), (14, 26), (15, 21), (15, 22), (15, 25), (16, 25), (17, 19), (17, 23), (17, 27), (18, 22), (18, 23), (18, 26), (19, 23), (21, 22), (21, 25), (21, 26), (22, 26)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 28) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

end N28
