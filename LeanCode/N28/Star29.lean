import N28.Star29.Rows
import N28.StarJ.OppH
import N28.Opp
import Tammes.StarPrice4
import N28.Star29.Pm
import N28.Star29.C00
import N28.Star29.C01
import N28.Star29.C02
import N28.Star29.C03
import N28.Star29.C04
import N28.Star29.C09
import N28.Star29.C10
import N28.Star29.C11
import N28.Star29.C12
import N28.Star29.C13
import N28.Star29.C19
import N28.Star29.C20
import N28.Star29.C21
import N28.Star29.C22
import N28.Star29.C29
import N28.Star29.C30
import N28.Star29.C31
import N28.Star29.C40
import N28.Star29.C41
import N28.Star29.C42
import N28.Star29.C51
import N28.Star29.C52
import N28.Star29.C63

/-! # The prices of the stars for 29 points at the constant of 28 points (worker D, written by work/d/none/b29/star29.py, a copy of B's star26.py; data of X4, X1)

Used for the statement that no admissible configuration of 29 points exists at `N28.c0`. The bounds of the stars are those of 28 points (`N28.StarJ.VF`, `VG` with `okSF` and so on): they do not speak of the number of points.
For each of the 6 classes of numbers of degrees that are searched, `N28.Star29.C<i>.s1`, `s2`, `s3`: the three tables `X1`, `X2`, `X3` of N28/Star29/T<i>.lean are prices of stars (`StarsP`) for every hull of 29 points.
`none`: the prices exclude the other 113 classes. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace N28
open Tammes Tammes.Wide Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK Tammes.Star Tammes.StarK

namespace Star29
theorem geo (Y : Fin 29 → V) (T : Atlas 29) (R g : Fin 29 → Fin 29 → ℝ) (s : Sep c0 Y) (H : IsHull T c0 Y R g) (cl : Clique T) : Tammes.Star.Geo c0 T := ⟨⟨Y, R, g, s, H⟩, cl⟩

/-- the budget of the first cost for 29 points, the number of X4's full29.json -/
theorem budF (n0 n1 : Nat) : Tammes.StarK.bud F 29 n0 n1 5521909645 = true := by
  have h : Tammes.StarK.bud F 29 0 0 5521909645 = true := by decide +kernel
  rw [← h]; unfold Tammes.StarK.bud F; simp only [Nat.mul_eq, Nat.zero_mul]

/-- the prices of the tiles for 4 colours and opposite colours (`N28.Opp.tiles`), for 29 points -/
theorem opp {T : Atlas 29} {Y : Fin 29 → V} {R g : Fin 29 → Fin 29 → ℝ} (H : IsHull T (773231 / 1000000) Y R g) (s : Sep (773231 / 1000000) Y) : Prices4 T Opp.V (gM4 Opp.Q) :=
  prices4_of H s (by norm_num) Opp.tiles fun d h4 h7 => by interval_cases d <;> decide +kernel
/-- the prices of the tiles that depend on the three degrees only (`N28.StarJ.OppH.tiles`), for 29 points -/
theorem oppH {T : Atlas 29} {Y : Fin 29 → V} {R g : Fin 29 → Fin 29 → ℝ} (H : IsHull T (773231 / 1000000) Y R g) (s : Sep (773231 / 1000000) Y) : Prices4 T OppH.V (gM4 OppH.Q) :=
  prices4_of H s (by norm_num) OppH.tiles fun d h4 h7 => by interval_cases d <;> decide +kernel

theorem prices2 (T : Atlas 29) (G : Tammes.Star.Geo c0 T) : Prices4 T Opp.V (gM4 Q2) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  have e : Opp.Q = Q2 := by decide +kernel
  rw [← e]; exact opp H s
def W3 (d : ℕ) : ℤ := 3 * OppH.V d
theorem prices3 (T : Atlas 29) (G : Tammes.Star.Geo c0 T) : Prices4 T W3 (gM4 Q3) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  exact scale4 3 (oppH H s) (fun i _ => by unfold W3; norm_num) (by decide +kernel)

theorem C00.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C00.X1 [0, 12, 17, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C00.fin C00.words
theorem C00.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C00.X2 [0, 12, 17, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C00.sy2 C00.fc2 C00.sc2 (by decide +kernel)
theorem C00.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C00.X3 [0, 12, 17, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C00.sy3 C00.fc3 C00.sc3 (by decide +kernel)
theorem C01.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C01.X1 [0, 13, 15, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C01.fin C01.words
theorem C01.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C01.X2 [0, 13, 15, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C01.sy2 C01.fc2 C01.sc2 (by decide +kernel)
theorem C01.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C01.X3 [0, 13, 15, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C01.sy3 C01.fc3 C01.sc3 (by decide +kernel)
theorem C02.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C02.X1 [0, 14, 13, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C02.fin C02.words
theorem C02.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C02.X2 [0, 14, 13, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C02.sy2 C02.fc2 C02.sc2 (by decide +kernel)
theorem C02.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C02.X3 [0, 14, 13, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C02.sy3 C02.fc3 C02.sc3 (by decide +kernel)
theorem C09.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C09.X1 [1, 10, 18, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C09.fin C09.words
theorem C09.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C09.X2 [1, 10, 18, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C09.sy2 C09.fc2 C09.sc2 (by decide +kernel)
theorem C09.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C09.X3 [1, 10, 18, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C09.sy3 C09.fc3 C09.sc3 (by decide +kernel)
theorem C10.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C10.X1 [1, 11, 16, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C10.fin C10.words
theorem C10.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C10.X2 [1, 11, 16, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C10.sy2 C10.fc2 C10.sc2 (by decide +kernel)
theorem C10.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C10.X3 [1, 11, 16, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C10.sy3 C10.fc3 C10.sc3 (by decide +kernel)
theorem C11.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C11.X1 [1, 12, 14, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C11.fin C11.words
theorem C11.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C11.X2 [1, 12, 14, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C11.sy2 C11.fc2 C11.sc2 (by decide +kernel)
theorem C11.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C11.X3 [1, 12, 14, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C11.sy3 C11.fc3 C11.sc3 (by decide +kernel)

/-- the classes that are searched -/
def searched : List (List ℕ) := [[0, 12, 17, 0], [0, 13, 15, 1], [0, 14, 13, 2], [1, 10, 18, 0], [1, 11, 16, 1], [1, 12, 14, 2]]
/-- the classes that the prices of the stars exclude -/
def rest : List (List ℕ) := [[0, 15, 11, 3], [0, 16, 9, 4], [0, 17, 7, 5], [0, 18, 5, 6], [0, 19, 3, 7], [0, 20, 1, 8], [1, 13, 12, 3], [1, 14, 10, 4], [1, 15, 8, 5], [1, 16, 6, 6], [1, 17, 4, 7], [1, 18, 2, 8], [1, 19, 0, 9], [2, 8, 19, 0], [2, 9, 17, 1], [2, 10, 15, 2], [2, 11, 13, 3], [2, 12, 11, 4], [2, 13, 9, 5], [2, 14, 7, 6], [2, 15, 5, 7], [2, 16, 3, 8], [2, 17, 1, 9], [3, 6, 20, 0], [3, 7, 18, 1], [3, 8, 16, 2], [3, 9, 14, 3], [3, 10, 12, 4], [3, 11, 10, 5], [3, 12, 8, 6], [3, 13, 6, 7], [3, 14, 4, 8], [3, 15, 2, 9], [3, 16, 0, 10], [4, 4, 21, 0], [4, 5, 19, 1], [4, 6, 17, 2], [4, 7, 15, 3], [4, 8, 13, 4], [4, 9, 11, 5], [4, 10, 9, 6], [4, 11, 7, 7], [4, 12, 5, 8], [4, 13, 3, 9], [4, 14, 1, 10], [5, 2, 22, 0], [5, 3, 20, 1], [5, 4, 18, 2], [5, 5, 16, 3], [5, 6, 14, 4], [5, 7, 12, 5], [5, 8, 10, 6], [5, 9, 8, 7], [5, 10, 6, 8], [5, 11, 4, 9], [5, 12, 2, 10], [5, 13, 0, 11], [6, 0, 23, 0], [6, 1, 21, 1], [6, 2, 19, 2], [6, 3, 17, 3], [6, 4, 15, 4], [6, 5, 13, 5], [6, 6, 11, 6], [6, 7, 9, 7], [6, 8, 7, 8], [6, 9, 5, 9], [6, 10, 3, 10], [6, 11, 1, 11], [7, 0, 20, 2], [7, 1, 18, 3], [7, 2, 16, 4], [7, 3, 14, 5], [7, 4, 12, 6], [7, 5, 10, 7], [7, 6, 8, 8], [7, 7, 6, 9], [7, 8, 4, 10], [7, 9, 2, 11], [7, 10, 0, 12], [8, 0, 17, 4], [8, 1, 15, 5], [8, 2, 13, 6], [8, 3, 11, 7], [8, 4, 9, 8], [8, 5, 7, 9], [8, 6, 5, 10], [8, 7, 3, 11], [8, 8, 1, 12], [9, 0, 14, 6], [9, 1, 12, 7], [9, 2, 10, 8], [9, 3, 8, 9], [9, 4, 6, 10], [9, 5, 4, 11], [9, 6, 2, 12], [9, 7, 0, 13], [10, 0, 11, 8], [10, 1, 9, 9], [10, 2, 7, 10], [10, 3, 5, 11], [10, 4, 3, 12], [10, 5, 1, 13], [11, 0, 8, 10], [11, 1, 6, 11], [11, 2, 4, 12], [11, 3, 2, 13], [11, 4, 0, 14], [12, 0, 5, 12], [12, 1, 3, 13], [12, 2, 1, 14], [13, 0, 2, 14], [13, 1, 0, 15]]

theorem classes_all : ∀ a b c d, a + b + c + d = 29 → 2 * a + b = 12 + d → [a, b, c, d] ∈ searched ++ rest := by
  intro a b c d h1 h2
  have ha : a ≤ 13 := by omega
  have hd : d ≤ 15 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 29 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide
end Star29

/-- the prices of the stars exclude the other classes -/
theorem Star29.none : ∀ N ∈ Star29.rest, ∀ T : Atlas 29, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Tammes.Star.Geo c0 T → False := by
  intro N hN T r reg n G
  simp only [Star29.rest, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C03.fin rfl Star29.C03.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C04.fin rfl Star29.C04.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsF (B := 5521909645) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsF (B := 5521909645) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 100839566) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C12.fin rfl Star29.C12.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C13.fin rfl Star29.C13.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsF (B := 5521909645) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 205378651) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C19.fin rfl Star29.C19.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C20.fin rfl Star29.C20.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C21.fin rfl Star29.C21.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C22.fin rfl Star29.C22.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsF (B := 5521909645) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 309917737) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 24618722) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C29.fin rfl Star29.C29.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C30.fin rfl Star29.C30.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C31.fin rfl Star29.C31.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsF (B := 5521909645) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsF (B := 5521909645) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 129157807) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C40.fin rfl Star29.C40.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C41.fin rfl Star29.C41.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C42.fin rfl Star29.C42.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsF (B := 5521909645) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 233696893) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C51.fin rfl Star29.C51.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C52.fin rfl Star29.C52.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsF (B := 5521909645) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsF (B := 5521909645) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 52936963) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star29.rowsF Star29.rowsG (by norm_num) Star29.C63.fin rfl Star29.C63.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsF (B := 5521909645) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsF (B := 5521909645) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 157476049) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 262015134) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star29.rowsG (B := 0) (by decide +kernel) reg n G

end N28
end
