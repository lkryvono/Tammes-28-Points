import N28.StarJ.Tabs
import N28.StarJ.OppH
import N28.Opp
import Tammes.StarPrice4
import N28.StarJ.C00
import N28.StarJ.C01
import N28.StarJ.C02
import N28.StarJ.C03
import N28.StarJ.C04
import N28.StarJ.C05
import N28.StarJ.C06
import N28.StarJ.C07
import N28.StarJ.C08
import N28.StarJ.C09
import N28.StarJ.C10
import N28.StarJ.C11
import N28.StarJ.C12
import N28.StarJ.C13
import N28.StarJ.C14
import N28.StarJ.C15
import N28.StarJ.C16
import N28.StarJ.C17
import N28.StarJ.C18
import N28.StarJ.C19
import N28.StarJ.C20
import N28.StarJ.C21
import N28.StarJ.C22
import N28.StarJ.C23
import N28.StarJ.C24
import N28.StarJ.C25
import N28.StarJ.C26
import N28.StarJ.C27
import N28.StarJ.C28
import N28.StarJ.C29
import N28.StarJ.C30
import N28.StarJ.C31
import N28.StarJ.C32
import N28.StarJ.C33
import N28.StarJ.C34
import N28.StarJ.C35
import N28.StarJ.C36
import N28.StarJ.C37
import N28.StarJ.C38
import N28.StarJ.C39
import N28.StarJ.C40
import N28.StarJ.C41
import N28.StarJ.C42
import N28.StarJ.C43
import N28.StarJ.C44
import N28.StarJ.C45
import N28.StarJ.C46
import N28.StarJ.C47
import N28.StarJ.C48
import N28.StarJ.C49
import N28.StarJ.C50
import N28.StarJ.C51
import N28.StarJ.C52
import N28.StarJ.C53
import N28.StarJ.C54
import N28.StarJ.C55
import N28.StarJ.C56
import N28.StarJ.C57
import N28.StarJ.C58
import N28.StarJ.C59
import N28.StarJ.C60
import N28.StarJ.C61
import N28.StarJ.C62
import N28.StarJ.C63
import N28.StarJ.C64
import N28.StarJ.C65
import N28.StarJ.C66
import N28.StarJ.C67
import N28.StarJ.C68
import N28.StarJ.C69
import N28.StarJ.C70
import N28.StarJ.C71
import N28.StarJ.C72
import N28.StarJ.C73
import N28.StarJ.C74
import N28.StarJ.C75
import N28.StarJ.C76
import N28.StarJ.C77
import N28.StarJ.C78
import N28.StarJ.C79
import N28.StarJ.C80
import N28.StarJ.C81
import N28.StarJ.C82
import N28.StarJ.C83
import N28.StarJ.C84
import N28.StarJ.C85
import N28.StarJ.C86
import N28.StarJ.C87
import N28.StarJ.C88
import N28.StarJ.C91
import N28.StarJ.C92
import N28.StarJ.C93
import N28.StarJ.C94
import N28.StarJ.C98
import N28.StarJ.C99

/-! # The prices of the stars for 28 points (worker E, written by work/e/w29/clsj.py)

For each class of numbers of degrees that is searched, `N28.StarJ.C<i>.s1`, `s2`, `s3`: the three tables `X1`, `X2`, `X3` of N28/StarJ/T<i>.lean are prices of stars (`StarsP`) for every hull.
`X1`: ordinary and weighted prices of stars in one inequality (`Tammes.Join.slack`), `X2`, `X3`: shares of the tiles. `none`: the prices exclude the other classes. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace N28
open Tammes Tammes.Wide Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK

theorem geo (Y : Fin 28 → V) (T : Atlas 28) (R g : Fin 28 → Fin 28 → ℝ) (s : Sep c0 Y) (H : IsHull T c0 Y R g) (cl : Clique T) : Tammes.Star.Geo c0 T := ⟨⟨Y, R, g, s, H⟩, cl⟩

namespace StarJ
theorem prices2 (T : Atlas 28) (G : Tammes.Star.Geo c0 T) : Prices4 T Opp.V (gM4 Q2) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  have e : Opp.Q = Q2 := by decide +kernel
  rw [← e]; exact Opp.prices H s
def W3 (d : ℕ) : ℤ := 3 * OppH.V d
theorem prices3 (T : Atlas 28) (G : Tammes.Star.Geo c0 T) : Prices4 T W3 (gM4 Q3) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  exact scale4 3 (OppH.prices H s) (fun i _ => by unfold W3; norm_num) (by decide +kernel)

theorem C00.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C00.X1 [0, 12, 16, 0] := Join.slack (C := C00.C) tabs le_rfl C00.fin C00.words
theorem C00.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C00.X2 [0, 12, 16, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C00.sy2 C00.fc2 C00.sc2 (by decide +kernel)
theorem C00.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C00.X3 [0, 12, 16, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C00.sy3 C00.fc3 C00.sc3 (by decide +kernel)
theorem C01.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C01.X1 [0, 13, 14, 1] := Join.slack (C := C01.C) tabs le_rfl C01.fin C01.words
theorem C01.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C01.X2 [0, 13, 14, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C01.sy2 C01.fc2 C01.sc2 (by decide +kernel)
theorem C01.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C01.X3 [0, 13, 14, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C01.sy3 C01.fc3 C01.sc3 (by decide +kernel)
theorem C02.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C02.X1 [0, 14, 12, 2] := Join.slack (C := C02.C) tabs le_rfl C02.fin C02.words
theorem C02.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C02.X2 [0, 14, 12, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C02.sy2 C02.fc2 C02.sc2 (by decide +kernel)
theorem C02.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C02.X3 [0, 14, 12, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C02.sy3 C02.fc3 C02.sc3 (by decide +kernel)
theorem C03.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C03.X1 [0, 15, 10, 3] := Join.slack (C := C03.C) tabs le_rfl C03.fin C03.words
theorem C03.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C03.X2 [0, 15, 10, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C03.sy2 C03.fc2 C03.sc2 (by decide +kernel)
theorem C03.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C03.X3 [0, 15, 10, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C03.sy3 C03.fc3 C03.sc3 (by decide +kernel)
theorem C04.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C04.X1 [0, 16, 8, 4] := Join.slack (C := C04.C) tabs le_rfl C04.fin C04.words
theorem C04.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C04.X2 [0, 16, 8, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C04.sy2 C04.fc2 C04.sc2 (by decide +kernel)
theorem C04.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C04.X3 [0, 16, 8, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C04.sy3 C04.fc3 C04.sc3 (by decide +kernel)
theorem C05.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C05.X1 [0, 17, 6, 5] := Join.slack (C := C05.C) tabs le_rfl C05.fin C05.words
theorem C05.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C05.X2 [0, 17, 6, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C05.sy2 C05.fc2 C05.sc2 (by decide +kernel)
theorem C05.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C05.X3 [0, 17, 6, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C05.sy3 C05.fc3 C05.sc3 (by decide +kernel)
theorem C06.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C06.X1 [0, 18, 4, 6] := Join.slack (C := C06.C) tabs le_rfl C06.fin C06.words
theorem C06.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C06.X2 [0, 18, 4, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C06.sy2 C06.fc2 C06.sc2 (by decide +kernel)
theorem C06.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C06.X3 [0, 18, 4, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C06.sy3 C06.fc3 C06.sc3 (by decide +kernel)
theorem C09.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C09.X1 [1, 10, 17, 0] := Join.slack (C := C09.C) tabs le_rfl C09.fin C09.words
theorem C09.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C09.X2 [1, 10, 17, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C09.sy2 C09.fc2 C09.sc2 (by decide +kernel)
theorem C09.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C09.X3 [1, 10, 17, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C09.sy3 C09.fc3 C09.sc3 (by decide +kernel)
theorem C10.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C10.X1 [1, 11, 15, 1] := Join.slack (C := C10.C) tabs le_rfl C10.fin C10.words
theorem C10.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C10.X2 [1, 11, 15, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C10.sy2 C10.fc2 C10.sc2 (by decide +kernel)
theorem C10.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C10.X3 [1, 11, 15, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C10.sy3 C10.fc3 C10.sc3 (by decide +kernel)
theorem C11.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C11.X1 [1, 12, 13, 2] := Join.slack (C := C11.C) tabs le_rfl C11.fin C11.words
theorem C11.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C11.X2 [1, 12, 13, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C11.sy2 C11.fc2 C11.sc2 (by decide +kernel)
theorem C11.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C11.X3 [1, 12, 13, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C11.sy3 C11.fc3 C11.sc3 (by decide +kernel)
theorem C12.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C12.X1 [1, 13, 11, 3] := Join.slack (C := C12.C) tabs le_rfl C12.fin C12.words
theorem C12.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C12.X2 [1, 13, 11, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C12.sy2 C12.fc2 C12.sc2 (by decide +kernel)
theorem C12.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C12.X3 [1, 13, 11, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C12.sy3 C12.fc3 C12.sc3 (by decide +kernel)
theorem C13.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C13.X1 [1, 14, 9, 4] := Join.slack (C := C13.C) tabs le_rfl C13.fin C13.words
theorem C13.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C13.X2 [1, 14, 9, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C13.sy2 C13.fc2 C13.sc2 (by decide +kernel)
theorem C13.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C13.X3 [1, 14, 9, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C13.sy3 C13.fc3 C13.sc3 (by decide +kernel)
theorem C14.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C14.X1 [1, 15, 7, 5] := Join.slack (C := C14.C) tabs le_rfl C14.fin C14.words
theorem C14.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C14.X2 [1, 15, 7, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C14.sy2 C14.fc2 C14.sc2 (by decide +kernel)
theorem C14.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C14.X3 [1, 15, 7, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C14.sy3 C14.fc3 C14.sc3 (by decide +kernel)
theorem C15.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C15.X1 [1, 16, 5, 6] := Join.slack (C := C15.C) tabs le_rfl C15.fin C15.words
theorem C15.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C15.X2 [1, 16, 5, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C15.sy2 C15.fc2 C15.sc2 (by decide +kernel)
theorem C15.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C15.X3 [1, 16, 5, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C15.sy3 C15.fc3 C15.sc3 (by decide +kernel)
theorem C16.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C16.X1 [1, 17, 3, 7] := Join.slack (C := C16.C) tabs le_rfl C16.fin C16.words
theorem C16.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C16.X2 [1, 17, 3, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C16.sy2 C16.fc2 C16.sc2 (by decide +kernel)
theorem C16.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C16.X3 [1, 17, 3, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C16.sy3 C16.fc3 C16.sc3 (by decide +kernel)
theorem C18.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C18.X1 [2, 8, 18, 0] := Join.slack (C := C18.C) tabs le_rfl C18.fin C18.words
theorem C18.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C18.X2 [2, 8, 18, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C18.sy2 C18.fc2 C18.sc2 (by decide +kernel)
theorem C18.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C18.X3 [2, 8, 18, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C18.sy3 C18.fc3 C18.sc3 (by decide +kernel)
theorem C19.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C19.X1 [2, 9, 16, 1] := Join.slack (C := C19.C) tabs le_rfl C19.fin C19.words
theorem C19.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C19.X2 [2, 9, 16, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C19.sy2 C19.fc2 C19.sc2 (by decide +kernel)
theorem C19.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C19.X3 [2, 9, 16, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C19.sy3 C19.fc3 C19.sc3 (by decide +kernel)
theorem C20.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C20.X1 [2, 10, 14, 2] := Join.slack (C := C20.C) tabs le_rfl C20.fin C20.words
theorem C20.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C20.X2 [2, 10, 14, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C20.sy2 C20.fc2 C20.sc2 (by decide +kernel)
theorem C20.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C20.X3 [2, 10, 14, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C20.sy3 C20.fc3 C20.sc3 (by decide +kernel)
theorem C21.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C21.X1 [2, 11, 12, 3] := Join.slack (C := C21.C) tabs le_rfl C21.fin C21.words
theorem C21.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C21.X2 [2, 11, 12, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C21.sy2 C21.fc2 C21.sc2 (by decide +kernel)
theorem C21.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C21.X3 [2, 11, 12, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C21.sy3 C21.fc3 C21.sc3 (by decide +kernel)
theorem C22.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C22.X1 [2, 12, 10, 4] := Join.slack (C := C22.C) tabs le_rfl C22.fin C22.words
theorem C22.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C22.X2 [2, 12, 10, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C22.sy2 C22.fc2 C22.sc2 (by decide +kernel)
theorem C22.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C22.X3 [2, 12, 10, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C22.sy3 C22.fc3 C22.sc3 (by decide +kernel)
theorem C23.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C23.X1 [2, 13, 8, 5] := Join.slack (C := C23.C) tabs le_rfl C23.fin C23.words
theorem C23.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C23.X2 [2, 13, 8, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C23.sy2 C23.fc2 C23.sc2 (by decide +kernel)
theorem C23.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C23.X3 [2, 13, 8, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C23.sy3 C23.fc3 C23.sc3 (by decide +kernel)
theorem C24.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C24.X1 [2, 14, 6, 6] := Join.slack (C := C24.C) tabs le_rfl C24.fin C24.words
theorem C24.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C24.X2 [2, 14, 6, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C24.sy2 C24.fc2 C24.sc2 (by decide +kernel)
theorem C24.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C24.X3 [2, 14, 6, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C24.sy3 C24.fc3 C24.sc3 (by decide +kernel)
theorem C25.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C25.X1 [2, 15, 4, 7] := Join.slack (C := C25.C) tabs le_rfl C25.fin C25.words
theorem C25.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C25.X2 [2, 15, 4, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C25.sy2 C25.fc2 C25.sc2 (by decide +kernel)
theorem C25.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C25.X3 [2, 15, 4, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C25.sy3 C25.fc3 C25.sc3 (by decide +kernel)
theorem C28.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C28.X1 [3, 6, 19, 0] := Join.slack (C := C28.C) tabs le_rfl C28.fin C28.words
theorem C28.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C28.X2 [3, 6, 19, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C28.sy2 C28.fc2 C28.sc2 (by decide +kernel)
theorem C28.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C28.X3 [3, 6, 19, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C28.sy3 C28.fc3 C28.sc3 (by decide +kernel)
theorem C29.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C29.X1 [3, 7, 17, 1] := Join.slack (C := C29.C) tabs le_rfl C29.fin C29.words
theorem C29.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C29.X2 [3, 7, 17, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C29.sy2 C29.fc2 C29.sc2 (by decide +kernel)
theorem C29.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C29.X3 [3, 7, 17, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C29.sy3 C29.fc3 C29.sc3 (by decide +kernel)
theorem C30.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C30.X1 [3, 8, 15, 2] := Join.slack (C := C30.C) tabs le_rfl C30.fin C30.words
theorem C30.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C30.X2 [3, 8, 15, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C30.sy2 C30.fc2 C30.sc2 (by decide +kernel)
theorem C30.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C30.X3 [3, 8, 15, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C30.sy3 C30.fc3 C30.sc3 (by decide +kernel)
theorem C31.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C31.X1 [3, 9, 13, 3] := Join.slack (C := C31.C) tabs le_rfl C31.fin C31.words
theorem C31.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C31.X2 [3, 9, 13, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C31.sy2 C31.fc2 C31.sc2 (by decide +kernel)
theorem C31.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C31.X3 [3, 9, 13, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C31.sy3 C31.fc3 C31.sc3 (by decide +kernel)
theorem C32.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C32.X1 [3, 10, 11, 4] := Join.slack (C := C32.C) tabs le_rfl C32.fin C32.words
theorem C32.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C32.X2 [3, 10, 11, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C32.sy2 C32.fc2 C32.sc2 (by decide +kernel)
theorem C32.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C32.X3 [3, 10, 11, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C32.sy3 C32.fc3 C32.sc3 (by decide +kernel)
theorem C33.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C33.X1 [3, 11, 9, 5] := Join.slack (C := C33.C) tabs le_rfl C33.fin C33.words
theorem C33.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C33.X2 [3, 11, 9, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C33.sy2 C33.fc2 C33.sc2 (by decide +kernel)
theorem C33.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C33.X3 [3, 11, 9, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C33.sy3 C33.fc3 C33.sc3 (by decide +kernel)
theorem C34.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C34.X1 [3, 12, 7, 6] := Join.slack (C := C34.C) tabs le_rfl C34.fin C34.words
theorem C34.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C34.X2 [3, 12, 7, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C34.sy2 C34.fc2 C34.sc2 (by decide +kernel)
theorem C34.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C34.X3 [3, 12, 7, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C34.sy3 C34.fc3 C34.sc3 (by decide +kernel)
theorem C35.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C35.X1 [3, 13, 5, 7] := Join.slack (C := C35.C) tabs le_rfl C35.fin C35.words
theorem C35.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C35.X2 [3, 13, 5, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C35.sy2 C35.fc2 C35.sc2 (by decide +kernel)
theorem C35.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C35.X3 [3, 13, 5, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C35.sy3 C35.fc3 C35.sc3 (by decide +kernel)
theorem C38.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C38.X1 [4, 4, 20, 0] := Join.slack (C := C38.C) tabs le_rfl C38.fin C38.words
theorem C38.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C38.X2 [4, 4, 20, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C38.sy2 C38.fc2 C38.sc2 (by decide +kernel)
theorem C38.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C38.X3 [4, 4, 20, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C38.sy3 C38.fc3 C38.sc3 (by decide +kernel)
theorem C39.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C39.X1 [4, 5, 18, 1] := Join.slack (C := C39.C) tabs le_rfl C39.fin C39.words
theorem C39.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C39.X2 [4, 5, 18, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C39.sy2 C39.fc2 C39.sc2 (by decide +kernel)
theorem C39.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C39.X3 [4, 5, 18, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C39.sy3 C39.fc3 C39.sc3 (by decide +kernel)
theorem C40.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C40.X1 [4, 6, 16, 2] := Join.slack (C := C40.C) tabs le_rfl C40.fin C40.words
theorem C40.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C40.X2 [4, 6, 16, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C40.sy2 C40.fc2 C40.sc2 (by decide +kernel)
theorem C40.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C40.X3 [4, 6, 16, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C40.sy3 C40.fc3 C40.sc3 (by decide +kernel)
theorem C41.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C41.X1 [4, 7, 14, 3] := Join.slack (C := C41.C) tabs le_rfl C41.fin C41.words
theorem C41.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C41.X2 [4, 7, 14, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C41.sy2 C41.fc2 C41.sc2 (by decide +kernel)
theorem C41.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C41.X3 [4, 7, 14, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C41.sy3 C41.fc3 C41.sc3 (by decide +kernel)
theorem C42.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C42.X1 [4, 8, 12, 4] := Join.slack (C := C42.C) tabs le_rfl C42.fin C42.words
theorem C42.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C42.X2 [4, 8, 12, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C42.sy2 C42.fc2 C42.sc2 (by decide +kernel)
theorem C42.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C42.X3 [4, 8, 12, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C42.sy3 C42.fc3 C42.sc3 (by decide +kernel)
theorem C43.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C43.X1 [4, 9, 10, 5] := Join.slack (C := C43.C) tabs le_rfl C43.fin C43.words
theorem C43.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C43.X2 [4, 9, 10, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C43.sy2 C43.fc2 C43.sc2 (by decide +kernel)
theorem C43.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C43.X3 [4, 9, 10, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C43.sy3 C43.fc3 C43.sc3 (by decide +kernel)
theorem C44.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C44.X1 [4, 10, 8, 6] := Join.slack (C := C44.C) tabs le_rfl C44.fin C44.words
theorem C44.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C44.X2 [4, 10, 8, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C44.sy2 C44.fc2 C44.sc2 (by decide +kernel)
theorem C44.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C44.X3 [4, 10, 8, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C44.sy3 C44.fc3 C44.sc3 (by decide +kernel)
theorem C45.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C45.X1 [4, 11, 6, 7] := Join.slack (C := C45.C) tabs le_rfl C45.fin C45.words
theorem C45.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C45.X2 [4, 11, 6, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C45.sy2 C45.fc2 C45.sc2 (by decide +kernel)
theorem C45.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C45.X3 [4, 11, 6, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C45.sy3 C45.fc3 C45.sc3 (by decide +kernel)
theorem C49.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C49.X1 [5, 2, 21, 0] := Join.slack (C := C49.C) tabs le_rfl C49.fin C49.words
theorem C49.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C49.X2 [5, 2, 21, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C49.sy2 C49.fc2 C49.sc2 (by decide +kernel)
theorem C49.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C49.X3 [5, 2, 21, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C49.sy3 C49.fc3 C49.sc3 (by decide +kernel)
theorem C50.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C50.X1 [5, 3, 19, 1] := Join.slack (C := C50.C) tabs le_rfl C50.fin C50.words
theorem C50.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C50.X2 [5, 3, 19, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C50.sy2 C50.fc2 C50.sc2 (by decide +kernel)
theorem C50.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C50.X3 [5, 3, 19, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C50.sy3 C50.fc3 C50.sc3 (by decide +kernel)
theorem C51.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C51.X1 [5, 4, 17, 2] := Join.slack (C := C51.C) tabs le_rfl C51.fin C51.words
theorem C51.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C51.X2 [5, 4, 17, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C51.sy2 C51.fc2 C51.sc2 (by decide +kernel)
theorem C51.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C51.X3 [5, 4, 17, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C51.sy3 C51.fc3 C51.sc3 (by decide +kernel)
theorem C52.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C52.X1 [5, 5, 15, 3] := Join.slack (C := C52.C) tabs le_rfl C52.fin C52.words
theorem C52.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C52.X2 [5, 5, 15, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C52.sy2 C52.fc2 C52.sc2 (by decide +kernel)
theorem C52.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C52.X3 [5, 5, 15, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C52.sy3 C52.fc3 C52.sc3 (by decide +kernel)
theorem C53.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C53.X1 [5, 6, 13, 4] := Join.slack (C := C53.C) tabs le_rfl C53.fin C53.words
theorem C53.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C53.X2 [5, 6, 13, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C53.sy2 C53.fc2 C53.sc2 (by decide +kernel)
theorem C53.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C53.X3 [5, 6, 13, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C53.sy3 C53.fc3 C53.sc3 (by decide +kernel)
theorem C54.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C54.X1 [5, 7, 11, 5] := Join.slack (C := C54.C) tabs le_rfl C54.fin C54.words
theorem C54.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C54.X2 [5, 7, 11, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C54.sy2 C54.fc2 C54.sc2 (by decide +kernel)
theorem C54.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C54.X3 [5, 7, 11, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C54.sy3 C54.fc3 C54.sc3 (by decide +kernel)
theorem C55.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C55.X1 [5, 8, 9, 6] := Join.slack (C := C55.C) tabs le_rfl C55.fin C55.words
theorem C55.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C55.X2 [5, 8, 9, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C55.sy2 C55.fc2 C55.sc2 (by decide +kernel)
theorem C55.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C55.X3 [5, 8, 9, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C55.sy3 C55.fc3 C55.sc3 (by decide +kernel)
theorem C56.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C56.X1 [5, 9, 7, 7] := Join.slack (C := C56.C) tabs le_rfl C56.fin C56.words
theorem C56.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C56.X2 [5, 9, 7, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C56.sy2 C56.fc2 C56.sc2 (by decide +kernel)
theorem C56.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C56.X3 [5, 9, 7, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C56.sy3 C56.fc3 C56.sc3 (by decide +kernel)
theorem C62.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C62.X1 [6, 2, 18, 2] := Join.slack (C := C62.C) tabs le_rfl C62.fin C62.words
theorem C62.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C62.X2 [6, 2, 18, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C62.sy2 C62.fc2 C62.sc2 (by decide +kernel)
theorem C62.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C62.X3 [6, 2, 18, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C62.sy3 C62.fc3 C62.sc3 (by decide +kernel)
theorem C63.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C63.X1 [6, 3, 16, 3] := Join.slack (C := C63.C) tabs le_rfl C63.fin C63.words
theorem C63.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C63.X2 [6, 3, 16, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C63.sy2 C63.fc2 C63.sc2 (by decide +kernel)
theorem C63.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C63.X3 [6, 3, 16, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C63.sy3 C63.fc3 C63.sc3 (by decide +kernel)
theorem C64.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C64.X1 [6, 4, 14, 4] := Join.slack (C := C64.C) tabs le_rfl C64.fin C64.words
theorem C64.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C64.X2 [6, 4, 14, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C64.sy2 C64.fc2 C64.sc2 (by decide +kernel)
theorem C64.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C64.X3 [6, 4, 14, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C64.sy3 C64.fc3 C64.sc3 (by decide +kernel)
theorem C65.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C65.X1 [6, 5, 12, 5] := Join.slack (C := C65.C) tabs le_rfl C65.fin C65.words
theorem C65.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C65.X2 [6, 5, 12, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C65.sy2 C65.fc2 C65.sc2 (by decide +kernel)
theorem C65.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C65.X3 [6, 5, 12, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C65.sy3 C65.fc3 C65.sc3 (by decide +kernel)
theorem C66.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C66.X1 [6, 6, 10, 6] := Join.slack (C := C66.C) tabs le_rfl C66.fin C66.words
theorem C66.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C66.X2 [6, 6, 10, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C66.sy2 C66.fc2 C66.sc2 (by decide +kernel)
theorem C66.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C66.X3 [6, 6, 10, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C66.sy3 C66.fc3 C66.sc3 (by decide +kernel)
theorem C67.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C67.X1 [6, 7, 8, 7] := Join.slack (C := C67.C) tabs le_rfl C67.fin C67.words
theorem C67.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C67.X2 [6, 7, 8, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C67.sy2 C67.fc2 C67.sc2 (by decide +kernel)
theorem C67.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C67.X3 [6, 7, 8, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C67.sy3 C67.fc3 C67.sc3 (by decide +kernel)
theorem C74.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C74.X1 [7, 2, 15, 4] := Join.slack (C := C74.C) tabs le_rfl C74.fin C74.words
theorem C74.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C74.X2 [7, 2, 15, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C74.sy2 C74.fc2 C74.sc2 (by decide +kernel)
theorem C74.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C74.X3 [7, 2, 15, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C74.sy3 C74.fc3 C74.sc3 (by decide +kernel)
theorem C75.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C75.X1 [7, 3, 13, 5] := Join.slack (C := C75.C) tabs le_rfl C75.fin C75.words
theorem C75.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C75.X2 [7, 3, 13, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C75.sy2 C75.fc2 C75.sc2 (by decide +kernel)
theorem C75.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C75.X3 [7, 3, 13, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C75.sy3 C75.fc3 C75.sc3 (by decide +kernel)
theorem C76.s1 : StarsP (Tammes.Star.Geo (nv := 28) c0) C76.X1 [7, 4, 11, 6] := Join.slack (C := C76.C) tabs le_rfl C76.fin C76.words
theorem C76.s2 : StarsP (Tammes.Star.Geo (nv := 28) c0) C76.X2 [7, 4, 11, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C76.sy2 C76.fc2 C76.sc2 (by decide +kernel)
theorem C76.s3 : StarsP (Tammes.Star.Geo (nv := 28) c0) C76.X3 [7, 4, 11, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C76.sy3 C76.fc3 C76.sc3 (by decide +kernel)
end StarJ

/-- the classes that are searched -/
def searched : List (List ℕ) := [[0, 12, 16, 0], [0, 13, 14, 1], [0, 14, 12, 2], [0, 15, 10, 3], [0, 16, 8, 4], [0, 17, 6, 5], [0, 18, 4, 6], [1, 10, 17, 0], [1, 11, 15, 1], [1, 12, 13, 2], [1, 13, 11, 3], [1, 14, 9, 4], [1, 15, 7, 5], [1, 16, 5, 6], [1, 17, 3, 7], [2, 8, 18, 0], [2, 9, 16, 1], [2, 10, 14, 2], [2, 11, 12, 3], [2, 12, 10, 4], [2, 13, 8, 5], [2, 14, 6, 6], [2, 15, 4, 7], [3, 6, 19, 0], [3, 7, 17, 1], [3, 8, 15, 2], [3, 9, 13, 3], [3, 10, 11, 4], [3, 11, 9, 5], [3, 12, 7, 6], [3, 13, 5, 7], [4, 4, 20, 0], [4, 5, 18, 1], [4, 6, 16, 2], [4, 7, 14, 3], [4, 8, 12, 4], [4, 9, 10, 5], [4, 10, 8, 6], [4, 11, 6, 7], [5, 2, 21, 0], [5, 3, 19, 1], [5, 4, 17, 2], [5, 5, 15, 3], [5, 6, 13, 4], [5, 7, 11, 5], [5, 8, 9, 6], [5, 9, 7, 7], [6, 2, 18, 2], [6, 3, 16, 3], [6, 4, 14, 4], [6, 5, 12, 5], [6, 6, 10, 6], [6, 7, 8, 7], [7, 2, 15, 4], [7, 3, 13, 5], [7, 4, 11, 6]]
/-- the classes that the prices of the stars exclude -/
def rest : List (List ℕ) := [[0, 19, 2, 7], [0, 20, 0, 8], [1, 18, 1, 8], [2, 16, 2, 8], [2, 17, 0, 9], [3, 14, 3, 8], [3, 15, 1, 9], [4, 12, 4, 8], [4, 13, 2, 9], [4, 14, 0, 10], [5, 10, 5, 8], [5, 11, 3, 9], [5, 12, 1, 10], [6, 0, 22, 0], [6, 1, 20, 1], [6, 8, 6, 8], [6, 9, 4, 9], [6, 10, 2, 10], [6, 11, 0, 11], [7, 0, 19, 2], [7, 1, 17, 3], [7, 5, 9, 7], [7, 6, 7, 8], [7, 7, 5, 9], [7, 8, 3, 10], [7, 9, 1, 11], [8, 0, 16, 4], [8, 1, 14, 5], [8, 2, 12, 6], [8, 3, 10, 7], [8, 4, 8, 8], [8, 5, 6, 9], [8, 6, 4, 10], [8, 7, 2, 11], [8, 8, 0, 12], [9, 0, 13, 6], [9, 1, 11, 7], [9, 2, 9, 8], [9, 3, 7, 9], [9, 4, 5, 10], [9, 5, 3, 11], [9, 6, 1, 12], [10, 0, 10, 8], [10, 1, 8, 9], [10, 2, 6, 10], [10, 3, 4, 11], [10, 4, 2, 12], [10, 5, 0, 13], [11, 0, 7, 10], [11, 1, 5, 11], [11, 2, 3, 12], [11, 3, 1, 13], [12, 0, 4, 12], [12, 1, 2, 13], [12, 2, 0, 14], [13, 0, 1, 14]]

theorem classes_all : ∀ a b c d, a + b + c + d = 28 → 2 * a + b = 12 + d → [a, b, c, d] ∈ searched ++ rest := by
  intro a b c d h1 h2
  have ha : a ≤ 13 := by omega
  have hd : d ≤ 14 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 28 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide

/-- the prices of the stars exclude the other classes -/
theorem none : ∀ N ∈ rest, ∀ T : Atlas 28, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Tammes.Star.Geo c0 T → False := by
  intro N hN T r reg n G
  simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Join.none (C := StarJ.C07.C) StarJ.tabs le_rfl StarJ.C07.fin rfl StarJ.C07.words r reg n G
  · exact Join.none (C := StarJ.C08.C) StarJ.tabs le_rfl StarJ.C08.fin rfl StarJ.C08.words r reg n G
  · exact Join.none (C := StarJ.C17.C) StarJ.tabs le_rfl StarJ.C17.fin rfl StarJ.C17.words r reg n G
  · exact Join.none (C := StarJ.C26.C) StarJ.tabs le_rfl StarJ.C26.fin rfl StarJ.C26.words r reg n G
  · exact Join.none (C := StarJ.C27.C) StarJ.tabs le_rfl StarJ.C27.fin rfl StarJ.C27.words r reg n G
  · exact Join.none (C := StarJ.C36.C) StarJ.tabs le_rfl StarJ.C36.fin rfl StarJ.C36.words r reg n G
  · exact Join.none (C := StarJ.C37.C) StarJ.tabs le_rfl StarJ.C37.fin rfl StarJ.C37.words r reg n G
  · exact Join.none (C := StarJ.C46.C) StarJ.tabs le_rfl StarJ.C46.fin rfl StarJ.C46.words r reg n G
  · exact Join.none (C := StarJ.C47.C) StarJ.tabs le_rfl StarJ.C47.fin rfl StarJ.C47.words r reg n G
  · exact Join.none (C := StarJ.C48.C) StarJ.tabs le_rfl StarJ.C48.fin rfl StarJ.C48.words r reg n G
  · exact Join.none (C := StarJ.C57.C) StarJ.tabs le_rfl StarJ.C57.fin rfl StarJ.C57.words r reg n G
  · exact Join.none (C := StarJ.C58.C) StarJ.tabs le_rfl StarJ.C58.fin rfl StarJ.C58.words r reg n G
  · exact Join.none (C := StarJ.C59.C) StarJ.tabs le_rfl StarJ.C59.fin rfl StarJ.C59.words r reg n G
  · exact Join.none (C := StarJ.C60.C) StarJ.tabs le_rfl StarJ.C60.fin rfl StarJ.C60.words r reg n G
  · exact Join.none (C := StarJ.C61.C) StarJ.tabs le_rfl StarJ.C61.fin rfl StarJ.C61.words r reg n G
  · exact Join.none (C := StarJ.C68.C) StarJ.tabs le_rfl StarJ.C68.fin rfl StarJ.C68.words r reg n G
  · exact Join.none (C := StarJ.C69.C) StarJ.tabs le_rfl StarJ.C69.fin rfl StarJ.C69.words r reg n G
  · exact Join.none (C := StarJ.C70.C) StarJ.tabs le_rfl StarJ.C70.fin rfl StarJ.C70.words r reg n G
  · exact Join.none (C := StarJ.C71.C) StarJ.tabs le_rfl StarJ.C71.fin rfl StarJ.C71.words r reg n G
  · exact Join.none (C := StarJ.C72.C) StarJ.tabs le_rfl StarJ.C72.fin rfl StarJ.C72.words r reg n G
  · exact Join.none (C := StarJ.C73.C) StarJ.tabs le_rfl StarJ.C73.fin rfl StarJ.C73.words r reg n G
  · exact Join.none (C := StarJ.C77.C) StarJ.tabs le_rfl StarJ.C77.fin rfl StarJ.C77.words r reg n G
  · exact Join.none (C := StarJ.C78.C) StarJ.tabs le_rfl StarJ.C78.fin rfl StarJ.C78.words r reg n G
  · exact Join.none (C := StarJ.C79.C) StarJ.tabs le_rfl StarJ.C79.fin rfl StarJ.C79.words r reg n G
  · exact Join.none (C := StarJ.C80.C) StarJ.tabs le_rfl StarJ.C80.fin rfl StarJ.C80.words r reg n G
  · exact Join.none (C := StarJ.C81.C) StarJ.tabs le_rfl StarJ.C81.fin rfl StarJ.C81.words r reg n G
  · exact Join.none (C := StarJ.C82.C) StarJ.tabs le_rfl StarJ.C82.fin rfl StarJ.C82.words r reg n G
  · exact Join.none (C := StarJ.C83.C) StarJ.tabs le_rfl StarJ.C83.fin rfl StarJ.C83.words r reg n G
  · exact Join.none (C := StarJ.C84.C) StarJ.tabs le_rfl StarJ.C84.fin rfl StarJ.C84.words r reg n G
  · exact Join.none (C := StarJ.C85.C) StarJ.tabs le_rfl StarJ.C85.fin rfl StarJ.C85.words r reg n G
  · exact Join.none (C := StarJ.C86.C) StarJ.tabs le_rfl StarJ.C86.fin rfl StarJ.C86.words r reg n G
  · exact Join.none (C := StarJ.C87.C) StarJ.tabs le_rfl StarJ.C87.fin rfl StarJ.C87.words r reg n G
  · exact Join.none (C := StarJ.C88.C) StarJ.tabs le_rfl StarJ.C88.fin rfl StarJ.C88.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 359247243) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 73948229) (by decide +kernel) reg n G
  · exact Join.none (C := StarJ.C91.C) StarJ.tabs le_rfl StarJ.C91.fin rfl StarJ.C91.words r reg n G
  · exact Join.none (C := StarJ.C92.C) StarJ.tabs le_rfl StarJ.C92.fin rfl StarJ.C92.words r reg n G
  · exact Join.none (C := StarJ.C93.C) StarJ.tabs le_rfl StarJ.C93.fin rfl StarJ.C93.words r reg n G
  · exact Join.none (C := StarJ.C94.C) StarJ.tabs le_rfl StarJ.C94.fin rfl StarJ.C94.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 463786329) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 178487314) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Join.none (C := StarJ.C98.C) StarJ.tabs le_rfl StarJ.C98.fin rfl StarJ.C98.words r reg n G
  · exact Join.none (C := StarJ.C99.C) StarJ.tabs le_rfl StarJ.C99.fin rfl StarJ.C99.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 283026400) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 102266470) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G

end N28
end
