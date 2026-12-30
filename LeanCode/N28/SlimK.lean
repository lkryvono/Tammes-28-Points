import N28.StarJ.Val
import N28.CG16K
import N28.CG32K
import N28.SlimA16
import N28.SlimA32
import Tammes.SlimPcutK
import Tammes.SlimAinst

/-! # The test of the cuts of 28 points: the fast checks PACK, ANGLE and JOINT (worker A), Init only

Kinds of a cut (first number of the list): 9: PACK without a list of faces `[9, r, RW, m, z]`; 0: PACK with the list of the faces; 1, 2: ANGLE with 16 and 32 levels; 3, 4: JOINT with 16 and 32 levels.
Soundness: N28/SlimCut.lean. -/

noncomputable section
namespace N28.Cut
open Tammes.Big.C

/-- the constants of JOINT for the table `N28.StarJ.F` -/
abbrev Jc : Jn.Jc := ⟨100, 1000, 80, 220115760, 8367578416⟩
abbrev KS0 : List Nat → Nat → Bool :=
  cutSkF (Slim16.angleF CG16.G) (Slim32.angleF CG32.G) (Slim16.jointF StarJ.VF Jc CG16.G) (Slim32.jointF StarJ.VF Jc CG32.G) StarJ.VF 28 Jc.B
/-- the test of a cut -/
abbrev KP0 : List Nat → Nat → Bool := cutPl StarJ.VF Jc.B KS0

end N28.Cut
end
