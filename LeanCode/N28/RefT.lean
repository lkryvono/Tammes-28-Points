import N28.FinT
import N28.R5

/-! # The triangulation of the best configuration (map 5): every configuration with it agrees with the reference (worker F, written by work/F/n28/ref28.py) -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one theorem after the other: a kernel evaluation needs up to 2 GB
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace N28
open Tammes Tammes.CertK Tammes.Gen
/-- the triangulation of the reference as a number -/
def refF : ℕ := 5307615621213409927990326369759124980589331817499566359246355214070780961231369457235787024618437982522118013002381069689610730196692198664732803901227967833810345408401411492524053744656097750501159111644071104663040237575453463823488
theorem refF_eq : triples 28 refF = faces := by decide +kernel
/-- **every configuration with the triangulation of the reference and products up to the best value agrees with the reference** -/
theorem ref : Good28 faces := Good28.of_ref (F := R5.M.F) (p := 445691989635586024665454063346237235563611) (q := 25368619527264810536401070895996313076837) (s := 0) R5.good refF_eq (by decide +kernel)
end N28
end
#print axioms N28.ref
