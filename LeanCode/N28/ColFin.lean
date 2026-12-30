import Tammes.ColBulkJ
import Tammes.SlimInst
import N28.StarJ.Fees

/-! # The colour test with all faces at once for 28 points (Init only)

`newF` is the test of Tammes/ColBulkK.lean for 28 vertices and 52 faces with the prices `StarJ.Q2`, written out for the kernel; `newF_eq`: nothing has changed. `J28 old`: the test of the finished states, the data `[C, F]` for the
new test, longer data for the test `old`. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
namespace N28.Fin
open Tammes.ColB Tammes.WriteOut
open Tammes.Big.C (force fo fo_eq)
/-- minus the weights of the four degrees for the prices of the colours -/
def VN : Nat := 0xbe10fcb0b8918dc0a48a797090e7ed2
eval_lits K := ct 28 52
theorem K_eq : K = ct 28 52 := by by_kernel_rfl
-- the table of the prices after 4096 zeros
eval_lits R := Nat.shiftLeft N28.StarJ.Q2 131072
theorem R_eq : R = Nat.shiftLeft N28.StarJ.Q2 131072 := by decide +kernel
unroll j1 := colB K 28 52 R 151944914 20588741 41589258 351243933 366067827 using [R => R, force => force]
abstract_const j2 := j1 for force
unroll newF := colB K 28 52 R 151944914 20588741 41589258 351243933 366067827 using [R => R]
theorem e1 : j2 @force = colB K 28 52 R 151944914 20588741 41589258 351243933 366067827 := by by_kernel_rfl
theorem e2 : newF = j2 @fo := by by_kernel_rfl
theorem newF_eq : newF = colB (ct 28 52) 28 52 R 151944914 20588741 41589258 351243933 366067827 := by rw [e2, ← fo_eq, e1, ← K_eq]
/-- the test of the finished states -/
abbrev J28 (old : List Nat → Nat → Bool) : List Nat → Nat → Bool := JC newF old
end N28.Fin
