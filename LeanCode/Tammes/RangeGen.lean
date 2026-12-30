module
public import Tammes.MainBlkTab
public import Tammes.RangeK
public meta import Tammes.RangePlan

/-! Generate one smaller table for each choice of the three intervals. The
kernel verifies all columns from the previously checked blocks. -/
public meta section
namespace Tammes.CertK.Range
open Lean Elab Command
open Blk (Sd Bk)
open Blk.Lite (natVal decl)

def fieldCode : Nat → Nat
| 0 => 2514944
| 1 => 12582912
| _ => 12583526

def readNum (env : Environment) (z : Name) (s : String) : CommandElabM Nat := do
  let some v := natVal env (mkConst (z ++ Name.mkSimple s)) | throwError "missing column {z}.{s}"
  return v

def gather (m : Nat) (r : List (Nat × Nat)) (x : Nat) : Nat :=
  r.foldl (fun y (s,b) =>
    let z := y &&& ((b * 68719476735) <<< (36*s))
    (y ^^^ z) ||| (z >>> (36*s))) (x &&& (m*68719476735))

elab "range_lite " source:ident blocks:num : command => do
  let n := blocks.getNat
  let env ← getEnv
  let ns ← getCurrNamespace
  let src := source.getId
  let mut vals : Array (Array Nat) := #[]
  let mut units := #[]
  for i in [0:n] do
    units := units.push (← readNum env src s!"o{i}")
    let mut cols := #[]
    for v in [0:3] do
      for c in [0:8] do cols := cols.push (← readNum env src s!"t{i}_{v}_{c}")
    vals := vals.push cols
  let mut lanes := 0
  for p in [0:27] do
    let fs := #[fieldCode (p/9), fieldCode (p/3%3), fieldCode (p%3)]
    let mut off := 0
    let mut sums := Array.replicate 24 0
    for i in [0:n] do
      let u := units[i]!
      let a := vals[i]!
      let mut z := 34359869440 * u
      for v in [0:3] do
        let f := fs[v]!
        if f != 12582912 then
          let c := 131072 - f%4096 + 262144 * (126977 + f/4096)
          z := z &&& (a[8*v+7]! + c * u)
      let m := ((z &&& (z <<< 18)) >>> 35) &&& u
      let r := plan u m
      for t in [0:24] do
        if t%8 != 7 then
          sums := sums.set! t (sums[t]! ||| (gather m r a[t]! <<< (36*off)))
      off := off + m % 68719476735
    let mut sides := #[]
    for v in [0:3] do
      let mut cols := #[]
      for c in [0:8] do
        let t := Name.mkSimple s!"t{p}_{v}_{c}"
        decl t (mkConst ``Nat) (mkRawNatLit sums[8*v+c]!)
        cols := cols.push (mkConst (ns ++ t))
      let d := Name.mkSimple s!"s{p}_{v}"
      decl d (mkConst ``Sd) (mkAppN (mkConst ``Sd.mk) cols)
      sides := sides.push (mkConst (ns ++ d))
    let o := ((1 <<< (36*off)) - 1) / 68719476735
    let a := Name.mkSimple s!"o{p}"; let b := Name.mkSimple s!"h{p}"
    decl a (mkConst ``Nat) (mkRawNatLit o)
    decl b (mkConst ``Nat) (mkRawNatLit (o <<< 35))
    decl (Name.mkSimple s!"k{p}") (mkConst ``Bk) (mkAppN (mkConst ``Bk.mk)
      (sides ++ #[mkConst (ns ++ a), mkConst (ns ++ b), mkRawNatLit 0]))
    lanes := lanes + off
  logInfo m!"27 ranges from {n} blocks, {lanes} lanes"

end Tammes.CertK.Range
end
