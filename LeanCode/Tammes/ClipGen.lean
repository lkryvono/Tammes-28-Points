module
public import Tammes.RangeGen
public import Tammes.RangeK
public meta import Tammes.RangePlan

/-! Gather the three columns of neighbouring intervals on exactly the same
positions as the earlier restrictions. Reuse the other columns by name. -/
public meta section
namespace Tammes.CertK.Range
open Lean Elab Command
open Blk (Sd Bk)
open Blk.Lite (natVal decl)

elab "extra_lite " source:ident prior:ident blocks:num : command => do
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
        if t%8 == 7 then
          sums := sums.set! t (sums[t]! ||| (gather m r a[t]! <<< (36*off)))
      off := off + m % 68719476735
    let mut sides := #[]
    for v in [0:3] do
      let mut cols := #[]
      for c in [0:8] do
        let t := Name.mkSimple s!"t{p}_{v}_{c}"
        if c == 7 then
          decl t (mkConst ``Nat) (mkRawNatLit sums[8*v+c]!)
          cols := cols.push (mkConst (ns ++ t))
        else
          cols := cols.push (mkConst (prior.getId ++ t))
      let d := Name.mkSimple s!"s{p}_{v}"
      decl d (mkConst ``Sd) (mkAppN (mkConst ``Sd.mk) cols)
      sides := sides.push (mkConst (ns ++ d))
    let o := ((1 <<< (36*off)) - 1) / 68719476735
    let a := Name.mkSimple s!"o{p}"; let b := Name.mkSimple s!"h{p}"
    decl a (mkConst ``Nat) (mkRawNatLit o)
    decl b (mkConst ``Nat) (mkRawNatLit (o <<< 35))
    decl (Name.mkSimple s!"k{p}") (mkConst ``Bk) (mkAppN (mkConst ``Bk.mk)
      (sides ++ #[mkConst (ns ++ a), mkConst (ns ++ b), mkRawNatLit (34359869440 * o)]))
    lanes := lanes + off
  logInfo m!"27 ranges from {n} blocks, {lanes} lanes"

end Tammes.CertK.Range
end
