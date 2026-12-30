import N28.SymT
import Tammes.PackCl

/-! # A part of a large tree of boxes: `pack_sub` (worker F)

`pack_sub "s3" N28.Tr "R0P0012" "17" "R0P0012 R0P0040 …" "R0P0099 4 …"` is `pack_tree` (Tammes/PackCl.lean) for the part of the tree below the box `b17` of the packet `R0P0012`: it proves `s3 : In N28.Tr.R0P0099.b4 → … → In N28.Tr.R0P0012.b17` from the packets in the list;
the boxes in the last string are the parts of the tree that other modules prove.
Beginnings that the part does not need are left out. So a closing module with tens of thousands of beginnings can be divided. The program only writes terms; the kernel checks every theorem. -/

open Lean Elab Command
namespace Tammes.CertK.Pack.Text

elab "pack_sub " s:str D:ident r:str i0:str t:str h:str : command => do
  let ns ← getCurrNamespace; let env ← getEnv; let In := mkConst (ns ++ `In); let pt := mkConst (ns ++ `pt)
  let names := (t.getString.splitOn " ").filter (!·.isEmpty)
  let mut beg : Std.HashMap Nat (Name × Expr × Array Expr) := {}
  for p in names do
    let q := D.getId ++ p.toName; let mut i := 0
    while env.contains (nm q "b" i) do
      if let some z := env.find? (nm q "z" i) then
        let mut T := z.type.bindingBody!.bindingBody!; let mut L := #[]
        while T.isForall do
          L := L.push T.bindingDomain!.appArg!
          T := T.bindingBody!
        let k ← boxNum env T.appArg!
        if beg.contains k then throwError "{q}: a box begins twice"
        beg := beg.insert k (nm q "z" i, T.appArg!, L)
      i := i + 1
  -- the boxes that are assumed: hypothesis number j is the variable m - 1 - j
  let hs := ((h.getString.splitOn " ").filter (!·.isEmpty)).toArray; let m := hs.size / 2; let mut hb : Array Expr := #[]; let mut hk : Std.HashMap Nat Nat := {}
  for j in [0:m] do
    let b := mkConst (nm (D.getId ++ hs[2 * j]!.toName) "b" hs[2 * j + 1]!.toNat!); hb := hb.push b; hk := hk.insert (← boxNum env b) j
  let all := fun (e : Expr) => hb.foldr (fun b e => Expr.forallE `h (.app In b) e .default) e
  let lam := fun (e : Expr) => hb.foldr (fun b e => Expr.lam `h (.app In b) e .default) e
  let vars := (Array.range m).map fun j => mkBVar (m - 1 - j)
  let k0 ← boxNum env (mkConst (nm (D.getId ++ r.getString.toName) "b" i0.getString.toNat!))
  let mut proof : Std.HashMap Nat Expr := {}; let mut stack := [k0]; let mut busy : Std.HashSet Nat := {}; let mut c := 0
  while !stack.isEmpty do
    let k := stack.head!
    if proof.contains k then stack := stack.tail!; continue
    let some (z, b, L) := beg[k]? | throwError "an open box is not the beginning of a packet"
    let mut args := #[]; let mut wait := []
    for y in L do
      let j ← boxNum env y
      if let some i := hk[j]? then args := args.push vars[i]!; continue
      match proof[j]? with
      | some p => args := args.push p
      | none => wait := j :: wait
    if wait.isEmpty then
      let n := nm (ns ++ s.getString.toName) "y" c; c := c + 1
      liftCoreM <| addDecl <| .thmDecl { name := n, levelParams := [], type := all (.app In b), value := lam (mkAppN (mkApp2 (mkConst z) In pt) args) }
      proof := proof.insert k (mkAppN (mkConst n) vars); stack := stack.tail!
    else
      if busy.contains k then throwError "{z}: an open box is not the beginning of a packet, or the packets go in a circle"
      busy := busy.insert k; stack := wait ++ stack
  liftCoreM <| addDecl <| .thmDecl { name := ns ++ s.getString.toName, levelParams := [], type := all (.app In (beg[k0]!).2.1), value := lam proof[k0]! }

end Tammes.CertK.Pack.Text
