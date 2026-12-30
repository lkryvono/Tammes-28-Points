import N28.PackSub

/-! # Packets of one tree with two sets of tables: `pack_tree2`, `pack_sub2` (worker F)

The same as `pack_tree` (Tammes/PackCl.lean) and `pack_sub` (N28/PackSub.lean), for packets that rest on `M.Pt` and packets that rest on `M2.Pt` (the same test with tables of larger blocks): the step of a packet is `pt` or `pt2`, as its theorem says.
The program only writes terms; the kernel checks every theorem. -/

open Lean Elab Command
namespace Tammes.CertK.Pack.Text

/-- the proof of the step that the theorem `z : ∀ In, Step Pt In → …` of a packet needs: `pt2` for `M2.Pt`, `pt` otherwise -/
def stepOf (ns : Name) (env : Environment) (z : Name) : Expr :=
  match ((env.find? z).map fun c => c.type : Option Expr) with
  | some (.forallE _ _ (.forallE _ (.app (.app _ (.const (.str (.str _ m) _) _)) _) _ _) _) => mkConst (ns ++ if m == "M2" then `pt2 else `pt)
  | _ => mkConst (ns ++ `pt)

elab "pack_tree2 " s:str D:ident t:str : command => do
  let ns ← getCurrNamespace; let env ← getEnv; let In := mkConst (ns ++ `In); let pt := fun (z : Name) => stepOf ns env z
  let names := (t.getString.splitOn " ").filter (!·.isEmpty)
  -- the beginnings of the packets: number of the box, theorem, open boxes
  let mut beg : Std.HashMap Nat (Name × Expr × Array Expr) := {}; let mut order : Array Nat := #[]
  for p in names do
    let q := D.getId ++ p.toName; let mut i := 0; let mut any := false
    while env.contains (nm q "b" i) do
      if let some z := env.find? (nm q "z" i) then
        let mut T := z.type.bindingBody!.bindingBody!; let mut L := #[]
        while T.isForall do
          L := L.push T.bindingDomain!.appArg!
          T := T.bindingBody!
        let k ← boxNum env T.appArg!
        if beg.contains k then throwError "{q}: a box begins twice"
        beg := beg.insert k (nm q "z" i, T.appArg!, L); order := order.push k; any := true
      i := i + 1
    unless any do throwError "{q} has no beginning"
  -- the packets in an order in which the open boxes come first
  let mut proof : Std.HashMap Nat Expr := {}; let mut stack := [order[0]!]; let mut busy : Std.HashSet Nat := {}; let mut c := 0
  while !stack.isEmpty do
    let k := stack.head!
    if proof.contains k then stack := stack.tail!; continue
    let some (z, b, L) := beg[k]? | throwError "an open box is not the beginning of a packet"
    let mut args := #[]; let mut wait := []
    for y in L do
      let j ← boxNum env y
      match proof[j]? with
      | some p => args := args.push p
      | none => wait := j :: wait
    if wait.isEmpty then
      let n := nm ns "y" c; c := c + 1
      liftCoreM <| addDecl <| .thmDecl { name := n, levelParams := [], type := .app In b, value := mkAppN (mkApp2 (mkConst z) In (pt z)) args }
      proof := proof.insert k (mkConst n); stack := stack.tail!
    else
      if busy.contains k then
        for j in wait do unless beg.contains j do throwError "{z}: an open box is not the beginning of a packet"
        throwError "{z}: the packets go in a circle"
      busy := busy.insert k; stack := wait ++ stack
  unless proof.size == beg.size do throwError "{beg.size - proof.size} beginnings of packets are not used"
  let k0 := order[0]!
  liftCoreM <| addDecl <| .thmDecl { name := ns ++ s.getString.toName, levelParams := [], type := .app In (beg[k0]!).2.1, value := proof[k0]! }


elab "pack_sub2 " s:str D:ident r:str i0:str t:str h:str : command => do
  let ns ← getCurrNamespace; let env ← getEnv; let In := mkConst (ns ++ `In); let pt := fun (z : Name) => stepOf ns env z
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
      liftCoreM <| addDecl <| .thmDecl { name := n, levelParams := [], type := all (.app In b), value := lam (mkAppN (mkApp2 (mkConst z) In (pt z)) args) }
      proof := proof.insert k (mkAppN (mkConst n) vars); stack := stack.tail!
    else
      if busy.contains k then throwError "{z}: an open box is not the beginning of a packet, or the packets go in a circle"
      busy := busy.insert k; stack := wait ++ stack
  liftCoreM <| addDecl <| .thmDecl { name := ns ++ s.getString.toName, levelParams := [], type := all (.app In (beg[k0]!).2.1), value := lam proof[k0]! }

end Tammes.CertK.Pack.Text
