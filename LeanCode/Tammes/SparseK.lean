module
public import Tammes.RangeK

/-! Signed rows with literal side indices and sparse column sums.
The row and tree formats, table selector and fallback are those of RangeK. -/
@[expose] public noncomputable section
namespace Tammes.CertK.Sparse
open Row
open FaceK (force and2)
open Blk (Sd)
open Flat (dm cut)
open Pack (row)
def column (W B N Q : Nat) (i : Nat) (o : Bool) (k : Sd) : Nat :=
  let h := Nat.mul (vW W i) (Bool.rec (motive := fun _ => Nat) k.AU k.AL (sg W i))
  let b := vb B i
  let w := Bool.rec (motive := fun _ => Nat)
    (Nat.add h (Nat.mul b (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) k.XL k.XU o)
      (Bool.rec (motive := fun _ => Nat) k.XU k.XL o) (sg B i)))) h (Nat.beq b 0)
  Bool.rec (motive := fun _ => Nat)
    (Nat.add w (Nat.add (Nat.mul (vb N i) k.NU)
      (Nat.mul (vb Q i) (Bool.rec (motive := fun _ => Nat) k.QU k.QL (sg Q i)))))
    w (Nat.beq (Nat.lor (vb N i) (vb Q i)) 0)
def item (T : Range.Tables) (W B N Q M S Y : Nat) (f : Fr) : Bool :=
  Fr.rec (motive := fun _ => Bool) (fun i j l o p r u v w m =>
    let a := Nat.add (Nat.land (Nat.shiftRight S i) 1048575)
      (Nat.add (Nat.land (Nat.shiftRight S j) 1048575) (Nat.land (Nat.shiftRight S l) 1048575))
    let t := Nat.add (mf M m) (Nat.mul 262144 a)
    and2 (Nat.ble a 65535) (and2 (Nat.ble 17179869184 t)
      (force (fs Y u) fun x => force (fs Y v) fun y => force (fs Y w) fun z =>
        Range.choose T (Nat.shiftRight M m) (Range.onTab
          (column W B N Q i o) (column W B N Q j p) (column W B N Q l r)
          (Nat.sub 51539607551 t) x y z)))) f
def items (T : Range.Tables) (C : Rw) (Y : Nat) (G : List Fr) (S : Nat) : Bool :=
  Rw.rec (motive := fun _ => Bool) (fun _ W B N Q M _ =>
    List.rec (motive := fun _ => Bool) true (fun t _ ih => and2 (item T W B N Q M S Y t) ih) G) C
def check (T : Range.Tables) (P : Mr) (C : Rw) (Y : Nat) : Bool :=
  and2 (total C P) (and2 (edges C P Y) (force (absS C P.J) (items T C Y P.G)))
/-- the tree below the box `X`; `D` the number, `L` the boxes that other parts exclude, `c` what follows. `G = dm n F`, `A` the symmetries -/
def walk (T : Range.Tables) (P : Mr) (N n E F G : Nat) (A : List Nat) (k : Nat) : Nat → Nat → List Nat → (Nat → List Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → (Nat → List Nat → Bool) → Bool) (fun _ _ _ _ => false) (fun _ ih D X L c =>
    force (Nat.land D 3) fun g =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (cut N G D X (fun u v r => putO X n F u v r A) fun D Xa Xo => ih D Xa L fun D L => ih D Xo L c)
          (List.rec (motive := fun _ => Bool) false (fun Z l _ => and2 (Nat.beq X Z) (force (Nat.shiftRight D 2) fun D => c D l)) L)
          (Nat.beq g 2))
        (cut N G D X (fun u v r => put X (ix u v) r) fun D Xa Xo => ih D Xa L fun D L => ih D Xo L c)
        (Nat.beq g 0))
      (row P N E n D fun C R => and2 (force (salt X (Nat.add C.W C.M)) fun Y => check T P C Y) (force R fun D => c D L))
      (Nat.beq g 1)) k

/-- **the number `D` leads from the box `X` to the boxes `L`**: every configuration in `X` is in one of them; no box in `L`: `X` is excluded -/
def part (T : Range.Tables) (P : Mr) (N n E F : Nat) (A : List Nat) (k D X : Nat) (L : List Nat) : Bool :=
  force (dm n F) fun G => force X fun X => walk T P N n E F G A k D X L fun D l => and2 (Nat.beq D 0) (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l)
end Tammes.CertK.Sparse
end
