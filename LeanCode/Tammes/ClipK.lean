module
public import Tammes.SparseK

/-! Select a containing short table and apply the exact intersection
mask there. Any 24-bit edge field is allowed, including an upper end
larger than the domain. The row format and traversal are unchanged. -/
@[expose] public noncomputable section
namespace Tammes.CertK.Clip
open Row
open FaceK (force and2)
open Blk (Sd Bk)
open Sparse (column)
open Flat (dm cut)
open Pack (row)
def slot {α : Type} (x : Nat) (t : Range.Tri α) : α :=
  Bool.rec (motive := fun _ => α)
    (Bool.rec (motive := fun _ => α) t.mid t.hi (and2 (Nat.ble 614 (Nat.land x 4095)) (Nat.ble x 12587007)))
    t.lo (Nat.ble x 2519039)
def std (x : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (Nat.beq x 12583526) true (Nat.beq x 2514944))
    true (Nat.beq x 12582912)
def mask (x y z : Nat) (k : Bk) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Blk.ins x y z k) k.hi (and2 (std x) (and2 (std y) (std z)))
def onClip (a b c : Sd → Nat) (D x y z : Nat) (t : Range.Tab) : Bool :=
  let k := slot z (slot y (slot x t.cut))
  Bk.rec (motive := fun _ => Bool) (fun p q r o _ _ =>
    Nat.beq (Nat.land (Nat.add (Nat.add (a p) (Nat.add (b q) (c r))) (Nat.mul D o))
          (mask x y z k)) 0) k
def item (T : Range.Tables) (W B N Q M S Y : Nat) (f : Fr) : Bool :=
  Fr.rec (motive := fun _ => Bool) (fun i j l o p r u v w m =>
    let a := Nat.add (Nat.land (Nat.shiftRight S i) 1048575)
      (Nat.add (Nat.land (Nat.shiftRight S j) 1048575) (Nat.land (Nat.shiftRight S l) 1048575))
    let t := Nat.add (mf M m) (Nat.mul 262144 a)
    and2 (Nat.ble a 65535) (and2 (Nat.ble 17179869184 t)
      (force (fs Y u) fun x => force (fs Y v) fun y => force (fs Y w) fun z =>
        Range.choose T (Nat.shiftRight M m) (onClip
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
end Tammes.CertK.Clip
end
