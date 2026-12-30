module
public import Tammes.RowPackK

/-! Interval selection in the table of a face. Same certificate format as RowPackK.
The packet traversal is that of RowPackK with the new single-row test. -/
@[expose] public noncomputable section
namespace Tammes.CertK.Range
open Row
open FaceK (force and2)
open Blk (Sd Bk)
open Flat (dm cut)
open Pack (row)
structure Tri (α : Type) where
  (lo mid hi : α)
structure Tab where
  src : List Bk
  cut : Tri (Tri (Tri Bk))
structure Tables where
  (a b c d e f g h : Tab)
def sel {α : Type} (x : Nat) (t : Tri α) (fall : Bool) (f : α → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) fall (f t.hi) (Nat.beq x 12583526))
      (f t.lo) (Nat.beq x 2514944))
    (f t.mid) (Nat.beq x 12582912)
def hit (g0 g1 g2 : Sd → Nat) (D : Nat) (k : Bk) : Bool :=
  Nat.beq (Nat.land (Nat.add (Nat.add (g0 k.a) (Nat.add (g1 k.b) (g2 k.c))) (Nat.mul D k.one)) k.hi) 0
def onTab (g0 g1 g2 : Sd → Nat) (D x y z : Nat) (t : Tab) : Bool :=
  let fall := Row.loop g0 g1 g2 D x y z t.src
  sel x t.cut fall fun a => sel y a fall fun b => sel z b fall (hit g0 g1 g2 D)
def choose (T : Tables) (B : Nat) (f : Tab → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (f T.h) (f T.g) (b0 B 1099511627776)) (Bool.rec (motive := fun _ => Bool) (f T.f) (f T.e) (b0 B 1099511627776)) (b0 B 2199023255552))
    (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (f T.d) (f T.c) (b0 B 1099511627776)) (Bool.rec (motive := fun _ => Bool) (f T.b) (f T.a) (b0 B 1099511627776)) (b0 B 2199023255552)) (b0 B 4398046511104)
def atFace (C : Rw) (t : Fr) (D x y z : Nat) (L : Tab) : Bool :=
  side C t.i t.o fun g0 => side C t.j t.p fun g1 => side C t.l t.r fun g2 => onTab g0 g1 g2 D x y z L
def st (T : Tables) (C : Rw) (S Y : Nat) (t : Fr) : Bool :=
  and2 (Nat.ble (Af S t) 65535) (and2 (Nat.ble 17179869184 (Tf S C.M t))
    (force (fs Y t.u) fun x => force (fs Y t.v) fun y => force (fs Y t.w) fun z =>
    choose T (Nat.shiftRight C.M t.m) (atFace C t (Nat.sub 51539607551 (Tf S C.M t)) x y z)))
def allFaces (T : Tables) (C : Rw) (Y : Nat) (G : List Fr) (S : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ ih => and2 (st T C S Y t) ih) G
def check (T : Tables) (P : Mr) (C : Rw) (Y : Nat) : Bool :=
  and2 (total C P) (and2 (edges C P Y) (force (absS C P.J) (allFaces T C Y P.G)))
/-- the tree below the box `X`; `D` the number, `L` the boxes that other parts exclude, `c` what follows. `G = dm n F`, `A` the symmetries -/
def walk (T : Tables) (P : Mr) (N n E F G : Nat) (A : List Nat) (k : Nat) : Nat → Nat → List Nat → (Nat → List Nat → Bool) → Bool :=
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
def part (T : Tables) (P : Mr) (N n E F : Nat) (A : List Nat) (k D X : Nat) (L : List Nat) : Bool :=
  force (dm n F) fun G => force X fun X => walk T P N n E F G A k D X L fun D l => and2 (Nat.beq D 0) (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l)
end Tammes.CertK.Range
end
