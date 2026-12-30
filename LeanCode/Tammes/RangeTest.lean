module

public import Tammes.RangeK
public import Tammes.RangePlan

/-! Verification of the interval restrictions from the original table. Init only. -/
@[expose] public noncomputable section
namespace Tammes.CertK.Range
open Blk (Sd Bk ins)
def size (n : Nat) := 68719476736 ^ n
def rep (n : Nat) := (size n - 1) / 68719476735
abbrev Route := List (Nat × Nat)
def full (n m : Nat) := 68719476735 * (m &&& rep n)
def move (n s m x : Nat) :=
  x ^^^ ((x ^^^ (x <<< (36*s))) &&& (full n m <<< (36*s)))
def scatter (n off : Nat) (r : Route) (x : Nat) : Nat :=
  r.foldr (fun u y => move n u.1 u.2 y) ((x >>> (36*off)) % size n)

def fitB (n c x : Nat) : Bool := Nat.beq (x &&& (rep n * c)) x
def col (n l a : Nat) (f : Nat → Nat) (c u v : Nat) : Bool :=
  fitB n c u && fitB l c v && Nat.beq (u &&& a) (f v &&& a)

def sideCols (p : Nat → Nat → Bool) (s t : Sd) : Bool :=
  p s.AU t.AU && p s.AL t.AL && p s.XU t.XU && p s.XL t.XL &&
  p s.NU t.NU && p s.QU t.QU && p s.QL t.QL

def single (b k : Bk) (off mask : Nat) : Bool :=
  let n := b.one % 68719476735
  let l := k.one % 68719476735
  let m := mask >>> 35
  let a := full n m
  let f := scatter n off (plan b.one m)
  let p := col n l a f
  let q := p 524287
  Nat.beq mask ((m &&& rep n) <<< 35) &&
  Nat.beq (mask &&& a) (f k.hi &&& a) &&
  p 1 b.one k.one &&
  sideCols q b.a k.a && sideCols q b.b k.b && sideCols q b.c k.c

def checkAt (x y z : Nat) (k : Bk) : List Bk → Nat → Bool
  | [], _ => true
  | b :: bs, off =>
    let mask := ins x y z b
    single b k off mask && checkAt x y z k bs (off + (mask >>> 35) % 68719476735)
end Tammes.CertK.Range
end
