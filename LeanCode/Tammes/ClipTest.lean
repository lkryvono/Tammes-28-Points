module
public import Tammes.ClipK
public import Tammes.RangeTest

/-! The restricted tables also carry the intervals of neighbouring nodes.
Check the same route for the numerical bounds, the units and these intervals.
The source tests bound the low half of each interval separately. -/
@[expose] public noncomputable section
namespace Tammes.CertK.Clip
open Range (rep fitB full col scatter plan sideCols)
open Blk (Bk ins)

def smallR (n u r : Nat) : Bool :=
  fitB n 1073741823 r && fitB n 4095 (r &&& (262143*u))
def shape (b : Bk) : Bool :=
  let n := b.one % 68719476735
  Nat.beq b.hi ((b.one &&& rep n) <<< 35) && fitB n 1 b.one &&
    smallR n b.one b.a.R && smallR n b.one b.b.R && smallR n b.one b.c.R

def verify (b k : Bk) (off mask : Nat) : Bool :=
  let n := b.one % 68719476735
  let l := k.one % 68719476735
  let m := mask >>> 35
  let a := full n m
  let f := scatter n off (plan b.one m)
  let p := col n l a f
  let q := p 524287
  Nat.beq mask ((m &&& rep n) <<< 35) &&
  Nat.beq (mask &&& a) (f k.hi &&& a) &&
  p 1 b.one k.one && p 34359869440 b.fu k.fu &&
  sideCols q b.a k.a && sideCols q b.b k.b && sideCols q b.c k.c &&
  p 1073741823 b.a.R k.a.R && p 1073741823 b.b.R k.b.R && p 1073741823 b.c.R k.c.R

def run (x y z : Nat) (k : Bk) : List Bk → Nat → Bool
  | [], _ => true
  | b :: bs, off =>
    let m := ins x y z b
    shape b && verify b k off m && run x y z k bs (off + (m >>> 35) % 68719476735)

end Tammes.CertK.Clip
end
