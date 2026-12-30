module

/-! Masks for stable compaction. Correctness of this algorithm is unnecessary.
The checker verifies the reconstructed columns for every mask it receives. -/
@[expose] public section
namespace Tammes.CertK.Range

def parity (u : Nat) : Nat → Nat → Nat → Nat
| 0, _, x => x
| d+1, s, x => parity u d (s+s) (x ^^^ ((x <<< s) &&& u))

def stages (u d : Nat) : Nat → Nat → Nat → Nat → List (Nat × Nat)
| 0, _, _, _ => []
| left+1, s, m, h =>
  let p := parity u d 36 h
  let v := m &&& p
  let b := v >>> (36*s)
  (s,b) :: stages u d left (s+s) ((m ^^^ v) ||| b) (h ^^^ (h &&& p))

def planBits (n : Nat) : Nat → Nat → Nat
| 0, _ => 0
| k+1, s => if s < n then 1 + planBits n k (s+s) else 0

def plan (u m : Nat) : List (Nat × Nat) :=
  let d := planBits (u % 68719476735) 20 1
  stages u d d 1 m (((m ^^^ u) <<< 36) &&& u)
end Tammes.CertK.Range
end
