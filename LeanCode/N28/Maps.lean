import N28.B.MapsO32

/-! # The list of the triangulations that the search leaves, in blocks of 128 (written by work/face/n28/cv/end28.py), Init only

`HB b`: the triangulations `128 b, …, 128 b + 127`. -/

noncomputable section
namespace N28
/-- the number of triangulations; number 0 is the reference -/
abbrev nH : Nat := 93928
/-- the block `b` -/
abbrev HB : Nat → Nat := HBo32
end N28
end
