import Tammes.SparseK
import Tammes.RangePack

/-! Equality with the range checker for every input, including the fallback.
Both sides of an edge use the same numeric indices. Eliminating the structures
first exposes them to the kernel's cache. -/
noncomputable section
namespace Tammes.CertK.Sparse
open Row
open Blk (Sd)
set_option maxHeartbeats 1200000

theorem omitB (a b x : ℕ) :
    Bool.rec (motive := fun _ => Nat) (Nat.add a (Nat.mul b x)) a (Nat.beq b 0) =
      Nat.add a (Nat.mul b x) := by
  cases e : Nat.beq b 0 with
  | false => rfl
  | true =>
    have h := Nat.eq_of_beq_eq_true e
    subst b
    change a = a + 0*x
    simp

theorem omitNQ (a n q x y : ℕ) :
    Bool.rec (motive := fun _ => Nat)
      (Nat.add a (Nat.add (Nat.mul n x) (Nat.mul q y))) a (Nat.beq (Nat.lor n q) 0) =
      Nat.add a (Nat.add (Nat.mul n x) (Nat.mul q y)) := by
  cases e : Nat.beq (Nat.lor n q) 0 with
  | false => rfl
  | true =>
    have h : n ||| q = 0 := Nat.eq_of_beq_eq_true e
    obtain ⟨rfl,rfl⟩ := Nat.or_eq_zero_iff.mp h
    change a = a + (0*x + 0*y)
    simp

theorem column_form (C : Rw) (i : ℕ) (o : Bool) :
    Range.Form (Eo C i) (dn o) (column C.W C.b C.n C.q i o) := by
  intro k
  unfold column
  dsimp only
  rw [omitNQ, omitB, eW_Eo, eb_Eo, en_Eo, eq_Eo, bW_Eo, bb_Eo, bq_Eo]
  cases o <;> cases sg C.W i <;> cases sg C.b i <;> cases sg C.q i <;>
    simp [dn, add_assoc]

theorem side_eq (C : Rw) (i : ℕ) (o : Bool) (f : (Sd → ℕ) → Bool) :
    Row.side C i o f = f (column C.W C.b C.n C.q i o) := by
  obtain ⟨g,h,e⟩ := side_val C i o f
  exact h.trans (congrArg f (funext fun k => (e k).trans (column_form C i o k).symm))

theorem face_eq (C : Rw) (t : Fr) : Range.atFace C t =
    Range.onTab (column C.W C.b C.n C.q t.i t.o)
      (column C.W C.b C.n C.q t.j t.p) (column C.W C.b C.n C.q t.l t.r) := by
  funext D x y z L
  unfold Range.atFace
  rw [side_eq, side_eq, side_eq]

theorem item_eq (T : Range.Tables) (C : Rw) (S Y : ℕ) (t : Fr) :
    item T C.W C.b C.n C.q C.M S Y t = Range.st T C S Y t := by
  unfold Range.st
  rw [face_eq]
  cases t
  rfl

theorem items_eq (T : Range.Tables) (C : Rw) (Y : ℕ) (G : List Fr) (S : ℕ) :
    items T C Y G S = Range.allFaces T C Y G S := by
  induction G with
  | nil => cases C; rfl
  | cons t G ih =>
    change items T C Y (t :: G) S = Tammes.FaceK.and2 (Range.st T C S Y t) (Range.allFaces T C Y G S)
    rw [← item_eq, ← ih]
    cases C
    rfl

theorem check_eq (T : Range.Tables) (P : Mr) (C : Rw) (Y : ℕ) :
    check T P C Y = Range.check T P C Y := by
  unfold check Range.check
  rw [funext (items_eq T C Y P.G)]

theorem walk_eq : walk = Range.walk := by
  unfold walk Range.walk
  simp only [check_eq]

theorem part_eq : part = Range.part := by
  unfold part Range.part
  rw [walk_eq]

end Tammes.CertK.Sparse
end
#print axioms Tammes.CertK.Sparse.part_eq
