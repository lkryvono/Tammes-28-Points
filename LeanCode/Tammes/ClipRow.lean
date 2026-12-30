import Tammes.ClipVerify
import Tammes.Sparse

/-! Reduction to the original checker of signed rows. -/
noncomputable section
namespace Tammes.CertK.Clip
open Row
open Blk (Sd Bk Good ab eid)
set_option maxHeartbeats 1200000

open Range (Tables Tab entries source choose_imp choose)
open FaceK (and2 force)
open Sparse (column)

def atFace (C : Rw) (t : Fr) (D x y z : ℕ) (L : Tab) :=
  onClip (column C.W C.b C.n C.q t.i t.o) (column C.W C.b C.n C.q t.j t.p)
    (column C.W C.b C.n C.q t.l t.r) D x y z L
def st (T : Tables) (C : Rw) (S Y : Nat) (t : Fr) : Bool :=
  and2 (Nat.ble (Af S t) 65535) (and2 (Nat.ble 17179869184 (Tf S C.M t))
    (force (fs Y t.u) fun x => force (fs Y t.v) fun y => force (fs Y t.w) fun z =>
    choose T (Nat.shiftRight C.M t.m) (atFace C t (Nat.sub 51539607551 (Tf S C.M t)) x y z)))
def allFaces (T : Tables) (C : Rw) (Y : Nat) (G : List Fr) (S : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ ih => and2 (st T C S Y t) ih) G

theorem item_eq (T : Tables) (C : Rw) (S Y : ℕ) (t : Fr) :
    item T C.W C.b C.n C.q C.M S Y t = st T C S Y t := by cases t; rfl

theorem items_eq (T : Tables) (C : Rw) (Y : ℕ) (G : List Fr) (S : ℕ) :
    items T C Y G S = allFaces T C Y G S := by
  induction G with
  | nil => cases C; rfl
  | cons t G ih =>
    change items T C Y (t :: G) S = and2 (st T C S Y t) (allFaces T C Y G S)
    rw [← item_eq, ← ih]
    cases C
    rfl

/-- Success of a face test implies success for the very same face in the full table. -/
theorem face_sound {T : Tab} (hc : Certified T) {C : Rw} {t : Fr} {A M x y z : ℕ}
    (hA : A = ab (Eo C t.i) + (ab (Eo C t.j) + ab (Eo C t.l)))
    (a : A ≤ 65535) (b : 17179869184 ≤ M + 262144 * A)
    (hx : x < 16777216) (hy : y < 16777216) (hz : z < 16777216)
    (h : atFace C t (51539607551 - (M + 262144 * A)) x y z T = true) :
    face C t (51539607551 - (M + 262144 * A)) x y z T.src = true := by
  unfold face
  rw [Sparse.side_eq,Sparse.side_eq,Sparse.side_eq]
  exact onClip_ok hc (Sparse.column_form C t.i t.o) (Sparse.column_form C t.j t.p)
    (Sparse.column_form C t.l t.r) (by omega) (by omega) hx hy hz h

def Valid (T : Tables) (c : ℝ) :=
  (∀ L ∈ (source T).L, ∃ m l d, Good c m l d L) ∧ ∀ t ∈ entries T, Certified t

variable {c : ℝ} {T : Tables} {C : Rw} {EL : List (ℕ × ℕ)}
theorem st_ok (ok : Valid T c) {Y k : ℕ} {t : ℕ × ℕ × ℕ}
    (e1 : eid EL t.1 t.2.1 < EL.length) (e2 : eid EL t.2.1 t.2.2 < EL.length)
    (e3 : eid EL t.2.2 t.1 < EL.length)
    (h : st T C (absS C (Row.lanes 20 1 EL.length)) Y (mkFr EL k t) = true) :
    stF (source T) C (absS C (Row.lanes 20 1 EL.length)) Y (mkFr EL k t) = true := by
  have hA : Af (absS C (Row.lanes 20 1 EL.length)) (mkFr EL k t) =
      ab (Eo C (20 * eid EL t.1 t.2.1)) + (ab (Eo C (20 * eid EL t.2.1 t.2.2)) + ab (Eo C (20 * eid EL t.2.2 t.1))) := by
    rw [← absS_get e1, ← absS_get e2, ← absS_get e3]; rfl
  unfold st at h
  unfold stF fields
  simp only [and2_iff, fast_force] at h ⊢
  refine ⟨h.1,h.2.1,choose_imp ?_ h.2.2⟩
  intro u hu v
  exact face_sound (ok.2 u hu) (C := C) (t := mkFr EL k t) (M := mf C.M (48*k))
    hA (Nat.le_of_ble_eq_true h.1) (Nat.le_of_ble_eq_true h.2.1) (fs_lt _ _) (fs_lt _ _) (fs_lt _ _) v

theorem faces_ok (ok : Valid T c) {Y : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) (k : ℕ),
    (∀ t ∈ l, eid EL t.1 t.2.1 < EL.length ∧ eid EL t.2.1 t.2.2 < EL.length ∧ eid EL t.2.2 t.1 < EL.length) →
    allFaces T C Y (mkG EL k l) (absS C (Row.lanes 20 1 EL.length)) = true →
    Row.faces (source T) C Y (mkG EL k l) (absS C (Row.lanes 20 1 EL.length)) = true
  | [], _, _, _ => rfl
  | t :: l, k, e, h => by
    obtain ⟨a,b,d⟩ := e t (List.mem_cons_self ..)
    obtain ⟨h1,h2⟩ := and2_iff.mp h
    exact and2_iff.mpr ⟨st_ok ok a b d h1,
      faces_ok ok l (k+1) (fun t ht => e t (List.mem_cons_of_mem _ ht)) h2⟩

theorem one_sound (h0 : 0 ≤ c) (h1 : c < 1) (HT : Valid T c) {N : ℕ} [NeZero N]
    {F : ℕ} {P : Mr} (hP : P = mkMr N F EL) (ok : mapOK N F EL = true)
    {Z s0 : ℕ} (h : check T P C (salt Z s0) = true) (Y : Fin N → V) (s : Equiv.Perm (Fin N))
    (sep : Sep c Y) :
    ¬ ∃ (A : Hull27.Atlas N) (R g : Fin N → Fin N → ℝ), A.Regular ∧ Metric A c Y R g ∧ Shows A s (triples N F) ∧ InX c (triples N F) Z (Y ∘ s) := by
  refine Row.one_sound h0 h1 HT.1 hP ok (C := C) (s0 := s0) ?_ Y s sep
  subst hP
  unfold check at h
  rw [funext (items_eq T C (salt Z s0) (mkMr N F EL).G)] at h
  unfold Row.one
  simp only [and2_iff, fast_force] at h ⊢
  have H := List.all_eq_true.mp (and2_iff.mp (and2_iff.mp ok).2).2
  simp only [and2_iff] at H
  change ∀ t ∈ dec (2*N-4) F, _ at H
  refine ⟨h.1,h.2.1,faces_ok (EL := EL) (C := C) (Y := salt Z s0) HT (dec (2*N-4) F) 0 ?_ h.2.2⟩
  intro t ht
  obtain ⟨o1,o2,o3⟩ := H t ht
  exact ⟨by simpa using (and2_iff.mp o1).2, by simpa using (and2_iff.mp o2).2,
    by simpa using (and2_iff.mp o3).2⟩

end Tammes.CertK.Clip
end
