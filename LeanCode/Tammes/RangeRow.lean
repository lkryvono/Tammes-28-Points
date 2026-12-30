import Tammes.RangeFace

/-! Reduction to the original checker of signed rows. -/
noncomputable section
namespace Tammes.CertK.Range
open Row
open Blk (Sd Bk Good ab eid)
set_option maxHeartbeats 1200000

theorem side_imp {C : Rw} {i : ℕ} {o : Bool} {f g : (Sd → ℕ) → Bool}
    (e : ∀ h, Form (Eo C i) (dn o) h → f h = true → g h = true)
    (a : Row.side C i o f = true) : Row.side C i o g = true := by
  obtain ⟨p,hp,ep⟩ := side_val C i o f
  obtain ⟨q,hq,eq⟩ := side_val C i o g
  have he : p = q := funext fun t => (ep t).trans (eq t).symm
  rw [hp] at a
  rw [hq, ← he]
  exact e p ep a

/-- Success of a face test implies success for the very same face in the full table. -/
theorem face_sound {T : Tab} (hc : Certified T) {C : Rw} {t : Fr} {A M x y z : ℕ}
    (hA : A = ab (Eo C t.i) + (ab (Eo C t.j) + ab (Eo C t.l)))
    (a : A ≤ 65535) (b : 17179869184 ≤ M + 262144 * A)
    (h : atFace C t (51539607551 - (M + 262144 * A)) x y z T = true) :
    face C t (51539607551 - (M + 262144 * A)) x y z T.src = true := by
  unfold atFace at h
  unfold face
  refine side_imp ?_ h
  intro g0 f0 h0
  refine side_imp ?_ h0
  intro g1 f1 h1
  refine side_imp ?_ h1
  intro g2 f2 h2
  exact onTab_ok hc f0 f1 f2 (by omega) (by omega) h2

def entries (T : Tables) : List Tab := [T.a,T.b,T.c,T.d,T.e,T.f,T.g,T.h]
def source (T : Tables) : T8 :=
  ⟨T.a.src,T.b.src,T.c.src,T.d.src,T.e.src,T.f.src,T.g.src,T.h.src⟩
def Valid (T : Tables) (c : ℝ) :=
  (∀ L ∈ (source T).L, ∃ m l d, Good c m l d L) ∧ ∀ t ∈ entries T, Certified t

theorem choose_imp {T : Tables} {B : ℕ} {f : Tab → Bool} {g : List Bk → Bool}
    (e : ∀ t ∈ entries T, f t = true → g t.src = true)
    (h : choose T B f = true) : pick (source T) B g = true := by
  unfold choose at h
  unfold pick
  revert h
  cases b0 B 4398046511104 <;> cases b0 B 2199023255552 <;> cases b0 B 1099511627776 <;>
    intro h
  · exact e T.h (by simp [entries]) h
  · exact e T.g (by simp [entries]) h
  · exact e T.f (by simp [entries]) h
  · exact e T.e (by simp [entries]) h
  · exact e T.d (by simp [entries]) h
  · exact e T.c (by simp [entries]) h
  · exact e T.b (by simp [entries]) h
  · exact e T.a (by simp [entries]) h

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
    hA (Nat.le_of_ble_eq_true h.1) (Nat.le_of_ble_eq_true h.2.1) v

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

end Tammes.CertK.Range
end
