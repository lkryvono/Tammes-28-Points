import N28.Flip
import N28.Cases
import N28.None.All
import Tammes.CertIso
import Tammes.GenBlocks

/-! # The list of the triangulations of 28 points with `Good28` in the place of `SOut c0` (worker F)

Two triangulations of the list lead to the neighbourhood of the reference and are not excluded (numbers 44907 and 0). `good_iso`: the result of a tree of boxes in its own numbering gives the result for the
triangulation of the list, which may have another numbering or be the mirror image. `goodB`: all triangulations of the list except the first. -/

set_option maxRecDepth 100000
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Tammes.CertK
open Hull27 FaceK
variable {N : ℕ} [NeZero N]
/-- what the test `isoOK` of the kernel says: a permutation maps the triples to triples, all with the same or all with the opposite orientation -/
theorem isoOK_perm {F G p q s : ℕ} (h : isoOK N (2 * N - 4) F G p q s = true) : (triples N F).length = (triples N G).length ∧
    ∃ P : Equiv.Perm (Fin N), (MapsT (triples N F) (triples N G) P ∧ MapsT (triples N G) (triples N F) P.symm) ∨ (MapsR (triples N F) (triples N G) P ∧ MapsR (triples N G) (triples N F) P.symm) := by
  obtain ⟨h0, h⟩ := and2_iff.mp h
  obtain ⟨lF, lG⟩ := and2_iff.mp h0
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  obtain ⟨h2, h3⟩ := and2_iff.mp h2
  have h1 : ∀ i < N, pm q i < N ∧ pm p i < N ∧ pm p (pm q i) = i ∧ pm q (pm p i) = i := fun i hi => by
    have := all_iff.mp h1 i hi
    simp only [and2_iff, beq_iff] at this
    exact ⟨by simpa using this.1, by simpa using this.2.1, this.2.2.1, this.2.2.2⟩
  let P : Equiv.Perm (Fin N) := ⟨fun i => ⟨pm p i, (h1 i i.2).2.1⟩, fun i => ⟨pm q i, (h1 i i.2).1⟩, fun i => Fin.ext (h1 i i.2).2.2.2, fun i => Fin.ext (h1 i i.2).2.2.1⟩
  have a := autF_maps (labOK_sound _ lF) (P := P) (fun i => rfl) h2
  have b := autF_maps (labOK_sound _ lG) (P := P.symm) (fun i => rfl) h3
  refine ⟨by unfold triples; rw [List.length_map, List.length_map, Blk.dec_len, Blk.dec_len], P, ?_⟩
  by_cases c : s = 1
  · rw [if_pos c] at a b; exact Or.inr ⟨a, b⟩
  · rw [if_neg c] at a b; exact Or.inl ⟨a, b⟩
end Tammes.CertK

namespace N28
open Tammes Tammes.CertK Tammes.Gen Hull27
theorem Good28.of_iso {F G p q s : ℕ} (S : Good28 (triples 28 F)) (h : isoOK 28 (2 * 28 - 4) F G p q s = true) : Good28 (triples 28 G) := fun c X H Y T R g σ sp r m sh => by
  obtain ⟨len, P, h⟩ := isoOK_perm h
  rcases Shows.iso r sh len h with k | k
  · exact S c X H Y T R g _ sp r m k
  · exact S c X H Y T.flip _ _ _ sp r.flip (m.flip r) k
/-- the triangulation number `i` of a block -/
theorem good_iso {H i F p q s : ℕ} (h : isoOK 28 (2 * 28 - 4) F (hcode 28 H i) p q s = true) (S : Good28 (triples 28 F)) : Good28 (mapOf 28 (hullAt (24 * fc 28) H i)) := by
  rw [← triples_conv]; exact S.of_iso h

/-- every configuration with a triangulation of the block `b` and a number from 1 to `n - 1` agrees with the reference -/
def GoodB (HB : ℕ → ℕ) (n b : ℕ) : Prop := ∀ i < 128, 1 ≤ 128 * b + i → 128 * b + i < n → Good28 (mapOf 28 (hullAt (24 * fc 28) (HB b) i))
/-- **all triangulations of the list except the first** -/
theorem goodB {HB : ℕ → ℕ} {n B : ℕ} (hB : n ≤ 128 * B) (h : ∀ b < B, GoodB HB n b) : ∀ l ∈ mapsB 28 HB 1 (n - 1), Good28 l := fun l hl => by
  obtain ⟨i, hi, rfl⟩ := mem_mapsB.mp hl
  rw [hullB_eq]
  exact h _ (by omega) _ (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)

/-- the test of the kernel `isoOK` as a statement about two triangulations: another numbering or the mirror image -/
theorem Good28.of_ref {F p q s : ℕ} (S : Good28 (triples 28 F)) {G : ℕ} (e : triples 28 G = faces) (h : isoOK 28 (2 * 28 - 4) F G p q s = true) : Good28 faces := e ▸ S.of_iso h

theorem tammes28_of_good_all {left : List (List (Triple 28))} (none : SNone 29 c0) (search : SSearch c0 (faces :: left)) (ref : Good28 faces) (good : ∀ l ∈ left, Good28 l) : Tammes28 := by
  refine tammes28_of_unique fun c X h Y hY => ?_
  refine end_of_cases (G := Core X) none (exists_hull.hull c0_nonneg c0_lt_one) search (fun M hM => ?_) (c_le_c0 h.le_chi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact ref c X h
  · exact good M hM c X h

/-- **The last step for 28 points.** `ref`: the triangulation of the best configuration (map 5), its tree of boxes leads to the neighbourhood; `out`: the other triangulations with degrees 4 to 7, among them 44907 and 0,
whose trees lead to the same neighbourhood; the other lists: the exceptional degrees. -/
theorem tammes28_all {L L8 L9 L88 L3 : List (List (Triple 28))} (search : SSearchD c0 4 7 (faces :: L)) (search8 : SSearch8 c0 L8) (search9 : SSearchP c0 OneNine L9) (search88 : SSearchP c0 TwoEight L88)
    (search3 : SSearchP c0 (OneThree openTriples) L3) (ref : Good28 faces) (good : ∀ l ∈ L, Good28 l) (good8 : ∀ l ∈ L8, Good28 l) (good9 : ∀ l ∈ L9, Good28 l) (good88 : ∀ l ∈ L88, Good28 l)
    (good3 : ∀ l ∈ L3, Good28 l) : Tammes28 :=
  tammes28_of_good_all (left := L ++ (L8 ++ (L9 ++ (L88 ++ L3)))) No29.none29 (five_searches search search8 search9 search88 search3 fun H s => cases H s) ref fun l hl => by
    rcases List.mem_append.mp hl with h | h
    · exact good l h
    rcases List.mem_append.mp h with h | h
    · exact good8 l h
    rcases List.mem_append.mp h with h | h
    · exact good9 l h
    rcases List.mem_append.mp h with h | h
    · exact good88 l h
    · exact good3 l h
end N28
end
#print axioms N28.good_iso
#print axioms N28.tammes28_all
#print axioms N28.goodB
