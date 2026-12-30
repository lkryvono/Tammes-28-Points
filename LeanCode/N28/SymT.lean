import N28.EndT
import Tammes.CertBoxSub
import Tammes.RowPackL
import Tammes.CertIso

/-! # Ends of a tree of boxes that are images of a box under a symmetry of the triangulation (worker F)

A symmetry `P` of the triangulation maps a configuration in the box `X` to the same configuration with another numbering, in the image box. So a theorem about one box `Z` is enough for its image:
`Rz.aut` reads the box `X` through `P`; `leaf_dead_aut` closes an end if `Z` contains no configuration, `leaf_into_aut` leads an end into `Z`. -/

set_option linter.all false
noncomputable section
namespace Tammes.CertK
open Hull27
variable {N : ℕ}
/-- the box `X` of `t`, read through `P`, lies in the box `Z` of `t'` -/
def liesB (t' : List (Triple N)) (P : Equiv.Perm (Fin N)) (X Z : ℕ) : Bool := (darts t').all fun d => subF (fld X (ix (P d.1) (P d.2))) (fld Z (ix d.1 d.2))
/-- the permutation `P` maps the triangulation `t` to itself and keeps the orientation -/
def Aut1 (t : List (Triple N)) (P : Equiv.Perm (Fin N)) : Prop := MapsT t t P ∧ MapsT t t P.symm
theorem Rz.aut {c0 : ℝ} {t : List (Triple N)} {X Z : ℕ} {Y : Fin N → V} {s P : Equiv.Perm (Fin N)} (h : Rz c0 t X Y s) (m : Aut1 t P) (l : liesB t P X Z = true) : Rz c0 t Z Y (P.trans s) := by
  obtain ⟨T, R, g, r, M, S, hX⟩ := h
  rcases Shows.iso r S rfl (Or.inl m) with S' | S'
  · refine ⟨T, _, _, r, M, S', ?_⟩
    rw [inX_iff] at hX ⊢
    intro a b hd
    have k : (P a, P b) ∈ darts t := by
      rw [S.dart_iff]
      exact S'.dart_iff.mp hd
    exact subF_sound (List.all_eq_true.mp l _ hd) (E.perm (h := hX _ _ k))
  · refine ⟨T.flip, _, _, r.flip, M.flip r, S', ?_⟩
    rw [inX_iff] at hX ⊢
    intro a b hd
    have k : (P a, P b) ∈ darts t := by
      rw [S.dart_iff]
      have := S'.dart_iff.mp hd
      first | exact this | exact r.rev this
    exact subF_sound (List.all_eq_true.mp l _ hd) (E.perm (h := hX _ _ k))
/-- no configuration in the box: the box leads into every list -/
theorem Into.any {c0 : ℝ} {t : List (Triple N)} {X : ℕ} {Xs : List ℕ} (i : Into c0 t X []) : Into c0 t X Xs := fun Y σ s h => by
  obtain ⟨Z, m, _⟩ := i Y σ s h
  exact absurd m List.not_mem_nil
end Tammes.CertK

namespace N28
open Tammes Tammes.CertK
/-- an end in the image of a box without a configuration -/
theorem leaf_dead_aut {t : List (Triple 28)} {X Z : ℕ} {P : Equiv.Perm (Fin 28)} (d : Dead c0 t Z) (m : Aut1 t P) (h : liesB t P X Z = true) : Into c0 t X [] := .empty fun Y _ s k => d Y _ s (k.aut m h)
/-- an end in the image of the box `Z` leads into `Z` -/
theorem leaf_into_aut {t : List (Triple 28)} {X Z : ℕ} {Xs : List ℕ} {P : Equiv.Perm (Fin 28)} (hZ : Z ∈ Xs) (m : Aut1 t P) (h : liesB t P X Z = true) : Into c0 t X Xs := fun _ _ _ k => ⟨Z, hZ, _, k.aut m h⟩
end N28
end
#print axioms N28.leaf_dead_aut
#print axioms N28.leaf_into_aut
