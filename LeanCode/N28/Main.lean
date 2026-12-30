import Tammes.MainCases
import Tammes.GeoMain
import N28.Ref
import N28.Base

/-! # 28 points: the main theorem from the open statements

`Rest28`: what has to be proved. The existence of the reference is in N28/Ref.lean. The point number 20 is free: "near" and "unique" are statements about the inner products on the
hull edges between the other 27 points, the core. -/

namespace N28
open Tammes Hull27
open scoped RealInnerProductSpace

/-- `Y` agrees with `X` on the core, after an isometry and a numbering -/
def Core (X Y : Fin 28 → V) : Prop := ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 28)), ∀ i, i ≠ 20 → R (Y (σ i)) = X i

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest28 (left : List (List (Triple 28))) (del : ℝ) : Prop where
  /-- no 29 points -/
  none : SNone 29 c0
  /-- C: the search -/
  search : SSearch c0 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 773230262338064 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- A: local uniqueness of the core -/
  unique : ∀ (c : ℝ) (X : Fin 28 → V), IsX c X → ∀ Y : Fin 28 → V, Sep c Y → Near edges faces prod del Y → ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i

/-- **The main theorem from the open statements.** -/
theorem Rest28.tammes28 {left : List (List (Triple 28))} {del : ℝ} (H : Rest28 left del) : Tammes28 := by
  refine tammes28_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 773230262338064 / 10 ^ 15 := by exact_mod_cast h.hi
  refine end_of_cases (G := Core X) H.none (exists_hull.hull c0_nonneg c0_lt_one) H.search (fun M hM => ?_) (c_le_c0 hi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact (H.near c hi).nears.toEnd (fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        obtain ⟨R, e⟩ := H.unique c X h Y s n
        exact ⟨R, Equiv.refl _, e⟩) fun Y τ ⟨R, σ, e⟩ => ⟨R, σ.trans τ, e⟩
  · exact (H.out M hM).toEnd (c_le_c0 hi)

end N28
#print axioms N28.Rest28.tammes28
