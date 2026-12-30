import N28.Main
import N28.Loc
import Tammes.MainExc

/-! # 28 points: the last step (worker B, after N29/Final.lean)

Open are: no 29 points (`none`), the five cases of the degrees (`Cases28`, certificates of N28/Cases.lean), the five searches (degrees 4 to 7; one vertex of degree 8; one of degree 9; two of degree 8; one of degree 3),
the exclusion of the triangulations that they leave, and `near`: the triangulation of the best configuration leads to its neighbourhood. Existence (N28/Ref.lean) and local uniqueness (N28/Loc.lean) are proved. -/

namespace N28
open Tammes Hull27

/-- The five cases of the degrees. `op`: the degrees of the three neighbours of a vertex of degree 3 that remain possible. -/
def Cases28 (op : List (ℕ × ℕ × ℕ)) : Prop := ∀ {T : Atlas 28} {Y : Fin 28 → V} {R g : Fin 28 → Fin 28 → ℝ}, IsHull T c0 Y R g → Sep c0 Y →
  (Clique T ∧ (Others T ∅ ∨ (∃ a, (T.nbr a).card = 8 ∧ Others T {a}) ∨ (∃ a, (T.nbr a).card = 9 ∧ Others T {a}) ∨
    ∃ a b, a ≠ b ∧ (T.nbr a).card = 8 ∧ (T.nbr b).card = 8 ∧ Others T {a, b})) ∨ OneThree op T

theorem tammes28_rest {op : List (ℕ × ℕ × ℕ)} (cases : Cases28 op) {L L8 L9 L88 L3 : List (List (Triple 28))} (none : SNone 29 c0)
    (search : SSearchD c0 4 7 (faces :: L)) (search8 : SSearch8 c0 L8) (search9 : SSearchP c0 OneNine L9) (search88 : SSearchP c0 TwoEight L88)
    (search3 : SSearchP c0 (OneThree op) L3) (near : ∀ c : ℝ, c ≤ 773230262338064 / 10 ^ 15 → SNear c0 c edges faces prod (843 / 1000000)) (out : ∀ l ∈ L, SOut c0 l)
    (out8 : ∀ l ∈ L8, SOut c0 l) (out9 : ∀ l ∈ L9, SOut c0 l) (out88 : ∀ l ∈ L88, SOut c0 l) (out3 : ∀ l ∈ L3, SOut c0 l) : Tammes28 :=
  Rest28.tammes28 (left := L ++ (L8 ++ (L9 ++ (L88 ++ L3)))) (del := (843 / 1000000))
    { none := none
      search := five_searches search search8 search9 search88 search3 cases
      out := fun l hl => by
        rcases List.mem_append.mp hl with h | h
        · exact out l h
        rcases List.mem_append.mp h with h | h
        · exact out8 l h
        rcases List.mem_append.mp h with h | h
        · exact out9 l h
        rcases List.mem_append.mp h with h | h
        · exact out88 l h
        · exact out3 l h
      near := near
      unique := local_unique }

end N28
#print axioms N28.tammes28_rest
