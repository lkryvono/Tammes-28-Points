import N28.Final
import N28.EndT
import Tammes.LocFill

/-! # 28 points: triangulations that lead to the reference (workers D and F, from N29/Flip.lean)

Three triangulations contain configurations next to the best one: that of the reference (number 5) and two that differ from it by one or two exchanged edges (numbers 44907 and 0). The two are not excluded for
inner products up to `c0`; it is proved that each of their configurations with inner products up to the best value agrees with the reference (`Good28`). `tammes28_good` is the last step of the proof with `Good28` in
the place of `SOut c0`; the statement of the main theorem is the same. -/

namespace N28
open Tammes Tammes.CertK Hull27

/-- every configuration with the triangulation `l` and inner products up to the best value agrees with the best one on the core -/
def Good28 (l : List (Triple 28)) : Prop := ∀ (c : ℝ) (X : Fin 28 → V), IsX c X → SEnd c0 c l (Core X)

theorem IsX.le_chi {c : ℝ} {X : Fin 28 → V} (H : IsX c X) : c ≤ 773230262338064 / 10 ^ 15 := by exact_mod_cast H.hi

/-- a triangulation that is excluded -/
theorem good_of_out {l : List (Triple 28)} (h : SOut c0 l) : Good28 l := fun _ _ H => h.toEnd (c_le_c0 H.le_chi)

/-- another numbering, or the mirror image -/
theorem Good28.same {l t : List (Triple 28)} (h : Good28 t) (e : Same l t) : Good28 l := fun c X H Y T R g σ s r m S => by
  obtain ⟨σ', S' | S'⟩ := e T σ S
  · exact h c X H Y T R g σ' s r m S'
  · exact h c X H Y T.flip _ _ σ' s r.flip (m.flip r) S'

/-- from a tree of boxes that ends in the box `R`, and the neighbourhood of the reference for this box -/
theorem good_of_leaf {t : List (Triple 28)} {B R : ℕ} (root : rootOK 28 B = true) (into0 : Into c0 t B [R])
    (near : ∀ (c : ℝ) (X : Fin 28 → V), IsX c X → ∀ (Y : Fin 28 → V) (σ : Equiv.Perm (Fin 28)), Sep c Y → Rz c0 t R Y σ → ∃ τ : Equiv.Perm (Fin 28), Near edges faces prod (843 / 1000000) (Y ∘ τ)) : Good28 t :=
  fun c X H Y T Q g σ s r m S => by
  have cc := c_le_c0 H.le_chi
  obtain ⟨σ', k⟩ := (Same.refl t).start c0_lt_one root (s.mono cc) r m S
  obtain ⟨B', hB, σ'', k⟩ := into0 Y σ' (s.mono cc) k
  rw [List.mem_singleton.mp hB] at k
  obtain ⟨τ, n⟩ := near c X H Y σ'' s k
  obtain ⟨A, e⟩ := local_unique c X H _ (s.comp τ) n
  exact ⟨A, τ, e⟩

/-- the box `R` of the triangulation `t` leads to the neighbourhood of the reference, for products up to the best value -/
def Leads (t : List (Triple 28)) (R : ℕ) : Prop :=
  ∀ (c : ℝ) (X : Fin 28 → V), IsX c X → ∀ (Y : Fin 28 → V) (σ : Equiv.Perm (Fin 28)), Sep c Y → Rz c0 t R Y σ → ∃ τ : Equiv.Perm (Fin 28), Near edges faces prod (843 / 1000000) (Y ∘ τ)

/-- from a tree of boxes that ends in boxes that lead to the neighbourhood of the reference -/
theorem good_of_leaves {t : List (Triple 28)} {B : ℕ} {Rs : List ℕ} (root : rootOK 28 B = true) (into0 : Into c0 t B Rs) (near : ∀ R ∈ Rs, Leads t R) : Good28 t :=
  fun c X H Y T Q g σ s r m S => by
  have cc := c_le_c0 H.le_chi
  obtain ⟨σ', k⟩ := (Same.refl t).start c0_lt_one root (s.mono cc) r m S
  obtain ⟨B', hB, σ'', k⟩ := into0 Y σ' (s.mono cc) k
  obtain ⟨τ, n⟩ := near B' hB c X H Y σ'' s k
  obtain ⟨A, e⟩ := local_unique c X H _ (s.comp τ) n
  exact ⟨A, τ, e⟩

theorem tammes28_of_good {left : List (List (Triple 28))} (none : SNone 29 c0) (search : SSearch c0 (faces :: left)) (good : ∀ l ∈ left, Good28 l)
    (near : ∀ c : ℝ, c ≤ 773230262338064 / 10 ^ 15 → SNear c0 c edges faces prod (843 / 1000000)) : Tammes28 := by
  refine tammes28_of_unique fun c X h Y hY => ?_
  refine end_of_cases (G := Core X) none (exists_hull.hull c0_nonneg c0_lt_one) search (fun M hM => ?_) (c_le_c0 h.le_chi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact (near c h.le_chi).nears.toEnd (fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        obtain ⟨R, e⟩ := local_unique c X h Y s n
        exact ⟨R, Equiv.refl _, e⟩) fun Y τ ⟨R, σ, e⟩ => ⟨R, σ.trans τ, e⟩
  · exact good M hM c X h

/-- **`tammes28_rest` with `Good28` in the place of `SOut c0`** -/
theorem tammes28_good {op : List (ℕ × ℕ × ℕ)} (cases : Cases28 op) {L L8 L9 L88 L3 : List (List (Triple 28))} (none : SNone 29 c0)
    (search : SSearchD c0 4 7 (faces :: L)) (search8 : SSearch8 c0 L8) (search9 : SSearchP c0 OneNine L9) (search88 : SSearchP c0 TwoEight L88)
    (search3 : SSearchP c0 (OneThree op) L3) (near : ∀ c : ℝ, c ≤ 773230262338064 / 10 ^ 15 → SNear c0 c edges faces prod (843 / 1000000)) (out : ∀ l ∈ L, Good28 l)
    (out8 : ∀ l ∈ L8, Good28 l) (out9 : ∀ l ∈ L9, Good28 l) (out88 : ∀ l ∈ L88, Good28 l) (out3 : ∀ l ∈ L3, Good28 l) : Tammes28 :=
  tammes28_of_good (left := L ++ (L8 ++ (L9 ++ (L88 ++ L3)))) none (five_searches search search8 search9 search88 search3 cases) (fun l hl => by
    rcases List.mem_append.mp hl with h | h
    · exact out l h
    rcases List.mem_append.mp h with h | h
    · exact out8 l h
    rcases List.mem_append.mp h with h | h
    · exact out9 l h
    rcases List.mem_append.mp h with h | h
    · exact out88 l h
    · exact out3 l h) near

end N28
#print axioms N28.tammes28_good
#print axioms N28.good_of_leaf
