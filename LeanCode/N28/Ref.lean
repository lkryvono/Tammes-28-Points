import Tammes.RefCase
import Tammes.Angles
import N28.RefData
import N28.Base

/-! # 28 points: the reference configuration exists

`refData` describes the 27 points of the core. The free point, number 20, is a rational unit vector near the table.
Everything in `Tammes28` except the uniqueness. -/

noncomputable section
namespace N28
open Finset Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- the 52 contacts -/
def contacts : List (ℕ × ℕ) := [(0, 4), (0, 24), (0, 27), (1, 3), (1, 8), (1, 15), (1, 27), (2, 3), (2, 6), (2, 17), (2, 27), (3, 22), (3, 27), (4, 12),
  (4, 17), (4, 19), (4, 24), (5, 10), (5, 12), (5, 13), (5, 14), (6, 18), (6, 22), (6, 23), (7, 10), (7, 14), (7, 21), (7, 25),
  (8, 9), (8, 16), (8, 25), (9, 11), (9, 24), (10, 11), (10, 14), (10, 16), (11, 12), (11, 16), (12, 24), (13, 14), (13, 18), (13, 19),
  (14, 26), (15, 21), (15, 22), (17, 23), (18, 23), (18, 26), (19, 23), (21, 22), (21, 25), (21, 26)]

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 52 contacts, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 28 → V) : Prop := IsRef table contacts [] 773230262337863 773230262338064 c X

/-- the numbers of the points of the core -/
def lab : Fin 27 → Fin 28 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27]
/-- the inverse of `lab` -/
def pos : Fin 28 → Fin 27 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0, 20, 21, 22, 23, 24, 25, 26]

def z20 : V := WithLp.toLp 2 ![375106413344900000000000000 / 430816581056970367308531717, -2676118122031503755754960811 / 7323881877968496244245039189, -2411212183588300000000000000 / 7323881877968496244245039189]

theorem z20_norm : ‖z20‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]; simp only [z20, Real.norm_eq_abs, sq_abs]
  simp; norm_num
theorem z20_tab : ∀ m, |z20 m - (table 20 m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
  have e : table 20 = ![870687039075, -365396133720, -329225979305] := rfl
  intro m; rw [e, abs_lt]; fin_cases m <;> constructor <;> norm_num [z20]

theorem table_eq : ∀ (i : Fin 27) (m : Fin 3), table (lab i) m = at2 refData.T i m := by decide +kernel
theorem core : ∃ (c : ℝ) (Y : Fin 27 → V), IsRef (fun i => table (lab i)) refData.K [] 773230262337863 773230262338064 c Y :=
  refData.exists_ref refData_ok (N := 27) rfl table_eq

theorem lab_pos : ∀ i : Fin 28, i ≠ 20 → lab (pos i) = i := by decide
theorem con_core : ∀ i j : Fin 28, ((i : ℕ), (j : ℕ)) ∈ contacts → i ≠ 20 ∧ j ≠ 20 ∧ ((pos i : ℕ), (pos j : ℕ)) ∈ refData.K := by decide +kernel
theorem sep_core : ∀ i j : Fin 28, (i < j ∧ ((i : ℕ), (j : ℕ)) ∉ contacts ∧ (i ≠ 20 ∧ j ≠ 20)) →
    pos i < pos j ∧ ((pos i : ℕ), (pos j : ℕ)) ∉ refData.K := by decide +kernel
theorem sep_free : ∀ i j : Fin 28, i < j → (i = 20 ∨ j = 20) → tp table i j ≤ 773188 * 10 ^ 18 := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 28 → V), IsX c X := by
  obtain ⟨c, Y, H⟩ := core
  let X (i : Fin 28) : V := if i = 20 then z20 else Y (pos i)
  have xz : X 20 = z20 := rfl
  have xc {i : Fin 28} (a : i ≠ 20) : X i = Y (pos i) := by simp only [X, if_neg a]
  have sph : OnSphere X := by
    intro i
    by_cases a : i = 20
    · rw [a, xz, z20_norm]
    rw [xc a]; exact H.sph _
  have tab : ∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
    intro i m
    by_cases a : i = 20
    · rw [a, xz]; exact z20_tab m
    have := H.tab (pos i) m
    rw [lab_pos i a] at this
    rw [xc a]; exact this
  refine ⟨c, X, H.lo, H.hi, sph, tab, fun i j h => ?_, fun i j ij h _ => ?_⟩
  · obtain ⟨a, b, k⟩ := con_core i j h
    rw [xc a, xc b]; exact H.con _ _ k
  · by_cases f : i = 20 ∨ j = 20
    · have p := (abs_le.mp (prod_near sph tab i j)).2
      have t : (tp table i j : ℝ) ≤ 773188 * 10 ^ 18 := by exact_mod_cast sep_free i j ij f
      have l := H.lo
      norm_num at p l t ⊢
      linarith
    · push Not at f
      obtain ⟨lt, k⟩ := sep_core i j ⟨ij, h, f⟩
      rw [xc f.1, xc f.2]; exact H.sep _ _ lt k (by simp)

variable {c : ℝ} {X : Fin 28 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.ncard (H : IsX c X) : {p : Fin 28 × Fin 28 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 52 := IsRef.card H id (by decide) (by decide +kernel)
theorem no_contact : ∀ i : Fin 28, ¬ IsRef.In contacts 20 i := by decide
theorem IsX.free (H : IsX c X) : ∀ i, i ≠ 20 → ⟪X 20, X i⟫ < c :=
  fun i h => lt_of_le_of_ne (H.pair h.symm (by simp [IsRef.In])).1 fun e => no_contact i ((H.pair h.symm (by simp [IsRef.In])).2.mp e)

/-- the configurations of the theorem have inner products at most `c` -/
theorem IsX.fill (H : IsX c X) {y : V} (h1 : ‖y‖ = 1) (a : ∀ i, i ≠ 20 → ⟪y, X i⟫ ≤ c) : Sep c (fill X y) := by
  refine ⟨fun i => ?_, fun i j ij => ?_⟩
  · unfold N28.fill; split_ifs
    · exact h1
    · exact H.sph i
  · unfold N28.fill
    split_ifs with a1 a2 a3
    · exact absurd (a1.trans a2.symm) ij
    · exact a j a2
    · rw [real_inner_comm]; exact a i a1
    · exact H.sepc.2 i j ij

/-- The theorem follows from the uniqueness of the core: a configuration `Y` with inner products at most `c` agrees with `X` on the core, after an
isometry and a numbering. -/
theorem tammes28_of_unique (u : ∀ (c : ℝ) (X : Fin 28 → V), IsX c X → ∀ Y : Fin 28 → V, Sep c Y →
    ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 28)), ∀ i, i ≠ 20 → R (Y (σ i)) = X i) : Tammes28 := by
  obtain ⟨c, X, H⟩ := exists_X
  refine ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.ncard, H.free, fun Y => ⟨fun s => ?_, ?_⟩⟩
  · obtain ⟨R, σ, e⟩ := u c X H Y s
    have p {i j : Fin 28} (ij : i ≠ j) : ⟪R (Y (σ i)), R (Y (σ j))⟫ ≤ c := by
      rw [LinearIsometryEquiv.inner_map_map]; exact s.2 _ _ (σ.injective.ne ij)
    refine ⟨R (Y (σ 20)), by rw [LinearIsometryEquiv.norm_map]; exact s.1 _, fun i a => ?_, R.symm, σ.symm, fun i => ?_⟩
    · rw [← e i a]; exact p (Ne.symm a)
    · have : N28.fill X (R (Y (σ 20))) (σ.symm i) = R (Y i) := by
        unfold N28.fill
        split_ifs with a
        · rw [← a, Equiv.apply_symm_apply]
        · rw [← e _ a, Equiv.apply_symm_apply]
      rw [this, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨y, h1, a, cg⟩
    exact Angles.Sep.congruent (H.fill h1 a) cg

end N28
#print axioms N28.tammes28_of_unique
