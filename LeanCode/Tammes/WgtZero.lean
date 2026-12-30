import Tammes.WgtCls2

/-! # Weighted stars: the price 0 needs no tree (worker B)

No face has a negative cost (`Cost.pos`) and the weights are natural numbers, so the weighted cost of a star is at least 0. For a word whose certified price is negative. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)
open WgtK (Wg Wo Wp)
variable {nv : ℕ} {c0 : ℝ} {G : Wg} {W : Wp}

theorem Wr_nonneg {T : Atlas nv} {p : Fin nv → Fin nv → ℝ} (r : T.Regular) (c : Cost T p) {v u : Fin nv} (e : T.edge v u) (w be ga : List ℕ) (al : ℕ) : 0 ≤ Wr T p v u w be ga al := by
  unfold Wr
  refine sum_nonneg fun i _ => ?_
  have h := lk_edge r e i
  have a := c.pos _ _ h
  have b : 0 ≤ p (lk T v u (i + 1)) (lk T v u i) := by rw [lk_succ]; exact c.pos _ _ (r.rev (r.corner h).uy)
  have d : 0 ≤ ∑ j ∈ range (nth w i), p (lk T v u i) (lk T (lk T v u i) v (2 + j)) := sum_nonneg fun j _ => c.pos _ _ (lk_edge r (r.rev h) _)
  positivity

theorem row_zero {d : ℕ} {r : Wo} (k : WgtK.woOK G d r = true) (hs : r.s = 0) : RowW c0 nv W G r := by
  intro T Y R g H C v u e hw
  have : (r.s : ℝ) ≤ Wr T (pc T c0 R g (pw W)) v u r.w r.be r.ga r.al := by rw [hs, Nat.cast_zero]; exact Wr_nonneg H.r C e _ _ _ _
  unfold WgtK.woOK at k
  simp only [and2_iff, all_iff, fast_force] at k
  obtain ⟨k0, k1, -⟩ := k
  have k0 : lng r.w = d + 4 := Nat.eq_of_beq_eq_true k0
  rw [len_eq] at k0
  have cl (i : ℕ) (hi : i < d + 4) : nth r.w i = cd T (lk T v u i) := by
    have := hw.2 i (by omega)
    unfold cd; rw [this, nth_eq]; rfl
  have cn (i : ℕ) : nth r.w (Nat.mod (Nat.add i 1) (Nat.add d 4)) = cd T (lk T v u (i + 1)) := by
    rw [lk_mod H.r e, hw.1, k0]; exact cl _ (Nat.mod_lt _ (Nat.succ_pos _))
  have cv : cd T v = d := by unfold cd; rw [hw.1, k0]; rfl
  refine this.trans (le_of_eq (Wr_eq H.r C e hw rfl (fun i hi => ?_) (fun i hi => ?_)))
  · have := Nat.eq_of_beq_eq_true (k1 i (by show i < d + 4; omega)).1
    rw [cl i (by omega), cn i] at this
    unfold wO; rw [this, cv]
  · have := Nat.eq_of_beq_eq_true (k1 i (by show i < d + 4; omega)).2
    rw [cl i (by omega)] at this
    unfold wF; rw [this, cv]

theorem rows_zero {d : ℕ} {l : List Wo} (k : allL (WgtK.woOK G d) l = true) (h : allL (fun r => Nat.beq r.s 0) l = true) : ∀ r ∈ l, WgtK.woOK G d r = true ∧ RowW c0 nv W G r := fun r hr =>
  ⟨allL_iff.mp k r hr, row_zero (allL_iff.mp k r hr) (Nat.eq_of_beq_eq_true (allL_iff.mp h r hr))⟩

end Tammes.Star
#print axioms Tammes.Star.rows_zero
