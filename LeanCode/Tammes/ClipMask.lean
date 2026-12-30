import Tammes.ClipTest
import Tammes.RangeFace

/-! The mask of a smaller box uses a subset of the source lanes for a
containing box. Both comparisons in each 36-bit lane are unsigned.
The proof also covers arbitrary 24-bit fields outside the geometric domain. -/
noncomputable section
namespace Tammes.CertK.Clip
open Range (digit Fits Same digit_plus digit_times bit_digit fitB_ok selected Cases)
open Blk (Bk cst fl an ins)
set_option maxHeartbeats 1800000

/-- An interval for which every position required by x is present.
The middle entry of a table omits the intersection test entirely. -/
def Wider (x u : ℕ) : Prop :=
  u = 12582912 ∨ (x ≠ 12582912 ∧ u % 4096 ≤ x % 4096 ∧ x / 4096 ≤ u / 4096)

theorem slot_ok {α : Type} {t : Range.Tri α} {p : ℕ → α → Prop}
    (x : ℕ) (h : Cases t p) : ∃ u, u < 16777216 ∧ Wider x u ∧ p u (slot x t) := by
  unfold slot
  cases e : Nat.ble x 2519039 with
  | true =>
    rw [Nat.ble_eq] at e
    exact ⟨2514944, by decide, Or.inr (by omega), h.1⟩
  | false =>
    cases a : FaceK.and2 (Nat.ble 614 (Nat.land x 4095)) (Nat.ble x 12587007) with
    | false => exact ⟨12582912, by decide, Or.inl rfl, h.2.1⟩
    | true =>
      obtain ⟨hl,hu⟩ := and2_iff.mp a
      rw [Nat.ble_eq] at hl hu
      change 614 ≤ x &&& (2^12 - 1) at hl
      rw [Nat.and_two_pow_sub_one_eq_mod, show (2:ℕ)^12 = 4096 by rfl] at hl
      exact ⟨12583526, by decide, Or.inr (by omega), h.2.2⟩

def Both (v i : ℕ) : Prop :=
  v.testBit (36*i+17) = true ∧ v.testBit (36*i+35) = true

def Pass (x u r i : ℕ) : Prop := x = 12582912 ∨ Both (fl x u r) i

theorem an_iff (x u r p i : ℕ) :
    Both (an x u r p) i ↔ Pass x u r i ∧ Both p i := by
  unfold an Pass
  cases h : Nat.beq x 12582912 with
  | true => simp [Nat.eq_of_beq_eq_true h]
  | false =>
    have hx : x ≠ 12582912 := by intro e; subst x; contradiction
    simp [hx, Both, Nat.testBit_and]
    tauto

theorem active (x y z : ℕ) (b : Bk) (i : ℕ) :
    (ins x y z b).testBit (36*i+35) = true ↔
    b.hi.testBit (36*i+35) = true ∧ Pass x b.one b.a.R i ∧
      Pass y b.one b.b.R i ∧ Pass z b.one b.c.R i ∧ Both b.fu i := by
  let p := an x b.one b.a.R (an y b.one b.b.R (an z b.one b.c.R b.fu))
  have h : (ins x y z b).testBit (36*i+35) = true ↔ b.hi.testBit (36*i+35) = true ∧ Both p i := by
    change ((p &&& (p <<< 18)) &&& b.hi).testBit _ = true ↔ _
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftLeft,
      decide_eq_true (show 18 ≤ 36*i+35 by omega),show 36*i+35-18 = 36*i+17 by omega]
    simp only [Bool.and_eq_true, Bool.true_and, Both]
    tauto
  rw [h]
  dsimp only [p]
  rw [an_iff,an_iff,an_iff]

theorem digit_and (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  unfold digit
  rw [Range.size_bits, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    show 68719476736 = (2:ℕ)^36 by rfl, Nat.and_mod_two_pow]

theorem low_bound {n u r i : ℕ} (h : smallR n u r = true) (hu : Fits u 1)
    (hi : digit u i = 1) : digit r i % 262144 ≤ 4095 := by
  simp only [smallR, Bool.and_eq_true] at h
  have a := (fitB_ok h.2).small (by decide) i
  rw [digit_and, digit_times hu (by decide), hi, Nat.mul_one,
    show 262143 = (2:ℕ)^18 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod] at a
  exact a

theorem fl_room {x : ℕ} (hx : x < 16777216) : 1073741823 + cst x * 1 ≤ 68719476735 := by
  change 1073741823 + (131072 - x%4096 + 262144 * (126977 + x/4096)) * 1 ≤ _
  omega

theorem halves (a b : ℕ) (ha : a < 262144) (hb : b < 262144) :
    ((a + 262144*b)/131072 % 2 = 1 ∧ (a + 262144*b)/34359738368 % 2 = 1) ↔
    131072 ≤ a ∧ 131072 ≤ b := by
  have h : (a + 262144*b)/131072 = a/131072 + 2*b := by omega
  have k : (a + 262144*b)/34359738368 = b/131072 := by omega
  rw [h,k,Nat.add_mul_mod_self_left]
  rw [Nat.mod_eq_of_lt (by omega : a/131072 < 2),Nat.mod_eq_of_lt (by omega : b/131072 < 2)]
  omega

theorem flags {x u r i : ℕ} (hx : x < 16777216) (hu : Fits u 1) (hi : digit u i = 1)
    (hr : Fits r 1073741823) (hlo : digit r i % 262144 ≤ 4095) :
    Both (fl x u r) i ↔ x % 4096 ≤ digit r i % 262144 ∧
      4095 ≤ digit r i / 262144 + x / 4096 := by
  have hm := hr.small (by decide) i
  have hc := fl_room hx
  unfold Both
  rw [bit_digit _ _ _ (by decide), bit_digit _ _ _ (by decide)]
  change (digit (r + cst x * u) i).testBit 17 = true ∧
      (digit (r + cst x * u) i).testBit 35 = true ↔ _
  rw [digit_plus hr (hu.times _) hc, digit_times hu (by omega : cst x * 1 ≤ 68719476735),
    hi, Nat.mul_one, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_iff, decide_eq_true_iff]
  rw [show cst x = 131072 - x%4096 + 262144 * (126977 + x/4096) by rfl,
    show (2:ℕ)^17 = 131072 by rfl, show (2:ℕ)^35 = 34359738368 by rfl]
  have h0 : 0 ≤ x / 4096 := Nat.zero_le _
  have h1 : x / 4096 ≤ 4095 := by omega
  have h2 : 131072 - x%4096 + x%4096 = 131072 := by omega
  let a := digit r i % 262144 + (131072 - x%4096)
  let b := digit r i / 262144 + (126977 + x/4096)
  have ha : a < 262144 := by dsimp [a]; omega
  have hb : b < 262144 := by dsimp [b]; omega
  have he : digit r i + (131072 - x%4096 + 262144 * (126977 + x/4096)) =
      a + 262144*b := by dsimp [a,b]; omega
  rw [he, halves a b ha hb]
  dsimp [a,b]
  omega

theorem widen_one {n x v u r i : ℕ} (hx : x < 16777216) (hv : v < 16777216)
    (hw : Wider x v) (hu : Fits u 1) (hi : digit u i = 1)
    (hr : smallR n u r = true) (h : Pass x u r i) : Pass v u r i := by
  rcases hw with e | ⟨ne,a,b⟩
  · exact Or.inl e
  have r1 := low_bound hr hu hi
  simp only [smallR, Bool.and_eq_true] at hr
  have r0 := fitB_ok hr.1
  obtain ⟨l,s⟩ := (flags hx hu hi r0 r1).mp (h.resolve_left ne)
  exact Or.inr ((flags hv hu hi r0 r1).mpr ⟨a.trans l, by omega⟩)

/-- Every selected position is a top bit. Enlarging any of the three
intervals keeps that bit selected. -/
theorem widen {x y z l m n : ℕ} {b : Bk} {p : ℕ} (sb : shape b = true)
    (hx : x < 16777216) (hy : y < 16777216) (hz : z < 16777216)
    (hl : l < 16777216) (hm : m < 16777216) (hn : n < 16777216)
    (a : Wider x l) (d : Wider y m) (e : Wider z n)
    (h : (ins x y z b).testBit p = true) : (ins l m n b).testBit p = true := by
  simp only [shape, Bool.and_eq_true] at sb
  obtain ⟨⟨⟨⟨sh,u⟩,r⟩,s⟩,t⟩ := sb
  have hh : b.hi.testBit p = true := by
    let q := an x b.one b.a.R (an y b.one b.b.R (an z b.one b.c.R b.fu))
    change ((q &&& (q <<< 18)) &&& b.hi).testBit p = true at h
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  obtain ⟨i,_,rfl,hi⟩ := selected (Nat.eq_of_beq_eq_true sh) hh
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  have hu := fitB_ok u
  have ho : digit b.one i = 1 := by
    have h1 := hu.small (by decide) i
    have h2 := hi.1
    rw [show 36*i = 36*i+0 by omega, bit_digit _ _ _ (by decide)] at h2
    by_contra hf
    rw [show digit b.one i = 0 by omega] at h2
    contradiction
  obtain ⟨hb,A,B,C,F⟩ := (active ..).mp h
  exact (active ..).mpr ⟨hb, widen_one hx hl a hu ho r A, widen_one hy hm d hu ho s B,
    widen_one hz hn e hu ho t C,F⟩

end Tammes.CertK.Clip
end
