import Tammes.RangeTest
import Tammes.CertBlk

/-! A word is a string of 36-bit lanes. Bounds on every low part imply linearity
of projection to a lane, up to the no-carry threshold. -/
noncomputable section
namespace Tammes.CertK.Range

def digit (x i : ℕ) := (x / size i) % 68719476736
def Fits (x c : ℕ) := ∀ i, x % size i ≤ rep i * c

theorem size_bits (i : ℕ) : size i = 2 ^ (36 * i) := by
  rw [pow_mul]; rfl
theorem size_pos (i : ℕ) : 0 < size i := by rw [size_bits]; exact Nat.two_pow_pos _
theorem step_size (i : ℕ) : size (i+1) = size i * 68719476736 := pow_succ _ _
theorem rep_mul (i : ℕ) : rep i * 68719476735 + 1 = size i := by
  induction i with
  | zero => rfl
  | succ i h =>
    have e : size (i+1) - 1 = (rep i + size i) * 68719476735 := by rw [step_size]; omega
    unfold rep
    rw [e, Nat.mul_div_cancel _ (by decide)]
    rw [← e]; exact Nat.sub_add_cancel (size_pos _)
theorem rep_small {c : ℕ} (hc : c ≤ 68719476735) (i : ℕ) : rep i * c < size i :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) (by have := rep_mul i; omega)

theorem low_rep (n i : ℕ) : rep n % size i = rep (min n i) := by
  induction n with
  | zero => simp [show rep 0 = 0 by rfl]
  | succ n ih =>
    by_cases h : n+1 ≤ i
    · rw [min_eq_left h, Nat.mod_eq_of_lt]
      have e : size (n+1) ≤ size i := Nat.pow_le_pow_right (by decide : 0 < 68719476736) h
      have := rep_mul (n+1); omega
    · have h' : i ≤ n := by omega
      have hn : rep (n+1) = rep n + size n := by
        have h0 := rep_mul n; have h1 := rep_mul (n+1); rw [step_size] at h1; omega
      rw [hn, Nat.add_mod, Nat.mod_eq_zero_of_dvd (show size i ∣ size n from Nat.pow_dvd_pow 68719476736 h'), add_zero, Nat.mod_mod, ih, min_eq_right h', min_eq_right (by omega)]

theorem mask_fits (n c x : ℕ) :
    Fits (x &&& (rep n * c)) c := by
  intro i
  have he : (x &&& (rep n * c)) % size i ≤ (rep n * c) % size i := by
    rw [size_bits, Nat.and_mod_two_pow]; exact Nat.and_le_right
  apply he.trans
  rw [Nat.mul_mod, low_rep]
  apply (Nat.mod_le ..).trans
  refine Nat.mul_le_mul ?_ (Nat.mod_le ..)
  have h : size (min n i) ≤ size i := Nat.pow_le_pow_right (by decide : 0 < 68719476736) (min_le_right ..)
  have a := rep_mul (min n i); have b := rep_mul i; omega

theorem Fits.plus {x y c d : ℕ} (hx : Fits x c) (hy : Fits y d) :
    Fits (x+y) (c+d) := by
  intro i; rw [Nat.add_mod, Nat.mul_add]
  exact (Nat.mod_le ..).trans (Nat.add_le_add (hx i) (hy i))

theorem Fits.times {x c : ℕ} (h : Fits x c) (k : ℕ) : Fits (k*x) (k*c) := by
  intro i; rw [Nat.mul_mod, Nat.mul_left_comm (rep i)]
  exact (Nat.mod_le ..).trans (Nat.mul_le_mul (Nat.mod_le ..) (h i))

theorem low_next (x i : ℕ) :
    x % size (i+1) = x % size i + size i * digit x i := Nat.mod_pow_succ
theorem Fits.small {x c : ℕ} (h : Fits x c) (hc : c ≤ 68719476735) (i : ℕ) :
    digit x i ≤ c := by
  have e := h (i+1)
  rw [low_next, show rep (i+1) = rep i + size i by
    have a := rep_mul i; have b := rep_mul (i+1); rw [step_size] at b; omega, Nat.add_mul] at e
  have he : size i * digit x i < size i * (c+1) := by
    rw [Nat.mul_succ]; have := rep_small hc i; omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left he)

theorem digit_plus {x y c d : ℕ} (hx : Fits x c) (hy : Fits y d) (w : c+d ≤ 68719476735) (i : ℕ) :
    digit (x+y) i = digit x i + digit y i := by
  have eq (j : ℕ) : (x+y) % size j = x % size j + y % size j := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt]
    apply lt_of_le_of_lt (Nat.add_le_add (hx j) (hy j))
    rw [← Nat.mul_add]; exact rep_small w j
  have e := eq (i+1)
  rw [low_next, low_next, low_next, eq i] at e
  apply Nat.eq_of_mul_eq_mul_left (size_pos i)
  rw [Nat.mul_add]; omega

theorem digit_times {x c k : ℕ} (hx : Fits x c) (w : k*c ≤ 68719476735) (i : ℕ) :
    digit (k*x) i = k * digit x i := by
  have eq (j : ℕ) : (k*x) % size j = k * (x % size j) := by
    rw [← Nat.mul_mod_mod, Nat.mod_eq_of_lt]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left k (hx j))
    rw [Nat.mul_left_comm]; exact rep_small w j
  have e := eq (i+1)
  rw [low_next, low_next, eq i, Nat.mul_add, Nat.mul_left_comm k (size i)] at e
  exact Nat.eq_of_mul_eq_mul_left (size_pos i) (by omega)

theorem bit_digit (x i p : ℕ) (hp : p < 36) :
    x.testBit (36*i+p) = (digit x i).testBit p := by
  unfold digit
  rw [size_bits, ← Nat.shiftRight_eq_div_pow, show 68719476736 = 2 ^ 36 by rfl,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hp, Bool.true_and]

theorem digit_ext {x y i j : ℕ}
    (h : ∀ p < 36, x.testBit (36*i+p) = y.testBit (36*j+p)) :
    digit x i = digit y j := by
  apply Nat.eq_of_testBit_eq; intro p
  by_cases hp : p < 36
  · rw [← bit_digit _ _ _ hp, ← bit_digit _ _ _ hp]; exact h p hp
  · unfold digit
    rw [show 68719476736 = 2 ^ 36 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      decide_eq_false hp, Bool.false_and, Bool.false_and]

end Tammes.CertK.Range
end
