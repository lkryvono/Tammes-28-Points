import Tammes.RangeLanes

/-! Reconstruct the columns at the live positions of the source block. A route is
untrusted. Its masks choose *whole* lanes, and the chosen index does not
depend on the column. -/
noncomputable section
namespace Tammes.CertK.Range

theorem fits_one (n m : ℕ) : Fits (m &&& rep n) 1 := by
  simpa using mask_fits n 1 m

theorem full_bits (n m i p : ℕ) (hp : p < 36) :
    (full n m).testBit (36*i+p) = (m &&& rep n).testBit (36*i) := by
  have h := fits_one n m
  have g := h.small (by decide) i
  have q := Nat.testBit_two_pow_sub_one (n := 36) (i := p)
  rw [bit_digit _ _ _ hp, show 36*i = 36*i+0 by omega, bit_digit _ _ _ (by decide)]
  unfold full
  rw [digit_times h (by decide)]
  rcases show digit (m &&& rep n) i = 0 ∨ digit (m &&& rep n) i = 1 by omega with e | e
  · simp [e]
  · rw [e, Nat.mul_one, show 68719476735 = 2^36 - 1 by rfl]
    simp [q, hp]

theorem move_digit (n s m i : ℕ) : ∃ j, j ≤ i ∧ ∀ x, digit (move n s m x) i = digit x j := by
  by_cases h : i < s
  · refine ⟨i, le_rfl, fun x => digit_ext fun p hp => ?_⟩
    simp only [move, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
      decide_eq_false (show ¬ 36*i+p ≥ 36*s by omega)]
    simp
  · refine ⟨if (m &&& rep n).testBit (36*(i-s)) then i-s else i, by split <;> omega, fun x => digit_ext fun p hp => ?_⟩
    simp only [move, Nat.testBit_xor, Nat.testBit_and (_ ^^^ _), Nat.testBit_shiftLeft,
      decide_eq_true (show 36*i+p ≥ 36*s by omega), Bool.true_and,
      show 36*i+p-36*s = 36*(i-s)+p by omega, full_bits n m (i-s) p hp]
    cases (m &&& rep n).testBit (36*(i-s)) <;> simp

theorem scatter_digit (n off : ℕ) (r : Route) (i : ℕ) (hi : i < n) :
    ∃ j, ∀ x, digit (scatter n off r x) i = digit x j := by
  induction r generalizing i with
  | nil =>
    refine ⟨off+i, fun x => digit_ext fun p hp => ?_⟩
    change ((x >>> (36*off)) % size n).testBit _ = _
    rw [size_bits, Nat.testBit_mod_two_pow, decide_eq_true (show 36*i+p < 36*n by omega), Bool.true_and, Nat.testBit_shiftRight, show 36*off+(36*i+p) = 36*(off+i)+p by omega]
  | cons a r ih =>
    obtain ⟨j,hj,h⟩ := move_digit n a.1 a.2 i
    obtain ⟨l,e⟩ := ih j (by omega)
    exact ⟨l, fun x => (h (scatter n off r x)).trans (e x)⟩

theorem masked_digit {n m i x y : ℕ} (hi : (m &&& rep n).testBit (36*i) = true)
    (he : (x &&& full n m) = (y &&& full n m)) : digit x i = digit y i := by
  apply digit_ext; intro p hp
  have H := congrArg (fun z => z.testBit (36*i+p)) he
  simpa only [Nat.testBit_and x, Nat.testBit_and y, full_bits n m i p hp, hi, Bool.and_true] using H

end Tammes.CertK.Range
end
