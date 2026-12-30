import Tammes.RangeShift

/-! A restricted block covers the original positions selected by the interval mask.
The same index witnesses equality of all columns. Only these equalities, never
the computation of the route, enter the comparison of a weighted sum. -/
noncomputable section
namespace Tammes.CertK.Range
open Blk (Sd Bk ins)

structure Same (i j c x y : ℕ) : Prop where
  left : Fits x c
  right : Fits y c
  val : digit x i = digit y j

structure Side (i j : ℕ) (s t : Sd) : Prop where
  au : Same i j 524287 s.AU t.AU
  al : Same i j 524287 s.AL t.AL
  xu : Same i j 524287 s.XU t.XU
  xl : Same i j 524287 s.XL t.XL
  nu : Same i j 524287 s.NU t.NU
  qu : Same i j 524287 s.QU t.QU
  ql : Same i j 524287 s.QL t.QL

/-- Every position selected in an original block is tested at some position
of the restricted block, with room for all products in one lane. -/
def Covers (mask : ℕ) (b k : Bk) : Prop :=
  ∀ p, mask.testBit p = true → ∃ i j,
    p = 36*i+35 ∧ k.hi.testBit (36*j+35) = true ∧
    Same i j 1 b.one k.one ∧ Side i j b.a k.a ∧ Side i j b.b k.b ∧ Side i j b.c k.c

def Restriction (L : List Bk) (x y z : ℕ) (k : Bk) : Prop :=
  ∀ b ∈ L, Covers (ins x y z b) b k

theorem selected {mask n m p : ℕ} (e : mask = ((m &&& rep n) <<< 35))
    (hp : mask.testBit p = true) :
    ∃ i < n, p = 36*i+35 ∧ (m &&& rep n).testBit (36*i) = true := by
  rw [e, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff] at hp
  obtain ⟨h, hb⟩ := hp
  let i := (p-35) / 36
  let b := (p-35) % 36
  have eb : 36*i + b = p-35 := Nat.div_add_mod _ _
  have h1 := (fits_one n m).small (by decide) i
  have h0 : b = 0 := by
    have g := hb
    rw [← eb, bit_digit _ _ _ (show b < 36 from Nat.mod_lt _ (by decide))] at g
    by_contra hf
    have h2 : digit (m &&& rep n) i < 2 ^ b :=
      lt_of_le_of_lt h1 (Nat.one_lt_two_pow (by omega))
    rw [Nat.testBit_lt_two_pow h2] at g; contradiction
  have ep : 36*i = p-35 := by omega
  rw [← ep] at hb
  refine ⟨i, ?_, by omega, hb⟩
  by_contra! hni
  have hn : m &&& rep n < 2 ^ (36*i) := by
    apply lt_of_le_of_lt Nat.and_le_right
    rw [← size_bits]
    have a := rep_mul n
    have a' : size n ≤ size i := Nat.pow_le_pow_right (by decide : 0 < 68719476736) hni
    omega
  rw [Nat.testBit_lt_two_pow hn] at hb; contradiction

theorem fitB_ok {n c x : ℕ} (h : fitB n c x = true) : Fits x c := by
  have e : x &&& (rep n * c) = x := Nat.eq_of_beq_eq_true h
  exact e ▸ mask_fits n c x

theorem sideCols_ok {i j : ℕ} {p : ℕ → ℕ → Bool} {s t : Sd}
    (ok : ∀ u v, p u v = true → Same i j 524287 u v)
    (h : sideCols p s t = true) : Side i j s t := by
  simp only [sideCols, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h
  exact ⟨ok _ _ a, ok _ _ b, ok _ _ c, ok _ _ d, ok _ _ e, ok _ _ f, ok _ _ g⟩

theorem single_ok {b k : Bk} {off mask : ℕ} (h : single b k off mask = true) : Covers mask b k := by
  simp only [single, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,ha⟩,hb⟩,hc⟩ := h
  intro p hp
  let n := b.one % 68719476735
  let m := mask >>> 35
  let a := full n m
  let r := plan b.one m
  let f := scatter n off r
  have e0 : mask = ((m &&& rep n) <<< 35) := Nat.eq_of_beq_eq_true h0
  obtain ⟨i,hi,ep,hm⟩ := selected e0 hp
  obtain ⟨j,ej⟩ := scatter_digit n off r i hi
  have eq : ∀ c u v, col n (k.one % 68719476735) a f c u v = true → Same i j c u v := by
    intro c u v H
    simp only [col, Bool.and_eq_true] at H
    exact ⟨fitB_ok H.1.1, fitB_ok H.1.2, (masked_digit hm (Nat.eq_of_beq_eq_true H.2)).trans (ej v)⟩
  refine ⟨i,j,ep,?_,eq _ _ _ h2,sideCols_ok (eq _) ha,sideCols_ok (eq _) hb,sideCols_ok (eq _) hc⟩
  have he : digit mask i = digit k.hi j := (masked_digit hm (Nat.eq_of_beq_eq_true h1)).trans (ej k.hi)
  rw [ep, bit_digit _ _ _ (by decide), he, ← bit_digit _ _ _ (by decide)] at hp
  exact hp

theorem checkAt_ok {x y z : ℕ} {k : Bk} {L : List Bk} {off : ℕ}
    (h : checkAt x y z k L off = true) : Restriction L x y z k := by
  induction L generalizing off with
  | nil => intro b hb; simp at hb
  | cons a l ih =>
    simp only [checkAt, Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact single_ok h.1
    · exact ih h.2 b hb

end Tammes.CertK.Range
end
