import Tammes.RangeVerify
import Tammes.CertRow

/-! Exact interval dispatch. Each of the 27 alternatives gives the original
test for the very same side intervals. Any other combination uses that test
directly. All coefficients are read from the existing signed-row format. -/
noncomputable section
namespace Tammes.CertK.Range
open Blk (Sd Bk ins eW eb en eq bit ab)
open Row (Fr Rw Eo dn)
set_option maxHeartbeats 1000000

theorem Same.plus {i j a b x y z w : ℕ} (u : Same i j a x y) (v : Same i j b z w)
    (h : a+b ≤ 68719476735) : Same i j (a+b) (x+z) (y+w) :=
  ⟨u.left.plus v.left, u.right.plus v.right, by
    rw [digit_plus u.left v.left h, digit_plus u.right v.right h, u.val, v.val]⟩

theorem Same.times {i j a x y : ℕ} (u : Same i j a x y) (k : ℕ)
    (h : k*a ≤ 68719476735) : Same i j (k*a) (k*x) (k*y) :=
  ⟨u.left.times k, u.right.times k, by rw [digit_times u.left h, digit_times u.right h, u.val]⟩

theorem Same.cond {i j a x y z w : ℕ} (u : Same i j a x y) (v : Same i j a z w)
    (p : Prop) [Decidable p] : Same i j a (if p then x else z) (if p then y else w) := by
  split <;> assumption

def Form (E o : ℕ) (g : Sd → ℕ) := ∀ t, g t =
    eW E * (if bit E 2147483648 = true then t.AU else t.AL) +
    eb E * (if (Nat.beq o 1 = true ↔ bit E 4294967296 = true) then t.XU else t.XL)
    + en E * t.NU + eq E * (if bit E 8589934592 = true then t.QU else t.QL)

theorem Side.form {i j E o : ℕ} {s t : Sd} {g : Sd → ℕ} (u : Side i j s t)
    (f : Form E o g) (h : ab E ≤ 65535) :
    Same i j (ab E * 524287) (g s) (g t) := by
  change eW E + eb E + (en E + eq E) ≤ 65535 at h
  rw [f s,f t]
  have a := (u.au.cond u.al (bit E 2147483648 = true)).times (eW E) (by omega)
  have b := (u.xu.cond u.xl (Nat.beq o 1 = true ↔ bit E 4294967296 = true)).times (eb E) (by omega)
  have c := u.nu.times (en E) (by omega)
  have d := (u.qu.cond u.ql (bit E 8589934592 = true)).times (eq E) (by omega)
  have e := ((a.plus b (by omega)).plus c (by omega)).plus d (by omega)
  rw [show ab E * 524287 = eW E * 524287 + eb E * 524287 + en E * 524287 + eq E * 524287 by
    change (eW E + eb E + (en E + eq E)) * 524287 = _
    omega]
  exact e

theorem transfer {g0 g1 g2 : Sd → ℕ} {E0 E1 E2 o0 o1 o2 D x y z : ℕ}
    {k : Bk} {L : List Bk}
    (f0 : Form E0 o0 g0) (f1 : Form E1 o1 g1) (f2 : Form E2 o2 g2)
    (ha : ab E0 + (ab E1 + ab E2) ≤ 65535) (hd : D ≤ 34359738367)
    (ok : Restriction L x y z k) (h : hit g0 g1 g2 D k = true) :
    Row.loop g0 g1 g2 D x y z L = true := by
  have e : ((g0 k.a + (g1 k.b + g2 k.c) + D*k.one) &&& k.hi) = 0 := Nat.eq_of_beq_eq_true h
  induction L with
  | nil => rfl
  | cons b l ih =>
    have ih' := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    have pass : (g0 b.a + (g1 b.b + g2 b.c) + D*b.one) &&& ins x y z b = 0 := by
      apply Nat.eq_of_testBit_eq; intro p
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hp : (ins x y z b).testBit p with
      | false => simp
      | true =>
        obtain ⟨i,j,rfl,hj,u,a,c,d⟩ := ok b (List.mem_cons_self ..) p hp
        have v := (a.form f0 (by omega)).plus
          ((c.form f1 (by omega)).plus (d.form f2 (by omega)) (by omega)) (by omega)
        have w := v.plus (u.times D (by omega)) (by omega)
        have H := congrArg (fun r => r.testBit (36*j+35)) e
        simp only [Nat.testBit_and, hj, Bool.and_true, Nat.zero_testBit] at H
        rw [Bool.and_true, bit_digit _ _ _ (by decide), w.val, ← bit_digit _ _ _ (by decide)]
        exact H
    change Bool.rec (motive := fun _ => Bool)
      (Tammes.FaceK.and2 (Nat.beq ((g0 b.a + (g1 b.b + g2 b.c) + D*b.one) &&& ins x y z b) 0)
        (Row.loop g0 g1 g2 D x y z l)) (Row.loop g0 g1 g2 D x y z l)
      (Nat.beq (ins x y z b) 0) = true
    rw [pass, ih']
    cases Nat.beq (ins x y z b) 0 <;> rfl

def Cases {α : Type} (t : Tri α) (p : ℕ → α → Prop) : Prop :=
  p 2514944 t.lo ∧ p 12582912 t.mid ∧ p 12583526 t.hi

def Certified (t : Tab) : Prop :=
  Cases t.cut fun x a => Cases a fun y b => Cases b fun z k => Restriction t.src x y z k

theorem sel_ok {α : Type} {t : Tri α} {p : ℕ → α → Prop}
    {x : ℕ} {fallback : Bool} {f : α → Bool} (h : Cases t p)
    (e : sel x t fallback f = true) :
    fallback = true ∨ ∃ a, p x a ∧ f a = true := by
  unfold sel at e
  cases a : Nat.beq x 12582912 with
  | true => rw [a] at e; rw [Nat.eq_of_beq_eq_true a]; exact .inr ⟨_,h.2.1,e⟩
  | false =>
    rw [a] at e
    cases b : Nat.beq x 2514944 with
    | true => rw [b] at e; rw [Nat.eq_of_beq_eq_true b]; exact .inr ⟨_,h.1,e⟩
    | false =>
      rw [b] at e
      cases c : Nat.beq x 12583526 with
      | true => rw [c] at e; rw [Nat.eq_of_beq_eq_true c]; exact .inr ⟨_,h.2.2,e⟩
      | false => rw [c] at e; exact .inl e

theorem onTab_ok {g0 g1 g2 : Sd → ℕ} {E0 E1 E2 o0 o1 o2 D x y z : ℕ} {t : Tab}
    (ok : Certified t) (f0 : Form E0 o0 g0) (f1 : Form E1 o1 g1) (f2 : Form E2 o2 g2)
    (ha : ab E0 + (ab E1 + ab E2) ≤ 65535) (hd : D ≤ 34359738367)
    (h : onTab g0 g1 g2 D x y z t = true) :
    Row.loop g0 g1 g2 D x y z t.src = true := by
  unfold onTab at h
  rcases sel_ok ok h with h | ⟨a,ha',h⟩
  · exact h
  rcases sel_ok ha' h with h | ⟨b,hb,h⟩
  · exact h
  rcases sel_ok hb h with h | ⟨k,hk,h⟩
  · exact h
  exact transfer f0 f1 f2 ha hd hk h
end Tammes.CertK.Range
end
