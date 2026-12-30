import Tammes.ClipMask

/-! A common position in the short table witnesses the numerical columns
and the intersection mask. Reapply the precise mask after the restriction. -/
noncomputable section
namespace Tammes.CertK.Clip
open Range (Side Cases digit bit_digit selected full plan scatter col
  fitB_ok masked_digit scatter_digit sideCols_ok Restriction)
open Blk (Bk Sd ins an fl cst)
set_option maxHeartbeats 1600000

def Preserves (m : ℕ) (b k : Bk) : Prop :=
  ∀ p, m.testBit p = true → ∃ i j, p = 36*i+35 ∧ k.hi.testBit (36*j+35) = true ∧
    Range.Same i j 1 b.one k.one ∧ Range.Same i j 34359869440 b.fu k.fu ∧
    Side i j b.a k.a ∧ Side i j b.b k.b ∧ Side i j b.c k.c ∧
    Range.Same i j 1073741823 b.a.R k.a.R ∧ Range.Same i j 1073741823 b.b.R k.b.R ∧
    Range.Same i j 1073741823 b.c.R k.c.R

def Covers (L : List Bk) (x y z : ℕ) (k : Bk) : Prop :=
  ∀ b ∈ L, shape b = true ∧ Preserves (ins x y z b) b k

def Certified (t : Range.Tab) : Prop :=
  Cases t.cut fun x a => Cases a fun y b => Cases b fun z k => Covers t.src x y z k

theorem verify_ok {b k : Bk} {off msk : ℕ} (h : verify b k off msk = true) :
    Preserves msk b k := by
  simp only [verify, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,hu⟩,ha⟩,hb⟩,hc⟩,ra⟩,rb⟩,rc⟩ := h
  intro p hp
  let n := b.one % 68719476735
  let m := msk >>> 35
  let a := full n m
  let r := plan b.one m
  let f := scatter n off r
  have e0 : msk = ((m &&& Range.rep n) <<< 35) := Nat.eq_of_beq_eq_true h0
  obtain ⟨i,hi,ep,hm⟩ := selected e0 hp
  obtain ⟨j,ej⟩ := scatter_digit n off r i hi
  have eq : ∀ c u v, col n (k.one % 68719476735) a f c u v = true → Range.Same i j c u v := by
    intro c u v H
    simp only [col, Bool.and_eq_true] at H
    exact ⟨fitB_ok H.1.1, fitB_ok H.1.2, (masked_digit hm (Nat.eq_of_beq_eq_true H.2)).trans (ej v)⟩
  refine ⟨i,j,ep,?_,eq _ _ _ h2,eq _ _ _ hu,sideCols_ok (eq _) ha,sideCols_ok (eq _) hb,
    sideCols_ok (eq _) hc,eq _ _ _ ra,eq _ _ _ rb,eq _ _ _ rc⟩
  have he : digit msk i = digit k.hi j := (masked_digit hm (Nat.eq_of_beq_eq_true h1)).trans (ej k.hi)
  rw [ep, bit_digit _ _ _ (by decide), he, ← bit_digit _ _ _ (by decide)] at hp
  exact hp

theorem run_ok {x y z : ℕ} {k : Bk} {L : List Bk} {off : ℕ}
    (h : run x y z k L off = true) : Covers L x y z k := by
  induction L generalizing off with
  | nil => intro b hb; simp at hb
  | cons a l ih =>
    simp only [run, Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with e | e
    · subst b; exact ⟨h.1.1, verify_ok h.1.2⟩
    · exact ih h.2 b e

theorem both_map {i j c a b : ℕ} (s : Range.Same i j c a b) (h : Both a i) : Both b j := by
  unfold Both at *
  rw [bit_digit _ _ _ (by decide), bit_digit _ _ _ (by decide), s.val,
    ← bit_digit _ _ _ (by decide), ← bit_digit _ _ _ (by decide)] at h
  exact h

theorem pass_map {i j x u v a b : ℕ} (hx : x < 16777216) (o : Range.Same i j 1 u v)
    (r : Range.Same i j 1073741823 a b) (h : Pass x u a i) : Pass x v b j := by
  rcases h with e | h
  · exact Or.inl e
  have bnd := fl_room hx
  exact Or.inr (both_map (r.plus (o.times (cst x) (by omega)) bnd) h)

/-- The short table with its final mask covers even those positions that
only the unshortened block test would have requested. -/
theorem restrict {x y z l m n : ℕ} {k : Bk} {L : List Bk}
    (hx : x < 16777216) (hy : y < 16777216) (hz : z < 16777216)
    (hl : l < 16777216) (hm : m < 16777216) (hn : n < 16777216)
    (a : Wider x l) (d : Wider y m) (e : Wider z n)
    (ok : Covers L l m n k) : Restriction L x y z { k with hi := mask x y z k } := by
  intro b hb p h
  obtain ⟨sh,keep⟩ := ok b hb
  obtain ⟨i,j,rfl,hj,o,u,A,B,C,r,s,t⟩ := keep p (widen sh hx hy hz hl hm hn a d e h)
  refine ⟨i,j,rfl,?_,o,A,B,C⟩
  change (mask x y z k).testBit (36*j+35) = true
  unfold mask
  cases FaceK.and2 (std x) (FaceK.and2 (std y) (std z)) with
  | true => exact hj
  | false =>
    obtain ⟨_,X,Y,Z,U⟩ := (active ..).mp h
    exact (active ..).mpr ⟨hj,pass_map hx o r X, pass_map hy o s Y, pass_map hz o t Z,both_map u U⟩

theorem hit_eq (f g h : Sd → ℕ) (D x y z : ℕ) (t : Range.Tab) :
    onClip f g h D x y z t =
      let k := slot z (slot y (slot x t.cut))
      Range.hit f g h D { k with hi := mask x y z k } := by
  unfold onClip
  dsimp only
  cases slot z (slot y (slot x t.cut))
  rfl

theorem onClip_ok {g0 g1 g2 : Sd → ℕ} {E0 E1 E2 o0 o1 o2 D x y z : ℕ} {t : Range.Tab}
    (ok : Certified t) (f0 : Range.Form E0 o0 g0) (f1 : Range.Form E1 o1 g1) (f2 : Range.Form E2 o2 g2)
    (ha : Blk.ab E0 + (Blk.ab E1 + Blk.ab E2) ≤ 65535) (hd : D ≤ 34359738367)
    (hx : x < 16777216) (hy : y < 16777216) (hz : z < 16777216)
    (h : onClip g0 g1 g2 D x y z t = true) : Row.loop g0 g1 g2 D x y z t.src = true := by
  obtain ⟨l,hl,a,h1⟩ := slot_ok x ok
  obtain ⟨m,hm,b,h2⟩ := slot_ok y h1
  obtain ⟨n,hn,c,h3⟩ := slot_ok z h2
  rw [hit_eq] at h
  exact Range.transfer f0 f1 f2 ha hd (restrict hx hy hz hl hm hn a b c h3) h

end Tammes.CertK.Clip
end
