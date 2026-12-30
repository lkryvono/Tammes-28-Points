import Tammes.Model

/-! # The theorem for 28 points

The rational point table is `upstream/28/data/best.txt`, rounded to 12 decimals (Table 1 of the paper).

One point, number 20, is not fixed: it can be moved a little without coming too close to another point. The other 27 points form the
rigid core. -/

namespace N28
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 28 → Fin 3 → ℤ := ![
  ![688413304299, 162635656915, -706849888989], ![910043684552, -246936545813, 332930675289], ![585656571556, 809213786229, 46684348226],
  ![756578337184, 377153109825, 534176704334], ![73471472777, 266356183847, -961070406377], ![-860703429213, -237745401529, -450185218542],
  ![33535284878, 907050009474, 419685197478], ![-587708337784, -517169324642, 622201574531], ![539534213798, -803426934233, 251809438843],
  ![387561831325, -828705625800, -403785602354], ![-693608583568, -720266499622, -11104157941], ![-273264290145, -802199113258, -530851401449],
  ![-359689627728, -245697238651, -900142343535], ![-900529087252, 386165610420, -199808619287], ![-967195256286, -145347343454, 208344632683],
  ![494068804606, -157743715997, 854992945222], ![-85540368272, -992504675861, 87277223776], ![321608500686, 755687734439, -570529596345],
  ![-606193696038, 739778391728, 291988242942], ![-466981586221, 558694822787, -685411039538], ![870687039075, -365396133720, -329225979305],
  ![-167532218082, -128819594646, 977414174206], ![182022125070, 438524955768, 880093068461], ![-208652176882, 955872531279, -206813860826],
  ![303455556360, -361597742245, -881567806874], ![53440393019, -704826198842, 707364229955], ![-679853477338, 210907645468, 702365442227],
  ![958448276944, 267575289394, -98895727552]]

/-- `X` with the point `y` in place of the point number 20: the core of `X` and another point -/
def fill (X : Fin 28 → V) (y : V) : Fin 28 → V := fun i => if i = 20 then y else X i

/-- There is a configuration `X` of 28 unit vectors with largest inner product `c`; `c` lies in an interval of length `2·10⁻¹³`, the coordinates of
`X` are known up to `10⁻¹¹`, exactly 52 pairs have the inner product `c`, and none of these pairs contains the point number 20. The configurations
of 28 unit vectors whose inner products are at most `c` are, up to isometries and the numbering, exactly the following: the 27 points of `X` other
than number 20 (the core), together with a unit vector `y` whose inner products with the points of the core are at most `c`. All of them contain the
52 pairs with inner product `c`; in particular no 28 points have a larger least angle. -/
def Tammes28 : Prop := ∃ (c : ℝ) (X : Fin 28 → V),
  (773230262337863 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (773230262338064 / 10 ^ 15 : ℝ) ∧
  Sep c X ∧ (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  {p : Fin 28 × Fin 28 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 52 ∧
  (∀ i, i ≠ 20 → ⟪X 20, X i⟫ < c) ∧
  ∀ Y : Fin 28 → V, Sep c Y ↔ ∃ y : V, ‖y‖ = 1 ∧ (∀ i, i ≠ 20 → ⟪y, X i⟫ ≤ c) ∧ Congruent Y (fill X y)

end N28
