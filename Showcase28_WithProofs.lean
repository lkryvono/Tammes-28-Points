import Tammes.LeastDistance
import N28.Proof

/-!
# The Tammes problem for 28 points

How should we place `N` points on the unit sphere of `ℝ³` so that the least distance between two
of them is as large as possible? We measure distance on the sphere by the angle between the
position vectors. For `N = 28` the greatest possible least distance is `39.3551435688…°`.
Up to orthogonal transformations and relabelling, all best configurations have 27 points in
common. The last point can move in a small region (`tammes_28_points`).

The definitions and the statement are the same as in `Showcase28.lean`. The proof translates
`N28.tammes28` from inner products to angular distances using `Tammes.LeastDistance`.
This file imports only the parts of Mathlib used in the proof.
-/

noncomputable section

namespace Tammes28

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-eight points on the unit sphere. The points have the labels `0, …, 27`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 28 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- We measure the distance on the unit sphere by the angle between the vectors `x` and `y`,
in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration is the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 28 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other if their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 28 → Point) (i j : Fin 28) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 28)` is the type of the permutations of the
labels `0, …, 27`. -/
def Congruent (Y Z : Fin 28 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 28)),
    ∀ i, Y i = U (Z (σ i))

/-! ## The free point -/

/-- The labels of the 27 points of the rigid core are all labels except 20. The point with the label 20
is called the free point. -/
def core : Set (Fin 28) :=
  {i | i ≠ 20}

/-- The allowed positions of the free point are the points `y` of the unit sphere whose
distance from every point of the core of `Z` is at least the least distance of `Z`. -/
def freeRegion (Z : Fin 28 → Point) : Set Point :=
  {y | ‖y‖ = 1 ∧ ∀ i ∈ core, leastDistance Z ≤ angularDistance y (Z i)}

/-- The configuration `Z` with the free point at `y`. The points of the core remain where they are. -/
def moveFreePoint (Z : Fin 28 → Point) (y : Point) : Fin 28 → Point :=
  fun i => if i = 20 then y else Z i

/-- `Z` is a configuration with the greatest possible least distance, and it is unique except for
the place of the free point.

* The free point can move. All points `y` of the sphere at a (Euclidean) distance of at
  most `0.00004` from `Z 20` belong to `freeRegion Z`.
* No configuration has a greater least distance than `Z`, and the configurations `Y` with the same
  least distance are exactly the congruent copies of the configurations that consist of the core
  of `Z` and of a point `y` of `freeRegion Z`. -/
def IsMaximizerWithFreePoint (Z : Fin 28 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y, ‖y‖ = 1 → ‖y - Z 20‖ ≤ 1 / 25000 → y ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔ ∃ y ∈ freeRegion Z, Congruent Y (moveFreePoint Z y))

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Twenty-eight points with explicit decimal coordinates, which approximate one of the maximizers.
Lean reads the decimals as exact rational numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₂₇]` is the family with the entries
`x₀, …, x₂₇`. -/
def X₀ : Fin 28 → Point :=
  ![!₂[ 0.688413304299,  0.162635656915, -0.706849888989],
    !₂[ 0.910043684552, -0.246936545813,  0.332930675289],
    !₂[ 0.585656571556,  0.809213786229,  0.046684348226],
    !₂[ 0.756578337184,  0.377153109825,  0.534176704334],
    !₂[ 0.073471472777,  0.266356183847, -0.961070406377],
    !₂[-0.860703429213, -0.237745401529, -0.450185218542],
    !₂[ 0.033535284878,  0.907050009474,  0.419685197478],
    !₂[-0.587708337784, -0.517169324642,  0.622201574531],
    !₂[ 0.539534213798, -0.803426934233,  0.251809438843],
    !₂[ 0.387561831325, -0.828705625800, -0.403785602354],
    !₂[-0.693608583568, -0.720266499622, -0.011104157941],
    !₂[-0.273264290145, -0.802199113258, -0.530851401449],
    !₂[-0.359689627728, -0.245697238651, -0.900142343535],
    !₂[-0.900529087252,  0.386165610420, -0.199808619287],
    !₂[-0.967195256286, -0.145347343454,  0.208344632683],
    !₂[ 0.494068804606, -0.157743715997,  0.854992945222],
    !₂[-0.085540368272, -0.992504675861,  0.087277223776],
    !₂[ 0.321608500686,  0.755687734439, -0.570529596345],
    !₂[-0.606193696038,  0.739778391728,  0.291988242942],
    !₂[-0.466981586221,  0.558694822787, -0.685411039538],
    !₂[ 0.870687039075, -0.365396133720, -0.329225979305],
    !₂[-0.167532218082, -0.128819594646,  0.977414174206],
    !₂[ 0.182022125070,  0.438524955768,  0.880093068461],
    !₂[-0.208652176882,  0.955872531279, -0.206813860826],
    !₂[ 0.303455556360, -0.361597742245, -0.881567806874],
    !₂[ 0.053440393019, -0.704826198842,  0.707364229955],
    !₂[-0.679853477338,  0.210907645468,  0.702365442227],
    !₂[ 0.958448276944,  0.267575289394, -0.098895727552]]

/-- The 52 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. The label 20 of the free point does not occur. This point touches no other point in this configuration. -/
def contacts : List (Fin 28 × Fin 28) :=
  [(0, 4), (0, 24), (0, 27), (1, 3), (1, 8), (1, 15), (1, 27), (2, 3), (2, 6), (2, 17), (2, 27),
   (3, 22), (3, 27), (4, 12), (4, 17), (4, 19), (4, 24), (5, 10), (5, 12), (5, 13), (5, 14),
   (6, 18), (6, 22), (6, 23), (7, 10), (7, 14), (7, 21), (7, 25), (8, 9), (8, 16), (8, 25),
   (9, 11), (9, 24), (10, 11), (10, 14), (10, 16), (11, 12), (11, 16), (12, 24), (13, 14),
   (13, 18), (13, 19), (14, 26), (15, 21), (15, 22), (17, 23), (18, 23), (18, 26), (19, 23),
   (21, 22), (21, 25), (21, 26)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (congruent_refl degrees_between dist_eq_iff greatest inner_moved
  least_congruent least_eq le_dist_iff mem_list_of_card room_of_table tableInner)

set_option maxHeartbeats 1000000 in
/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 28) (k : Fin 3) : X₀ i k = (N28.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N28.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 28, i < j → (i, j) ∉ contacts →
    tableInner N28.table i j + 10 ^ 14 < 773230262337863 * 10 ^ 9 := by
  decide +kernel

/-- The inner products of the free point with the other points are smaller than the cosine of the
least distance by more than `0.00004` (integers with the unit `10⁻²⁴`). -/
theorem room : ∀ i : Fin 28, i ≠ 20 →
    tableInner N28.table 20 i + 10 ^ 14 + 4 * 10 ^ 19 ≤ 773230262337863 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 28 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 28 points on the unit sphere, and no such configuration has a greater
  least distance. A configuration `Y` has the same least distance exactly when it consists, up to
  an orthogonal transformation and a relabelling of the points, of the 27 points of the core of
  `X` and of a further point in the region `freeRegion X`.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 27` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `39.3551435688…` degrees, and its cosine lies between
  `0.773230262337863` and `0.773230262338064`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 52 pairs. -/
theorem tammes_28_points :
    ∃ X : Fin 28 → Point,
      IsMaximizerWithFreePoint X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      39.3551435688 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 39.3551435689 ∧
      0.773230262337863 ≤ Real.cos (leastDistance X) ∧
      Real.cos (leastDistance X) ≤ 0.773230262338064 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, -, all⟩ := N28.tammes28
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 773230262337863) (by push_cast; exact lo) card far h
  have first : inner ℝ (X 0) (X 4) = c := (mem 0 4 (by decide)).mpr (by decide)
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 4) (by decide) first
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 39.3551435688) (d₂ := 39.3551435689)
    (r₁ := 0.6868768328718) (r₂ := 0.686876832872325) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  -- the region of the free point in terms of inner products
  have region : ∀ y, y ∈ freeRegion X ↔ ‖y‖ = 1 ∧ ∀ i, i ≠ 20 → inner ℝ y (X i) ≤ c := fun y =>
    and_congr_right fun hy => forall₂_congr fun i _ => by
      rw [least]; exact le_dist_iff h0 h1 hy (sep.1 i)
  have good : ∀ Y, Tammes.Sep c Y → ∃ y ∈ freeRegion X, Congruent Y (moveFreePoint X y) :=
    fun Y h => by
      obtain ⟨y, h1, h2, h3⟩ := (all Y).mp h
      exact ⟨y, (region y).mpr ⟨h1, h2⟩, h3⟩
  have same : ∀ Y, Tammes.OnSphere Y → (∃ y ∈ freeRegion X, Congruent Y (moveFreePoint X y)) →
      Tammes.LeastDistance.least Y = Tammes.LeastDistance.least X := by
    rintro Y - ⟨y, hy, k⟩
    obtain ⟨h1, h2⟩ := (region y).mp hy
    have s : Tammes.Sep c (moveFreePoint X y) :=
      (all _).mpr ⟨y, h1, h2, congruent_refl _⟩
    refine (least_congruent k).trans (Eq.trans ?_ least.symm)
    exact least_eq s (a := 0) (b := 4) (by decide) first
  refine ⟨X, ⟨sep.1, fun y hy d => ?_, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, ?_,
    fun i j h => ?_⟩
  · refine (region y).mpr ⟨hy, fun i hi => (inner_moved (sep.1 i) d).trans ?_⟩
    have := room_of_table sep.1 coord (by push_cast; exact lo) (room i hi)
    norm_num at this ⊢
    linarith
  · exact greatest h0 h1 least good same (a := 0) (b := 4) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; norm_num; linarith
  · rw [cosine]; norm_num; linarith
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes28

end

#print axioms Tammes28.tammes_28_points
