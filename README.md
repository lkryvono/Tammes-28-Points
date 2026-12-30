# The Tammes problem for 28 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Tammes problem for $N=28$
points on the sphere $S^2$. How should we place the points so that the least distance between two
of them is as large as possible? The greatest possible least distance is
$39.3551435688\ldots^\circ$. Up to orthogonal transformations and relabelling, all best
configurations have 27 points in common. The last point can move in a small region. The main
theorem gives the coordinates of one best configuration to within $10^{-11}$ and lists the
52 pairs at the least distance.

The problem also concerns equal spherical caps with disjoint interiors. Draw a cap about each
point with angular radius half the least distance. The greatest possible angular diameter of
28 such caps is then $39.3551435688\ldots^\circ$. In the best configuration illustrated below,
four caps touch five others, fifteen touch four and eight touch three. The orange cap touches
none. The drawing uses rounded coordinates. Its arcs show the 52 contacts of the exact
configuration. They bound eleven triangles, ten quadrilaterals, five pentagons and one hexagon.
The proof uses a different triangulation, obtained from the convex hull of all 28 points.

**Size.** The certificates occupy 57.4 GB compressed and 77 GB as Lean files.
The compiled files need another 160 GB. A full build takes about 1,825 CPU
hours. To read the statement, only [Showcase28.lean](Showcase28.lean) and Mathlib are needed.
**On a shared computer with a limit of 131,072 open files, use at most two Lean processes
and compile the final modules one at a time.** Read [Building](#building) before starting.

![One best configuration of 28 points, rotating with 28 equal caps, 52 contact arcs and the free point in orange.](Visualization/tammes-28-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{27})$ of 28 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. We measure the distance of $x,y\in S^2$
by the angle between their position vectors,

```math
d(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 27}d(y_i,y_j).
```

Two points with distinct labels *touch* if their distance is $d(Y)$. Configurations $Y$ and
$Z$ are *congruent* if $y_i=U z_{\sigma(i)}$ for every $i$, for some orthogonal transformation
$U$ of $\mathbb R^3$ and some permutation $\sigma$ of the labels $0,\ldots,27$.

For a configuration $Z$ call the 27 points $z_i$ with $i\ne20$ its *core*. The label 20
will be the free point in our chosen best configuration. Write

```math
R(Z)=\lbrace y\in S^2:\ d(y,z_i)\ge d(Z)\ \text{for all}\ i\ne20\rbrace.
```

For $y\in R(Z)$ let $Z^y$ be the configuration obtained by replacing $z_{20}$ by $y$.

Let $X^0=(x^0_0,\ldots,x^0_{27})$ be the following family of vectors in $\mathbb R^3$.
Row $i$, starting with row 0, gives the three coordinates of $x^0_i$.

```math
X^0=\left(\begin{array}{rrr}
0.688413304299 & 0.162635656915 & -0.706849888989\\
0.910043684552 & -0.246936545813 & 0.332930675289\\
0.585656571556 & 0.809213786229 & 0.046684348226\\
0.756578337184 & 0.377153109825 & 0.534176704334\\
0.073471472777 & 0.266356183847 & -0.961070406377\\
-0.860703429213 & -0.237745401529 & -0.450185218542\\
0.033535284878 & 0.907050009474 & 0.419685197478\\
-0.587708337784 & -0.517169324642 & 0.622201574531\\
0.539534213798 & -0.803426934233 & 0.251809438843\\
0.387561831325 & -0.828705625800 & -0.403785602354\\
-0.693608583568 & -0.720266499622 & -0.011104157941\\
-0.273264290145 & -0.802199113258 & -0.530851401449\\
-0.359689627728 & -0.245697238651 & -0.900142343535\\
-0.900529087252 & 0.386165610420 & -0.199808619287\\
-0.967195256286 & -0.145347343454 & 0.208344632683\\
0.494068804606 & -0.157743715997 & 0.854992945222\\
-0.085540368272 & -0.992504675861 & 0.087277223776\\
0.321608500686 & 0.755687734439 & -0.570529596345\\
-0.606193696038 & 0.739778391728 & 0.291988242942\\
-0.466981586221 & 0.558694822787 & -0.685411039538\\
0.870687039075 & -0.365396133720 & -0.329225979305\\
-0.167532218082 & -0.128819594646 & 0.977414174206\\
0.182022125070 & 0.438524955768 & 0.880093068461\\
-0.208652176882 & 0.955872531279 & -0.206813860826\\
0.303455556360 & -0.361597742245 & -0.881567806874\\
0.053440393019 & -0.704826198842 & 0.707364229955\\
-0.679853477338 & 0.210907645468 & 0.702365442227\\
0.958448276944 & 0.267575289394 & -0.098895727552
\end{array}\right)
```

Let $K$ be the set of the following 52 pairs of labels.

```math
\begin{gathered}
(0,4),\ (0,24),\ (0,27),\ (1,3),\ (1,8),\ (1,15),\ (1,27),\ (2,3),\\
(2,6),\ (2,17),\ (2,27),\ (3,22),\ (3,27),\ (4,12),\ (4,17),\ (4,19),\\
(4,24),\ (5,10),\ (5,12),\ (5,13),\ (5,14),\ (6,18),\ (6,22),\ (6,23),\\
(7,10),\ (7,14),\ (7,21),\ (7,25),\ (8,9),\ (8,16),\ (8,25),\ (9,11),\\
(9,24),\ (10,11),\ (10,14),\ (10,16),\ (11,12),\ (11,16),\ (12,24),\ (13,14),\\
(13,18),\ (13,19),\ (14,26),\ (15,21),\ (15,22),\ (17,23),\ (18,23),\ (18,26),\\
(19,23),\ (21,22),\ (21,25),\ (21,26).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{27})$ of 28 points of $S^2$ with
the following properties.

1. Every configuration $Y$ of 28 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to $X^y$ for some $y\in R(X)$.
2. Every point $y\in S^2$ with $\lVert y-x_{20}\rVert\le1/25000$ belongs to $R(X)$.
3. Every coordinate satisfies $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for $i=0,\ldots,27$ and $k=0,1,2$.
4. We have $39.3551435688^\circ\lt d(X)\lt39.3551435689^\circ$ and
   $0.773230262337863\le\cos d(X)\le0.773230262338064$.
5. For $0\le i\lt j\le27$, the points $x_i$ and $x_j$ touch if and only if $(i,j)\in K$.

In the [analytic arguments](AnalyticArguments/analytic_arguments.pdf), $X$ is denoted
by $X^*$ and $R(X)$ by $A$. The first two properties describe every best configuration
and show that the free point can move. The last property refers to $X$ itself. The 52
contacts of the core persist when the free point moves, since label 20 does not occur in
$K$. Additional contacts are possible on the boundary of $R(X)$.

The following declaration is from [Showcase28.lean](Showcase28.lean). Here `X₀` is the table
$X^0$, `contacts` lists the elements of $K$, `freeRegion X` is $R(X)$ and `moveFreePoint X y`
is $X^y$. The function `leastDistance` gives the angle in radians.

```lean
theorem tammes_28_points :
    ∃ X : Fin 28 → Point,
      IsMaximizerWithFreePoint X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      39.3551435688 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 39.3551435689 ∧
      0.773230262337863 ≤ Real.cos (leastDistance X) ∧
      Real.cos (leastDistance X) ≤ 0.773230262338064 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

A family `Y : Fin 28 → Point` consists of the points `Y 0` through `Y 27` in three-dimensional
Euclidean space. Here `‖x‖` denotes the norm and `inner ℝ x y` the inner product. The infimum
`sInf` of the finite nonempty set of distances is its smallest element. The type
`Point ≃ₗᵢ[ℝ] Point` describes orthogonal transformations and `Equiv.Perm (Fin 28)` describes
permutations of the labels.

```lean
abbrev Point := EuclideanSpace ℝ (Fin 3)

def IsConfiguration (Y : Fin 28 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 28 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 28 → Point) (i j : Fin 28) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 28 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 28)),
    ∀ i, Y i = U (Z (σ i))

def core : Set (Fin 28) :=
  {i | i ≠ 20}

def freeRegion (Z : Fin 28 → Point) : Set Point :=
  {y | ‖y‖ = 1 ∧ ∀ i ∈ core, leastDistance Z ≤ angularDistance y (Z i)}

def moveFreePoint (Z : Fin 28 → Point) (y : Point) : Fin 28 → Point :=
  fun i => if i = 20 then y else Z i

def IsMaximizerWithFreePoint (Z : Fin 28 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y, ‖y‖ = 1 → ‖y - Z 20‖ ≤ 1 / 25000 → y ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔ ∃ y ∈ freeRegion Z, Congruent Y (moveFreePoint Z y))

def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi
```

<table><tr><td>

**Dependencies.** The proof of `Tammes28.tammes_28_points` in
[Showcase28_WithProofs.lean](Showcase28_WithProofs.lean) depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

The [analytic arguments](AnalyticArguments/analytic_arguments.pdf) explain the proof in detail.
It is convenient to work with inner products. Write $c=\cos d(X)$ for the reference value.
A configuration is at least as good as $X$ if and only if the inner product for every pair
of distinct labels is at most $c$. The search uses the slightly larger bound
$c_0=773231/1000000$. Call a configuration satisfying this weaker bound *separated*.

1. **Construct the reference.** On the 27 points of the core, fix three coordinates to remove
   the freedom of rotation. The 27 norm equations and the 52 contact equations give 79 equations
   for the remaining 78 coordinates and $c$. A contraction around an approximate solution gives
   an exact solution. The inequalities for the other pairs and the room for point 20 follow by
   bounds on inner products.
2. **Triangulate the sphere.** A separate argument rules out 29 separated points. Thus we cannot
   add another point to a separated set of 28. The origin lies inside its convex hull. Triangulate
   the facets and project the triangles onto the sphere. There are 78 edges and 52 faces.
   Each face has circumradius less than $\arccos c_0$.
3. **Bound one face at a time.** Weight the angle sums $2\pi$ at the vertices and use convexity
   across edges. The resulting inequality has a term for each triangle. Tables with rigorous
   interpolation bounds give upper bounds for those terms. If their sum is too small, the
   proposed triangulation is impossible.
4. **Search by degrees.** Every degree is at least 3, and the angle bounds exclude degrees
   of 10 or more. First consider degrees 4 to 7. There are 112 possible vectors of degree
   counts. The star bounds exclude 56. For each remaining class the search starts from
   a list of possible stars, adds faces and checks the reasons for omitting branches. Bounds for
   patches of faces can exclude every completion of a partial triangulation. The resulting list
   contains 93,928 entries, allowing for permutations and reversal of orientation.
5. **Treat the exceptional degrees.** If a vertex has degree 3 it is unique. Its neighbours
   have one of six possible triples of degrees, and all vertices outside this star have
   degrees 4 to 7. These six searches leave no entries. In the absence of degree 3, the
   only exceptions to degrees 4 to 7 are one vertex of degree 9 or one or two of degree 8.
   The searches for degree 9 and for two adjacent vertices of degree 8 leave empty lists.
   Two nonadjacent vertices of degree 8 give seven entries and a single vertex of degree 8
   gives 1,649. Separate certificates exclude every entry.
6. **Subdivide the boxes of edge lengths.** For each listed triangulation choose weights for its
   vertices and edges. If one inequality does not suffice, restrict an edge to two intervals
   covering its whole range and repeat the argument on each part. Each tree shows that any
   realization can be relabelled to lie in a surviving box. Two trees require an additional calculation
   with the angle equations to show that certain small boxes are empty.
7. **Identify the core.** For the reference triangulation and two others we need only
   consider configurations satisfying the bound $c$. The remaining boxes lead to one
   neighbourhood after relabelling and checking the orientation. Remove point 20 and
   triangulate the resulting hexagon. Weighted differences of the angle sums force all
   inner products on the edges of the core to agree with those of $X$. The faces determine the
   core up to an orthogonal transformation. Only the condition $y\in R(X)$ remains, and the
   contact $(0,4)$ guarantees that the least distance stays equal to $d(X)$.

## Lean entry points

- [Showcase28.lean](Showcase28.lean) gives the definitions and statement with Mathlib as its
  only import. [Showcase28_WithProofs.lean](Showcase28_WithProofs.lean) proves the same statement.
- [Statement.lean](LeanCode/N28/Statement.lean) states `N28.Tammes28` in terms of inner products.
  [LeastDistance.lean](LeanCode/Tammes/LeastDistance.lean) gives the conversion to distances.
- [Proof.lean](LeanCode/N28/Proof.lean) assembles the proof.
  [Exc28.lean](LeanCode/N28/Exc28.lean) reduces it to the ordinary search, the reference entry
  and the other entries of that list.
- [Ref.lean](LeanCode/N28/Ref.lean) constructs the reference and derives the theorem from
  uniqueness of the core. [Loc.lean](LeanCode/N28/Loc.lean) proves local uniqueness.
- [Cases.lean](LeanCode/N28/Cases.lean) gives the five degree cases.
  [StarPrices.lean](LeanCode/N28/StarPrices.lean) handles the degree counts and
  [SlimCut.lean](LeanCode/N28/SlimCut.lean) justifies the early exclusions.
- [Flip.lean](LeanCode/N28/Flip.lean) defines the conclusion `Good28` for a triangulation.
  [FinT.lean](LeanCode/N28/FinT.lean) transfers this conclusion across a change of labels and
  orientation. [LeanCode](LeanCode/README.md) gives a fuller guide.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase28.lean](Showcase28.lean) | Statement and definitions |
| [Showcase28_WithProofs.lean](Showcase28_WithProofs.lean) | The same statement with its proof |
| [AnalyticArguments](AnalyticArguments) | The proof in mathematical language, in TeX and PDF |
| [LeanCode](LeanCode) | The general library `Tammes` and the proof for 28 points in `N28` |
| [Certificates](Certificates) | The certificate archives, the list of release files and the module manifest |
| [Visualization](Visualization) | The animated figure and the Python program that draws it |
| [unpack.py](unpack.py) | Unpacks and checks the data modules |
| [comparator.json](comparator.json) | The declarations to compare in the two showcase files |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To check only the statement, run the following
commands from the root of the repository. No certificates are needed for this step.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build Showcase28
```

The statement gives one expected `sorry` warning. For the proof, download the files of the
[certificates release](Certificates/README.md) into `Certificates`. The first command
below uses the GitHub CLI. You can also download the files by hand. Use Python 3 to unpack them.

```sh
gh release download certificates --dir Certificates
python3 unpack.py --jobs 2
```

> [!WARNING]
> **Open files on shared computers.** With a system limit of **131,072 open files**, run
> **at most two Lean processes in total** during the first stage, counting other builds on
> the same computer. Run the final stage **with one process on an otherwise idle computer**.
> A single build of the whole project with two processes can start two large imports together
> and exhaust the limit. At that point programs belonging to every user can fail.

On Linux, check the following values before each stage.

```sh
cat /proc/sys/fs/file-nr
cat /proc/sys/vm/max_map_count
```

The first command reports the system-wide use and, in the last field, the limit. Lean maps
compiled files into memory and keeps them open. Allow for other users and for Lake itself.
The following numbers are calculated from the imports. In the first stage one Lean process
needs up to 33,700 open files, and Lake needs up to 6,000. In the final stage
`N28.L.All` and `N28.COutL` need about 40,000 each, `N28.Proof` and
`Showcase28_WithProofs.lean` need about 52,400, and `Showcase28.lean`, which imports all of
Mathlib, needs 54,000. Choose `LEAN_NUM_THREADS` in the first stage not larger than
(limit − open files − 6,000 − 50,000) / 34,000. The 50,000 remain free for others. If there is
insufficient room, reduce concurrency or use a computer with a higher limit. The second command
shows the separate limit on memory mappings per process, usually 65,530. The measured maximum was
52,586. Reducing concurrency does not raise that limit.

After the Mathlib cache and certificates are in place, build the earlier modules first.
The second command compiles the remaining modules one after the other, among them the last four
modules of the proof and the two showcase files.

```sh
LEAN_NUM_THREADS=2 lake build $(cd LeanCode/N28; sed -n 's/^import //p' COutL.lean Exc28.lean L/All.lean | sort -u)
LEAN_NUM_THREADS=1 lake build
```

The 22,552 modules of this repository took 1,825 CPU hours in addition to
Mathlib. This is the sum over all modules, which were compiled on several computers of different
speed. No process used more than 125 GB of memory. The largest part of this belongs to the compiled
files of the other modules, which the last modules of the proof map into memory. The kernel of Lean
checks every proof during the compilation, and its time is included. The last `lake build`
completed successfully
(31,277 jobs). The final axiom check gave only `propext`, `Classical.choice` and
`Quot.sound`.

This build used many calls of `lake build` for parts of the repository, on more than ten computers
of a cluster that ran other jobs. Three settings made it faster. They are not part of this
repository, and nobody needs them to check the proof. First, a small library, loaded before Lean
with `LD_PRELOAD`, let Lean read the compiled files of Lean and Mathlib from one large file on the
disk of each computer, instead of opening about 27,000 files on the shared disk for a process that
imports Mathlib. This file held exact copies, and its SHA-256 was checked on every computer before
the build. No module of `Tammes` or `N28` was read in this way. Second, the variable
`MIMALLOC_PURGE_DELAY=-1` told Lean to keep memory that it had used. Third, the programs that read
the texts of the box trees ran as native code, loaded with `--load-dynlib`. This saved about 4 per
cent of the time. As a test, 32 modules were chosen at random, taken from the archives of this
repository and compiled a second time without the three settings. The compiled files were the same,
byte for byte. `N28.Proof` and both showcase files were compiled without these settings. The CPU
time above counts every module once. The records show 13 further hours for modules that were
compiled twice; compilations that were stopped are not recorded. A second pass of the compiled
modules through the kernel with the program `leanchecker` was not made for this case.

The unpacked and compiled repository needs about 240 GB of disk space, without Mathlib and without
the files of the release.

## The reference proof

The Lean proof follows Lukas Liehr's computer-assisted proof in folder `28` of
[Tammes](https://github.com/lukasliehr/Tammes). Both proofs use the convex hull, a weighted
inequality for its triangles and a separate argument close to the best configuration.
The Lean proof grows triangulations from a chosen star and verifies the coverage of the search.
The [analytic arguments](AnalyticArguments/analytic_arguments.pdf) explain the differences.
