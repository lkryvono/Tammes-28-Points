# LeanCode

The proof has two main libraries. `Tammes` contains 544 modules with
definitions, general theorems and checkers. The library `N28` contains 40
modules stored here and 21,966 data modules unpacked from
[Certificates](../Certificates/README.md). A dot in a module name corresponds to a directory
separator. For instance, `N28.Ref` is [N28/Ref.lean](N28/Ref.lean).

The last file, [Showcase28_WithProofs.lean](../Showcase28_WithProofs.lean), derives
`Tammes28.tammes_28_points` from `N28.tammes28`. The section numbers below refer to the
[analytic arguments](../AnalyticArguments/analytic_arguments.pdf).

## The proof for 28 points

The module names in this table are relative to `N28`. Some become available after unpacking.

| Modules | Contents and main theorems |
| --- | --- |
| `Statement`, `Base` | The inner product formulation `Tammes28`, the rounded coordinates, the cutoff `c0`, the reference faces and the edges between the points of the core (Sections 1–2) |
| `RefD`, `RefA`, `RefB`, `RefC`, `RefData`, `Ref` | The exact configuration `exists_X` and the reduction to uniqueness of the core `tammes28_of_unique` (Section 15) |
| `None.Small`, `None.Eight`, `Star29`, `B29.All`, `None.Out`, `None.All` | Exclusion of 30 and then 29 points at the cutoff of this proof, ending in `No29.none29` (Sections 5 and 10) |
| `More`, `Marks`, `Cases` | The degree bounds, the six possible triples around a vertex of degree 3 and the five cases of `cases` (Section 5) |
| `StarPrices`, `L.Frame` | The division into classes by degree counts, three systems of payments and the reduction `search_of` to the 56 searches (Section 6) |
| `SlimK`, `SlimCut`, `L.CutP` | Bounds that can rule out all completions of a partial triangulation (Section 7) |
| `ColFin`, `ColFinT` | The colouring test for finished triangulations and its use alongside the comparison with a list (Section 6) |
| `Maps`, `Left`, `Left8` | The ordinary list with the reference first and the separate list for one vertex of degree 8 |
| `L.Search8`, `CEOutL` | The search for a single vertex of degree 8 and the exclusion of the 1,649 entries (`search8`, `good8L`, Section 9) |
| `Exc`, `Oct.Search3`, `Oct.Out`, `OctF.Out` | The other exceptional searches and the exclusion of the seven entries for two nonadjacent vertices of degree 8 (Section 10) |
| `EndT`, `SymT` | How to use a separate exclusion of a small box, or a symmetry of the triangulation, at the end of a branch (Sections 8 and 11) |
| `LocData`, `LocK`, `Loc` | The triangulation of the core and the proof of `local_unique` by the angle equations (Sections 13–14) |
| `Flip` | The condition `Good28` and its proofs by exclusion or by reduction to the reference neighbourhood (Sections 11–12) |
| `FinT` | Transfer of `Good28` under relabelling and a possible reversal of orientation and combination of blocks of the list |
| `RangeTabs`, `RangeGood`, `ClipTabs`, `ClipGood` | The shorter tables for the 27 triples of intervals that occur especially often, and the proof that each of them contains every node that is needed (Section 8) |
| `PackSub`, …, `PackSub5` | Commands that join the parts of a large tree. They only write terms, and the kernel checks each of them (Section 8) |
| `L.All`, `COutL`, `RefT` | The ordinary search `search`, the property `Good28` of all entries of its list after the first (`goodL`) and of the reference triangulation (`ref`) |
| `Exc28`, `Proof` | The reduction `tammes28_of_ordinary` and the final theorem `tammes28` |

## The library Tammes

| Topic | Modules | Contents |
| --- | --- | --- |
| Configurations | `Model`, `LeastDistance`, `Main`, `MainCases`, `MainExc` | Separation, congruence, least distance and the statements needed in each case |
| Convex hull | `Geo…`, `MainHull` | Triangulation of a saturated set, half angles, convexity and the weighted inequality |
| Individual triangles | `Face…`, `MainGrid`, `MainRow` | Enclosures between grid points and the reduction to integer comparisons |
| Degrees | `Deg…`, `GeoClique…`, `ThreeWords` | Marked vertices, three-cycles and the link of a vertex of degree 3 |
| Stars | `Star…`, `Wgt…`, `Join…`, `Hub…` | Prices for individual faces, stars and the surrounding ring |
| Search | `Rep…`, `Gen…`, `Wide…`, `Big…`, `Lane…`, `Oct…` | Choice of first star, coverage of the successors and comparison of finished triangulations |
| Early exclusions | `Cut…`, `Joint…`, `Slim…`, `Short…` | Bounds from the packing of patches, the angle equations and their combination |
| Boxes | `Cert…`, `MainRun`, `MainTree`, `PackCl` | Restricted triangle bounds, symmetries, branches and the assembly of parts of a tree |
| Ends of trees | `Tay…`, `Cub…`, `TreeDead` | Polynomial bounds for the changes of angles and the verification of smaller boxes |
| The reference | `Ref…`, `Loc…` | Construction by contraction, completion of missing faces and local uniqueness |

## Checkers and soundness theorems

A typical computation has a Boolean test and a theorem stating what follows if the test
returns `true`. The proof of a particular instance evaluates the test on integers in the Lean
kernel, often with `decide +kernel`. The soundness theorem converts this result into a
mathematical statement. For example, the checks in `RefData` supply the hypotheses of a
general existence theorem used in `Ref`. Reading the compact data into Lean and proving that
the data imply the result are separate operations.

The proof uses neither `native_decide` nor additional axioms. The only `sorry` is in the
statement [Showcase28.lean](../Showcase28.lean).

## Names in the comments

A *tile* is an admissible triangle. Every hull face supplies one. A *map* is a triangulation
with its cyclic orders. The *reference* is the configuration constructed in `Ref`. A *word*
at a vertex lists the degrees of its neighbours in cyclic order. The first entry of the
ordinary list is the reference triangulation. When comparing a tree with a list entry,
check the permutation of the vertices and the common orientation sign.
