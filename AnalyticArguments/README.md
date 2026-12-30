# AnalyticArguments

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The mathematical argument, the purpose of each finite computation and the corresponding Lean declarations |

* Section 1 states the theorem and gives the coordinates and 52 contacts of one best configuration.
* Section 2 explains the plan of the proof and the two bounds on inner products.
* Section 3 constructs a triangulation from a saturated set and decomposes the spherical angles.
* Section 4 proves bounds for all admissible triangles by finitely many integer comparisons.
* Section 5 derives the weighted inequality, excludes 30 points and obtains five degree cases.
* Section 6 explains the prices for stars and the complete search in the 56 remaining ordinary classes.
* Section 7 gives three tests that exclude all completions of a partial triangulation.
* Section 8 describes certificates for boxes of edge lengths and how a tree covers its starting box.
* Section 9 treats one vertex of degree 8 and the 1,649 entries left by this search.
* Section 10 treats degree 3, degree 9 and two vertices of degree 8. It also excludes 29 points at the cutoff of this proof.
* Section 11 distinguishes the trees that need an extra exclusion from those that lead to the reference.
* Section 12 explains the finer bounds from the angle equations and the recovery of missing faces.
* Section 13 removes the free point and triangulates the hexagon that remains.
* Section 14 proves local uniqueness of the core.
* Section 15 constructs the exact reference configuration and concludes the proof.
* Section 16 gives the Lean entry points and relates the argument to the proof of Lukas Liehr.

See also the guides to [LeanCode](../LeanCode/README.md) and
[Certificates](../Certificates/README.md). To typeset the note, run these commands in this folder.

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
