# Certificates

The certificates give the exact data for the computations in the proof. Together they contain
21,966 Lean modules in 179 compressed files, occupying 57.4 GB.
The larger files, 162 archives occupying 57.1 GB, belong to the
`certificates` release of this repository.

## Files

The table groups files by the part of the argument they support. A numbered series consists
of separate archives, each with the extension `.tar.xz`. The files with links are in this folder,
the others belong to the release. The sizes are those of the compressed files. Section numbers
refer to the [analytic arguments](../AnalyticArguments/analytic_arguments.pdf).

| Files | What they establish | Modules | MB | Main results |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Bounds for individual triangles on grids and the forms of the tables used in the computations (Section 4) | 111 | 1.0 | `N28.T32.cov`, `N28.RangeTabs.valid` |
| [Degrees-1](Degrees-1.tar.xz) to [Degrees-3](Degrees-3.tar.xz) | Degree bounds, triples around a vertex of degree 3, words around exceptional vertices (Sections 5, 9 and 10) | 692 | 50 | `N28.cases`, `N28.words8o` |
| [StarPrices-1](StarPrices-1.tar.xz) to [StarPrices-8](StarPrices-8.tar.xz) | Bounds for stars and for the surrounding faces, and the budgets for the classes (Sections 6–7) | 1,149 | 159 | `N28.classes_all`, `N28.none` |
| [Saturation](Saturation.tar.xz) | Exclusion of 29 points with the required separation (Section 10) | 86 | 6.9 | `N28.No29.none29` |
| [SearchTables](SearchTables.tar.xz) | The tables of each class, the list of triangulations in blocks and the theorem for each class (Section 6) | 457 | 2.3 | `N28.search` |
| `Search-1` to `Search-67` | Coverage of the 56 ordinary classes to be searched, in 3,173 parts (Section 6) | 8,226 | 24,148 | The hypotheses of `N28.search_of` |
| [ExceptionalDegrees](ExceptionalDegrees.tar.xz) | The tables of the searches with exceptional degrees and the exclusion of the entries that they leave (Section 10) | 23 | 0.0 | `N28.OctF.out` |
| `ExceptionalSearch-1` to `ExceptionalSearch-7` | The degree-3 case and, in its absence, one degree 9 or one or two degrees 8 (Sections 9–10) | 2,580 | 2,128 | `N28.search8`, `N28.search9`, `N28.search88`, `N28.Oct.search3` |
| `SmallTrees-1` to `SmallTrees-7` | The inequalities on boxes for triangulations with small trees, many of them in one module (Section 8) | 2,072 | 2,443 | Exclusion of the entries |
| `Trees-1` to `Trees-66` | The inequalities on boxes, their subdivisions and the joining of branches for the larger trees (Sections 8 and 11) | 5,414 | 23,282 | Exclusion of the entries |
| `MoreTrees-1` to `MoreTrees-15` | The same for the five trees with an additional calculation at some ends, among them those of the reference and of the two triangulations close to it (Sections 11–12) | 880 | 5,138 | Exclusion or reduction to the stated end boxes |
| [Exclusion](Exclusion.tar.xz) | Checks transferring the results for individual trees to entries in the lists (Sections 9–11) | 271 | 0.6 | `N28.good8L`, `N28.goodL` |
| [Neighbourhood](Neighbourhood.tar.xz) | The data of the reference and of the uniqueness of the core (Sections 12–15) | 5 | 0.0 | `N28.exists_X`, `N28.local_unique` |

[RELEASE.sha256](RELEASE.sha256) gives the exact names and SHA-256 values of all files to
download from the release. [MANIFEST.sha256](MANIFEST.sha256) gives the SHA-256 value of every
Lean module under `LeanCode`, including the data modules in their unpacked form.

## The modules

The modules contain both the numerical data and proofs about them. The box certificates for the
28-point triangulations contain 72,035,114 rows. A tree records bounds on boxes, the edges used for divisions and the
open ends of each part. A realization in the starting box of a part can be relabelled to lie
in one of its listed end boxes. An empty list therefore excludes the starting box. Further
modules account for the open ends. The [library guide](../LeanCode/README.md) describes
the general soundness theorems.

## The form of the files

Each archive is a tar file compressed with xz. Member names are relative to `LeanCode/N28`.
An archive contains complete Lean files. Unpacked, the data occupy 77 GB.

## Unpacking

From the repository root, download the release files and unpack the certificates.

```sh
gh release download certificates --dir Certificates
python3 unpack.py --jobs 2
```

Alternatively, download the files of the `certificates` release by hand into this folder and
run only the second command. The program uses the Python 3 standard library. It verifies
the release files before unpacking, checks each module before writing it and then compares
every module listed in the manifest with its recorded digest.

Use `python3 unpack.py --check --jobs 2` to compare the listed modules with the manifest.
Use `python3 unpack.py --clean` to remove the unpacked data modules. The archives remain.
Read the [open-file warning](../README.md#building) before compiling on a shared computer.
