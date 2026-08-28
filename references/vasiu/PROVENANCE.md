# Source provenance checks

The institutional [publication page](https://people.math.binghamton.edu/adrian/)
is the default identity and publication-status reference.  The version lists in
`catalog.tsv` were checked against each paper's arXiv submission history before
the source bundles were downloaded.

Two downloaded submissions were compared byte-for-byte with the source files
used during the existing Lean audit:

- `math/0307098v1` equals the pilot's `Va3_src/Va3_2003.tex`.
- `math/0208216v4` equals the pilot's `GST_src/ST.tex`.

Thus `GST` in this repository means *Generalized Serre--Tate Ordinary Theory*,
not *Good Reductions ... Part II* (`0712.1572`).  Both versions of the latter are
present only as additional related sources.

The archive hashes in `checksums.sha256` were computed after retrieval and gzip
validation.  Binary archives and extracted TeX remain ignored by Git.
