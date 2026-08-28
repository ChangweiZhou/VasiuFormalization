# Adrian Vasiu source corpus

This corpus is curated for the Lean formalization project rather than intended
as a complete publication list.  The default bibliographic and discovery
reference is [Adrian Vasiu's institutional publication page](https://people.math.binghamton.edu/adrian/).
arXiv is used secondarily to audit submission histories and retrieve TeX source.

Run:

```sh
bash references/vasiu/download.sh
```

Selected arXiv source bundles go to `archives/` and are unpacked into
`extracted/`; both directories are ignored by Git.  The catalog records every
submitted version that was checked and the version selected for formalization.
It retrieves both `0712.1572v1` and `0712.1572v2` for comparison.  The exact GST
source used by this project is instead `math/0208216v4`, *Generalized
Serre--Tate Ordinary Theory*.

## Citation warning

Do not use labels such as `[Va1]`, `[Va2]`, or `[Va3]` as stable identifiers.
Their meanings change between Vasiu's papers.  Use the title, arXiv identifier,
version, and section number recorded in `catalog.tsv`.

One published bibliography also gives the wrong arXiv identifier
`math/0608032` for *Integral canonical models of unitary Shimura varieties*.
The correct identifier is `math/0505507`.

## Known unavailable or incomplete items

- The 1994 Princeton thesis *Integral canonical models for Shimura varieties of
  Hodge type* has discoverable bibliographic metadata, but no authoritative
  open full-text copy was found in this search.
- The announced manuscript *Toroidal compactifications of the integral
  canonical models of Shimura varieties of preabelian type* was not found as a
  standalone publication.  Do not silently identify it with the later paper on
  projective integral models with compact factors.
- The commercial book edition of *Generalized Serre--Tate Ordinary Theory* is
  not copied here.  The catalog retrieves the complete arXiv v4 manuscript;
  arXiv v5 only supplies a replacement first page and points to the book.

## Source priority

For formalization claims, use sources in this order:

1. Vasiu's homepage for publication identity and status;
2. the exact arXiv source version named by the Lean source audit;
3. a later corrected submission, checking semantic changes explicitly;
4. the published version;
5. surveys only for orientation, never as the sole theorem source.
