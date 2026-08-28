# Research references

The tracked files in this directory identify the sources used to audit and
formalize Vasiu's program.  Large or externally copyrighted artifacts are not
stored in Git.

The Vasiu corpus lives under `vasiu/`:

- `catalog.tsv` is the machine-readable download inventory.
- `bibliography.bib` gives stable citation keys.
- `download.sh` retrieves and unpacks openly available arXiv TeX submissions.
- `papers/`, `archives/`, `extracted/`, and `.cache/` are local-only.

This split keeps the Lean repository small while giving local agents an offline
source corpus.  If the binary corpus must later be shared, use a separate source
repository or deliberately configured Git LFS rather than ordinary Git blobs.
