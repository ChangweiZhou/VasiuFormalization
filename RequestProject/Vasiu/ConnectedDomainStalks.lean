import RequestProject.Verified.ConnectedLocallyDomainIsDomain
import RequestProject.Verified.ConnectedComponentIrreducible

/-! Minimal original-A integral producer kernel.

This module formerly held byte-copies of the minimal-prime lemma and the
locally-integral scheme chain from
`Verified/ConnectedLocallyDomainIsDomain.lean` and
`Verified/ConnectedComponentIrreducible.lean` (Vasiu baseline
ea7784ca5afaa0e29d313ce3c4a1cd021c800ea3), with narrower Mathlib imports.
The copies redeclared the same names, so any module importing both this file
and the originals failed to load. It now re-exports the unchanged originals,
which remain the single source of these declarations.
-/
